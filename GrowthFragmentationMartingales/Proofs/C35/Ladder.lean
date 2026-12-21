/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.RealWalk
public import BGW.Probability.KeyRenewal

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GrowthFragmentationMartingales.N22

open BGW.Probability RealWalk

/-- Paths whose first strictly positive partial sum is at index `n`. -/
def firstAscentAt (n : ℕ) : Set (ℕ → ℝ) :=
  {z | 0 < partialSum z n ∧ ∀ j < n, partialSum z j ≤ 0}

/-- Paths staying at or below zero through and including index `n`. -/
def belowThrough (n : ℕ) : Set (ℕ → ℝ) :=
  {z | ∀ j ≤ n, partialSum z j ≤ 0}

theorem measurableSet_firstAscentAt (n : ℕ) : MeasurableSet (firstAscentAt n) := by
  have he : firstAscentAt n = ({z | 0 < partialSum z n} ∩ ⋂ j : ℕ, ⋂ _ : j < n,
    {z | partialSum z j ≤ 0}) := by ext z; simp [firstAscentAt]
  rw [he]
  exact (measurableSet_lt measurable_const (measurable_partialSum n)).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_partialSum j) measurable_const)

theorem measurableSet_belowThrough (n : ℕ) : MeasurableSet (belowThrough n) := by
  have he : belowThrough n = ⋂ j : ℕ, ⋂ _ : j ≤ n, {z | partialSum z j ≤ 0} := by
    ext z
    simp [belowThrough]
  rw [he]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_partialSum j) measurable_const

theorem pairwiseDisjoint_firstAscentAt : Pairwise (fun i j => Disjoint (firstAscentAt i) (firstAscentAt j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro z hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact (not_lt_of_ge (hj.2 i h)) hi.1
  · exact (not_lt_of_ge (hi.2 j h)) hj.1

theorem belowThrough_compl (n : ℕ) :
    (belowThrough n)ᶜ = ⋃ j : Fin (n + 1), firstAscentAt j := by
  classical
  ext z
  constructor
  · intro hn
    have h : ∃ j, j ≤ n ∧ 0 < partialSum z j := by
      simpa only [belowThrough, mem_compl_iff, mem_ofPred_eq, not_forall, not_le, exists_prop] using hn
    let j := Nat.find h
    have hj := Nat.find_spec h
    exact mem_iUnion.mpr ⟨⟨j, Nat.lt_succ_of_le hj.1⟩, hj.2, fun i hi => by
      by_contra! hpos
      exact Nat.find_min h hi ⟨hi.le.trans hj.1, hpos⟩⟩
  · intro hz h
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    exact (not_lt_of_ge (h j (Nat.le_of_lt_succ j.isLt))) hj.1

/-- The subprobability law of the first ladder height when the first ascent occurs at `n`. -/
noncomputable def ascentSlice (ν : ProbabilityMeasure ℝ) (n : ℕ) : Measure ℝ :=
  ((iidLaw ν : Measure (ℕ → ℝ)).restrict (firstAscentAt n)).map (fun z => partialSum z n)

/-- The strictly ascending ladder-height law, with paths that never ascend omitted. -/
noncomputable def firstLadderLaw (ν : ProbabilityMeasure ℝ) : Measure ℝ :=
  Measure.sum (ascentSlice ν)

theorem firstLadderLaw_Ioi_compl (ν : ProbabilityMeasure ℝ) :
    firstLadderLaw ν (Ioi 0)ᶜ = 0 := by
  rw [firstLadderLaw, Measure.sum_apply _ measurableSet_Ioi.compl]
  apply ENNReal.tsum_eq_zero.mpr
  intro n
  rw [ascentSlice, Measure.map_apply (measurable_partialSum n) measurableSet_Ioi.compl,
    Measure.restrict_apply ((measurable_partialSum n) measurableSet_Ioi.compl)]
  apply measure_mono_null (t := ∅) _ (measure_empty)
  rintro z ⟨hz, hpos⟩
  exact hz hpos.1

theorem isProbabilityMeasure_firstLadderLaw (ν : ProbabilityMeasure ℝ)
    (hascent : ∀ᵐ z ∂(iidLaw ν : Measure (ℕ → ℝ)), ∃ n, 0 < partialSum z n) :
    IsProbabilityMeasure (firstLadderLaw ν) := by
  classical
  constructor
  rw [firstLadderLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [ascentSlice, Measure.map_apply (measurable_partialSum _) MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ]
  rw [← measure_iUnion pairwiseDisjoint_firstAscentAt measurableSet_firstAscentAt,
    measure_congr (t := univ), measure_univ]
  filter_upwards [hascent] with z ⟨n, hn⟩
  have he : z ∉ belowThrough n := fun hz => (not_lt_of_ge (hz n le_rfl)) hn
  have hh : z ∈ (belowThrough n)ᶜ := he
  rw [belowThrough_compl] at hh
  obtain ⟨j, hj⟩ := mem_iUnion.mp hh
  exact propext (iff_of_true (mem_iUnion.mpr ⟨(j : ℕ), hj⟩) (mem_univ z))

private def prefixSum {n : ℕ} (p : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, if (i : ℕ) < k then p i else 0

private theorem measurable_prefixSum (n k : ℕ) : Measurable (fun p : Fin n → ℝ => prefixSum p k) := by
  apply Finset.measurable_fun_sum
  intro i _
  by_cases hi : (i : ℕ) < k
  · simpa only [hi, ite_true] using (measurable_pi_apply i : Measurable (fun p : Fin n → ℝ => p i))
  · simpa only [hi, ite_false] using (measurable_const : Measurable (fun _ : Fin n → ℝ => (0 : ℝ)))

private theorem prefixSum_prefixVec (z : ℕ → ℝ) {k n : ℕ} (hkn : k ≤ n) :
    prefixSum (prefixVec n z) k = partialSum z k := by
  change (∑ i : Fin n, if (i : ℕ) < k then z i else 0) = ∑ i ∈ Finset.range k, z i
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < k then z j else 0) n]
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- The height reached at the first ascending ladder epoch is independent of the
centered walk restarted there, on every fixed epoch slice. -/
theorem lintegral_firstAscent_shift (ν : ProbabilityMeasure ℝ) (n : ℕ)
    {F : ℝ × (ℕ → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z in firstAscentAt n, F (partialSum z n, shift n z) ∂(iidLaw ν : Measure (ℕ → ℝ))) =
      ∫⁻ y, ∫⁻ z, F (y, z) ∂(iidLaw ν : Measure (ℕ → ℝ)) ∂ascentSlice ν n := by
  let P : Measure (ℕ → ℝ) := iidLaw ν
  let B : Set (Fin n → ℝ) := {p | 0 < prefixSum p n ∧ ∀ j < n, prefixSum p j ≤ 0}
  let K (p : (Fin n → ℝ) × (ℕ → ℝ)) :=
    B.indicator (fun q => F (prefixSum q n, p.2)) p.1
  have hB : MeasurableSet B := by
    have he : B = ({p | 0 < prefixSum p n} ∩ ⋂ j : ℕ, ⋂ _ : j < n,
        {p | prefixSum p j ≤ 0}) := by ext p; simp [B]
    rw [he]
    exact (measurableSet_lt measurable_const (measurable_prefixSum n n)).inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_le (measurable_prefixSum n j) measurable_const)
  have heB : prefixVec n ⁻¹' B = firstAscentAt n := by
    ext z
    change (0 < prefixSum (prefixVec n z) n ∧ _) ↔ _
    rw [prefixSum_prefixVec z le_rfl]
    constructor
    · rintro ⟨hz, hj⟩
      exact ⟨hz, fun j h => prefixSum_prefixVec z h.le ▸ hj j h⟩
    · intro hz
      exact ⟨hz.1, fun j h => (prefixSum_prefixVec z h.le).symm ▸ hz.2 j h⟩
  have hK : Measurable K := by
    have hm : Measurable (fun p : (Fin n → ℝ) × (ℕ → ℝ) =>
        F (prefixSum p.1 n, p.2)) :=
      hF.comp (((measurable_prefixSum n n).comp measurable_fst).prodMk measurable_snd)
    classical
    exact hm.ite (hB.preimage measurable_fst) measurable_const
  have he := (indepFun_prefix_shift ν n).map_prod_eq_prod_map_map
    (measurable_prefixVec n).aemeasurable (measurable_shift n).aemeasurable
  rw [iidLaw_map_shift] at he
  have hm : Measurable (fun z : ℕ → ℝ => (prefixVec n z, shift n z)) :=
    (measurable_prefixVec n).prodMk (measurable_shift n)
  have hf : Measurable (fun y => ∫⁻ z, F (y, z) ∂P) := hF.lintegral_prod_right'
  calc
    _ = ∫⁻ z, K (prefixVec n z, shift n z) ∂P := by
      rw [← lintegral_indicator (measurableSet_firstAscentAt n)]
      apply lintegral_congr
      intro z
      have hh := Set.ext_iff.mp heB z
      by_cases hz : z ∈ firstAscentAt n
      · have hb : prefixVec n z ∈ B := hh.mpr hz
        simp [K, hb, hz, prefixSum_prefixVec z (le_refl n)]
      · have hb : prefixVec n z ∉ B := mt hh.mp hz
        simp [K, hb, hz]
    _ = ∫⁻ p, K p ∂(P.map (prefixVec n)).prod P := by
      rw [← he, lintegral_map hK hm]
    _ = ∫⁻ z in firstAscentAt n, (∫⁻ z', F (partialSum z n, z') ∂P) ∂P := by
      rw [lintegral_prod _ hK.aemeasurable, lintegral_map hK.lintegral_prod_right' (measurable_prefixVec n),
        ← lintegral_indicator (measurableSet_firstAscentAt n)]
      apply lintegral_congr
      intro z
      have hh := Set.ext_iff.mp heB z
      by_cases hz : z ∈ firstAscentAt n
      · have hb : prefixVec n z ∈ B := hh.mpr hz
        simp [K, hb, hz, prefixSum_prefixVec z (le_refl n)]
      · have hb : prefixVec n z ∉ B := mt hh.mp hz
        simp [K, hb, hz]
    _ = _ := by rw [ascentSlice, lintegral_map hf (measurable_partialSum n)]

/-- The expected occupation measure up to, and excluding, the first ascending ladder epoch. -/
noncomputable def beforeAscentOccupation (ν : ProbabilityMeasure ℝ) : Measure ℝ :=
  Measure.sum fun n =>
    ((iidLaw ν : Measure (ℕ → ℝ)).restrict (belowThrough n)).map (fun z => partialSum z n)

private theorem sumLaw_eq_convPow (ν : ProbabilityMeasure ℝ) (n : ℕ) :
    (sumLaw ν n : Measure ℝ) = convPow (ν : Measure ℝ) n := by
  induction n with
  | zero => rw [sumLaw_zero, convPow_zero]
  | succ n ih => rw [sumLaw_succ, convPow_succ, ih]

private def horizonAscentEquiv : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ where
  toFun p := (p.2, p.1 - p.2)
  invFun p := ⟨p.1 + p.2, ⟨p.1, by omega⟩⟩
  left_inv := by
    rintro ⟨n, j⟩
    have hj : (j : ℕ) ≤ n := Nat.le_of_lt_succ j.isLt
    have he : (j : ℕ) + (n - j) = n := by omega
    exact Sigma.ext he ((Fin.heq_ext_iff (congrArg (· + 1) he)).2 rfl)
  right_inv := by rintro ⟨j, k⟩; simp

/-- Decompose the signed renewal potential into occupation before the first ascent and
the restarted potential from its ladder height. -/
theorem lintegral_signedRenewal_firstAscent (ν : ProbabilityMeasure ℝ)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y, F y ∂renewalMeasure (ν : Measure ℝ)) =
      (∫⁻ y, F y ∂beforeAscentOccupation ν) +
        ∫⁻ h, ∫⁻ y, F (h + y) ∂renewalMeasure (ν : Measure ℝ) ∂firstLadderLaw ν := by
  let P : Measure (ℕ → ℝ) := iidLaw ν
  let D (n : ℕ) := ∫⁻ z in belowThrough n, F (partialSum z n) ∂P
  let T (j k : ℕ) := ∫⁻ y, ∫⁻ z, F (y + partialSum z k) ∂P ∂ascentSlice ν j
  have hn (n : ℕ) : (∫⁻ z, F (partialSum z n) ∂P) = D n + ∑' j : Fin (n + 1), T j (n - j) := by
    have hd : Pairwise (fun i j : Fin (n + 1) =>
        Disjoint (firstAscentAt i) (firstAscentAt j)) :=
      fun i j hij => pairwiseDisjoint_firstAscentAt (fun h => hij (Fin.ext h))
    rw [← lintegral_add_compl _ (measurableSet_belowThrough n), belowThrough_compl,
      lintegral_iUnion (fun j : Fin (n + 1) => measurableSet_firstAscentAt j) hd]
    congr 1
    apply tsum_congr
    intro j
    have htest : Measurable (fun p : ℝ × (ℕ → ℝ) => F (p.1 + partialSum p.2 (n - j))) :=
      hF.comp (measurable_fst.add ((measurable_partialSum (n - j)).comp measurable_snd))
    have hj : (j : ℕ) ≤ n := Nat.le_of_lt_succ j.isLt
    have ht : T j (n - j) =
        ∫⁻ z in firstAscentAt j, F (partialSum z j + partialSum (shift j z) (n - j)) ∂P :=
      (lintegral_firstAscent_shift ν j htest).symm
    rw [ht]
    apply lintegral_congr
    intro z
    congr 1
    rw [← blockSum_eq_partialSum_shift, ← partialSum_add, Nat.add_sub_of_le hj]
  have hsplit : (∑' n, ∑' j : Fin (n + 1), T j (n - j)) = ∑' j, ∑' k, T j k := by
    rw [← ENNReal.tsum_sigma, ← ENNReal.tsum_prod (f := T)]
    exact horizonAscentEquiv.tsum_eq (fun p => T p.1 p.2)
  have hsum (n : ℕ) : (∫⁻ y, F y ∂convPow (ν : Measure ℝ) n) =
      ∫⁻ z, F (partialSum z n) ∂P := by
    rw [← sumLaw_eq_convPow, coe_sumLaw, lintegral_map hF (measurable_partialSum n)]
  have hmap (y : ℝ) (n : ℕ) :
      (∫⁻ z, F (y + z) ∂convPow (ν : Measure ℝ) n) = ∫⁻ z, F (y + partialSum z n) ∂P := by
    have hy : Measurable (fun z : ℝ => F (y + z)) := hF.comp (measurable_const.add measurable_id)
    rw [← sumLaw_eq_convPow, coe_sumLaw, lintegral_map hy (measurable_partialSum n)]
  have hmeas (n : ℕ) : Measurable (fun y => ∫⁻ z, F (y + partialSum z n) ∂P) :=
    Measurable.lintegral_prod_right' (hF.comp
      (measurable_fst.add ((measurable_partialSum n).comp measurable_snd)))
  simp only [renewalMeasure, beforeAscentOccupation, firstLadderLaw, lintegral_sum_measure]
  simp_rw [hsum, hn]
  have hD (n : ℕ) : (∫⁻ y, F y ∂(((iidLaw ν : Measure (ℕ → ℝ)).restrict (belowThrough n)).map
      (fun z => partialSum z n))) = D n := lintegral_map hF (measurable_partialSum n)
  simp_rw [hD]

  rw [ENNReal.tsum_add, hsplit]
  congr 1
  apply tsum_congr
  intro j
  simp_rw [hmap]
  exact (lintegral_tsum (fun n => (hmeas n).aemeasurable)).symm


/-- The nonnegative exponential weight for a lower-tail estimate of a real walk. -/
noncomputable def lowerTailWeight (b : ℝ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-b * x))

theorem measurable_lowerTailWeight (b : ℝ) : Measurable (lowerTailWeight b) := by
  unfold lowerTailWeight
  fun_prop

theorem lowerTailWeight_add (b x y : ℝ) :
    lowerTailWeight b (x + y) = lowerTailWeight b x * lowerTailWeight b y := by
  rw [lowerTailWeight, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rfl

theorem lintegral_lowerTailWeight_convPow (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (b : ℝ) (n : ℕ) :
    (∫⁻ y, lowerTailWeight b y ∂convPow ν n) = (∫⁻ y, lowerTailWeight b y ∂ν) ^ n := by
  induction n with
  | zero => simp [convPow_zero, lowerTailWeight]
  | succ n ih =>
    rw [convPow_succ, Measure.lintegral_conv (measurable_lowerTailWeight b)]
    simp_rw [lowerTailWeight_add, lintegral_const_mul _ (measurable_lowerTailWeight b)]
    rw [lintegral_mul_const _ (measurable_lowerTailWeight b), ih, pow_succ]

theorem lintegral_lowerTailWeight_renewal_ne_top (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (b : ℝ) (hcontract : (∫⁻ y, lowerTailWeight b y ∂ν) < 1) :
    (∫⁻ y, lowerTailWeight b y ∂renewalMeasure ν) ≠ ⊤ := by
  simp only [renewalMeasure, lintegral_sum_measure, lintegral_lowerTailWeight_convPow]
  rw [ENNReal.tsum_geometric]
  exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hcontract).ne'

/-- The probability of staying nonpositive through `n` is bounded by the exponential
moment of the one-step law to the `n`th power. -/
theorem measure_belowThrough_le (ν : ProbabilityMeasure ℝ) {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    (iidLaw ν : Measure (ℕ → ℝ)) (belowThrough n) ≤
      (∫⁻ y, lowerTailWeight b y ∂(ν : Measure ℝ)) ^ n := by
  rw [← lintegral_lowerTailWeight_convPow _ b n, ← sumLaw_eq_convPow, coe_sumLaw,
    lintegral_map (measurable_lowerTailWeight b) (measurable_partialSum n),
    ← lintegral_indicator_one (measurableSet_belowThrough n)]
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ belowThrough n
  · rw [indicator_of_mem hz]
    exact ENNReal.one_le_ofReal.mpr
      (Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hb) (hz n le_rfl)))
  · rw [indicator_of_notMem hz]
    exact zero_le

/-- An exponential contraction makes the first ascent almost surely finite. -/
theorem ae_exists_firstAscent (ν : ProbabilityMeasure ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hcontract : (∫⁻ y, lowerTailWeight b y ∂(ν : Measure ℝ)) < 1) :
    ∀ᵐ z ∂(iidLaw ν : Measure (ℕ → ℝ)), ∃ n, 0 < partialSum z n := by
  rw [ae_iff]
  apply le_antisymm _ zero_le
  have ht := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hcontract
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds ht
  intro n
  refine (measure_mono ?_).trans (measure_belowThrough_le ν hb n)
  intro z hz j _
  exact le_of_not_gt (fun hp => hz ⟨j, hp⟩)

/-- The expected occupation before the first ascent has finite mass. -/
theorem isFiniteMeasure_beforeAscentOccupation (ν : ProbabilityMeasure ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hcontract : (∫⁻ y, lowerTailWeight b y ∂(ν : Measure ℝ)) < 1) :
    IsFiniteMeasure (beforeAscentOccupation ν) := by
  constructor
  rw [beforeAscentOccupation, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.map_apply (measurable_partialSum _) MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ]
  apply lt_of_le_of_lt (ENNReal.tsum_le_tsum (measure_belowThrough_le ν hb)) _
  rw [ENNReal.tsum_geometric]
  exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hcontract)


theorem beforeAscentOccupation_Ioi (ν : ProbabilityMeasure ℝ) :
    beforeAscentOccupation ν (Ioi 0) = 0 := by
  rw [beforeAscentOccupation, Measure.sum_apply _ measurableSet_Ioi, ENNReal.tsum_eq_zero]
  intro n
  rw [Measure.map_apply (measurable_partialSum n) measurableSet_Ioi,
    Measure.restrict_apply ((measurable_partialSum n) measurableSet_Ioi)]
  apply measure_mono_null (t := ∅) _ measure_empty
  rintro z ⟨hz, hz'⟩
  exact False.elim ((not_lt_of_ge (hz' n le_rfl)) hz)

private theorem lintegral_belowThrough_next (ν : ProbabilityMeasure ℝ) (n : ℕ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z in belowThrough n, f (z n) ∂(iidLaw ν : Measure (ℕ → ℝ))) =
      (iidLaw ν : Measure (ℕ → ℝ)) (belowThrough n) * ∫⁻ x, f x ∂(ν : Measure ℝ) := by
  let P : Measure (ℕ → ℝ) := iidLaw ν
  let B : Set (Fin n → ℝ) := {p | ∀ j ≤ n, prefixSum p j ≤ 0}
  have hB : MeasurableSet B := by
    have he : B = ⋂ j : ℕ, ⋂ _ : j ≤ n, {p | prefixSum p j ≤ 0} := by
      ext p
      simp [B]
    rw [he]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_prefixSum n j) measurable_const
  have he : prefixVec n ⁻¹' B = belowThrough n := by
    ext z
    constructor
    · intro hz j hj
      exact prefixSum_prefixVec z hj ▸ hz j hj
    · intro hz j hj
      exact (prefixSum_prefixVec z hj).symm ▸ hz j hj
  let L : (Fin n → ℝ) → ℝ≥0∞ := B.indicator 1
  let G (z : ℕ → ℝ) := f (z 0)
  have hL : Measurable L := measurable_const.indicator hB
  have hG : Measurable G := hf.comp (measurable_pi_apply 0)
  have hm := (indepFun_prefix_shift ν n).map_prod_eq_prod_map_map
    (measurable_prefixVec n).aemeasurable (measurable_shift n).aemeasurable
  rw [iidLaw_map_shift] at hm
  have htest : Measurable (fun p : (Fin n → ℝ) × (ℕ → ℝ) => L p.1 * G p.2) :=
    (hL.comp measurable_fst).mul (hG.comp measurable_snd)
  calc
    _ = ∫⁻ z, L (prefixVec n z) * G (shift n z) ∂P := by
      rw [← lintegral_indicator (measurableSet_belowThrough n)]
      apply lintegral_congr
      intro z
      have hh : prefixVec n z ∈ B ↔ z ∈ belowThrough n := Set.ext_iff.mp he z
      by_cases hz : z ∈ belowThrough n
      · simp [L, hh.mpr hz, hz, G, shift]
      · simp [L, mt hh.mp hz, hz]
    _ = ∫⁻ p, L p.1 * G p.2 ∂(P.map (prefixVec n)).prod P := by
      rw [← hm, lintegral_map htest ((measurable_prefixVec n).prodMk (measurable_shift n))]
    _ = _ := by
      have hleft : (∫⁻ p, L p ∂P.map (prefixVec n)) = P (belowThrough n) := by
        dsimp only [L]
        rw [lintegral_indicator_one hB, Measure.map_apply (measurable_prefixVec n) hB, he]
      have hright : (∫⁻ z, G z ∂P) = ∫⁻ y, f y ∂(ν : Measure ℝ) := by
        rw [← map_coord ν 0, lintegral_map hf (measurable_pi_apply 0)]
      rw [lintegral_prod_mul hL.aemeasurable hG.aemeasurable, hleft, hright]

/-- The first ladder height has a finite first moment when the one-step law has
finite positive first moment and admits a contracting negative exponential moment. -/
theorem integrable_firstLadderLaw (ν : ProbabilityMeasure ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hcontract : (∫⁻ y, lowerTailWeight b y ∂(ν : Measure ℝ)) < 1)
    (hstep : (∫⁻ y, ENNReal.ofReal y ∂(ν : Measure ℝ)) < ⊤) :
    Integrable id (firstLadderLaw ν) := by
  have hpos : 0 ≤ᵐ[firstLadderLaw ν] id :=
    (ae_iff.mpr (firstLadderLaw_Ioi_compl ν)).mono fun _ h => le_of_lt h
  refine ⟨measurable_id.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hpos).mpr ?_⟩
  change (∫⁻ y, ENNReal.ofReal y ∂firstLadderLaw ν) < ⊤
  rw [firstLadderLaw, lintegral_sum_measure, tsum_eq_zero_add' ENNReal.summable]
  have hzero : (∫⁻ y, ENNReal.ofReal y ∂ascentSlice ν 0) = 0 := by
    rw [ascentSlice, lintegral_map ENNReal.measurable_ofReal (measurable_partialSum 0)]
    simp [partialSum]
  rw [hzero, zero_add]
  have hbound (n : ℕ) : (∫⁻ y, ENNReal.ofReal y ∂ascentSlice ν (n + 1)) ≤
      (iidLaw ν : Measure (ℕ → ℝ)) (belowThrough n) * ∫⁻ y, ENNReal.ofReal y ∂(ν : Measure ℝ) := by
    rw [← lintegral_belowThrough_next ν n ENNReal.measurable_ofReal, ascentSlice,
      lintegral_map ENNReal.measurable_ofReal (measurable_partialSum (n + 1))]
    have hsub : firstAscentAt (n + 1) ⊆ belowThrough n :=
      fun z hz j hj => hz.2 j (Nat.lt_succ_of_le hj)
    calc
      _ ≤ ∫⁻ z in belowThrough n, ENNReal.ofReal (partialSum z (n + 1))
          ∂(iidLaw ν : Measure (ℕ → ℝ)) := lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
      _ ≤ _ := by
        apply setLIntegral_mono' (measurableSet_belowThrough n)
        intro z hz
        apply ENNReal.ofReal_mono
        change ∑ i ∈ Finset.range (n + 1), z i ≤ z n
        rw [Finset.sum_range_succ]
        exact add_le_of_nonpos_left (hz n le_rfl)
  let T := ∫⁻ y, ENNReal.ofReal y ∂(ν : Measure ℝ)
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hbound) ?_
  change (∑' n, (iidLaw ν : Measure (ℕ → ℝ)) (belowThrough n) * T) < ⊤
  rw [ENNReal.tsum_mul_right]
  apply ENNReal.mul_lt_top _ hstep
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (measure_belowThrough_le ν hb)) ?_
  rw [ENNReal.tsum_geometric]
  exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hcontract)


end GrowthFragmentationMartingales.N22
