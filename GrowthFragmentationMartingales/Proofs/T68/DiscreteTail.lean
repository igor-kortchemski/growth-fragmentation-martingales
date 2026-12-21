/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.LargestRows
public import GrowthFragmentationMartingales.Proofs.P66.AtomLimit
public import GrowthFragmentationMartingales.Proofs.P66.LargestChain
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import GrowthFragmentationMartingales.Proofs.T68.ChainExcursion

public section

open GrowthFragmentationMartingales.P66
open Asymptotics Filter MeasureTheory ProbabilityTheory Set SelfSimilarMarkovChains PlanarMapsGrowthFragmentations
open scoped Topology
open BGW.Probability.TimeChange
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.T68

/-- The ratio of the upper harmonic weight to the retained-chain weight.
For the pointed walk this is exactly twice the half-perimeter. -/
noncomputable def perimeterHittingWeight (rule : PerimeterRule) (q : ℕ → NNReal)
    (γ : ℝ) (p : ℕ) : ℝ := hUp p / perimeterWeight rule q γ p

theorem perimeterHittingWeight_pointed (q : ℕ → NNReal) (γ : ℝ) (p : ℕ) :
    perimeterHittingWeight .pointed q γ p = 2 * p := by
  change hUp p / hDown p = _
  rw [P61.hUp_eq_two_mul_hDown, mul_div_assoc, div_self (N12.hDown_pos p).ne', mul_one]

theorem perimeterHittingWeight_largest (q : ℕ → NNReal) (γ : ℝ) (p : ℕ) :
    perimeterHittingWeight .largest q γ p = fUp q γ p := by
  unfold perimeterHittingWeight perimeterWeight tiltedPartition fUp
  rfl

/-- The upper harmonic weight yields a nonnegative supermartingale
potential for each of the two absorbed perimeter chains. -/
theorem perimeterAtom_hittingWeight_le {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {rule : PerimeterRule} (hr : rule ≠ .infinite) (p : ℕ) :
    (∑' k : ℕ, perimeterAtom rule q γ p k * ENNReal.ofReal (perimeterHittingWeight rule q γ k)) ≤
      ENNReal.ofReal (perimeterHittingWeight rule q γ p) := by
  by_cases hp : p = 0
  · subst p
    rw [tsum_eq_single 0]
    · simp [perimeterAtom]
    · intro k hk
      simp [perimeterAtom, hk]
  have hw (k : ℕ) : 0 < perimeterWeight rule q γ k := by
    cases rule with
    | infinite => exact (hr rfl).elim
    | largest => exact tiltedPartition_pos hq k
    | pointed => exact N12.hDown_pos k
  have hs (k : ℤ) : 0 ≤ stepLaw q γ k := by
    have := hq.2.2.1
    unfold stepLaw
    split <;> positivity
  have hup (k : ℕ) : 0 ≤ hUp k := by
    rw [P61.hUp_eq_two_mul_hDown]
    positivity [N12.hDown_pos k]
  have hf (k : ℕ) : 0 ≤ splitFactor rule p k ∧ splitFactor rule p k ≤ 1 := by
    cases rule <;> simp only [splitFactor]
    · exact ⟨zero_le_one, le_rfl⟩
    · split <;> (try split) <;> norm_num
    · exact ⟨zero_le_one, le_rfl⟩
  let v (k : ℕ) := stepLaw q γ ((k : ℤ) - p) * hUp k / perimeterWeight rule q γ p
  have hsum : HasSum v (perimeterHittingWeight rule q γ p) :=
    (hUp_stepLaw_hasSum hq (Nat.pos_of_ne_zero hp)).div_const _
  calc
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (v k) := by
      apply ENNReal.tsum_le_tsum
      intro k
      rw [perimeterAtom, ite_eq_right hp, ← ENNReal.ofReal_mul
        (mul_nonneg (mul_nonneg (hf k).1 (hs _)) (div_nonneg (hw k).le (hw p).le))]
      apply ENNReal.ofReal_le_ofReal
      unfold perimeterHittingWeight v
      have he : splitFactor rule p k * stepLaw q γ ((k : ℤ) - p) *
          (perimeterWeight rule q γ k / perimeterWeight rule q γ p) *
          (hUp k / perimeterWeight rule q γ k) =
          splitFactor rule p k * (stepLaw q γ ((k : ℤ) - p) * hUp k / perimeterWeight rule q γ p) := by
        field_simp [(hw p).ne', (hw k).ne']
      rw [he]
      exact mul_le_of_le_one_left (div_nonneg (mul_nonneg (hs _) (hup k)) (hw p).le) (hf k).2
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun k => div_nonneg (mul_nonneg (hs _) (hup k)) (hw p).le) hsum.summable, hsum.tsum_eq]

private theorem translated_perimeter_hitting_row {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {rule : PerimeterRule} (hr : rule ≠ .infinite) (i : ℕ) :
    (∑' j : ℕ, ChainBasic.natKernel (perimeterKernel hq rule) i {j} *
        ENNReal.ofReal (perimeterHittingWeight rule q γ (j-1))) ≤
      ENNReal.ofReal (perimeterHittingWeight rule q γ (i-1)) := by
  let W (j : ℕ) := ENNReal.ofReal (perimeterHittingWeight rule q γ (j-1))
  let p := perimeterKernel hq rule
  change (∑' j : ℕ, ChainBasic.natKernel p i {j} * W j) ≤ W i
  have he : (∫⁻ j, W j ∂ChainBasic.natKernel p i) =
      ∑' j : ℕ, ChainBasic.natKernel p i {j} * W j := by
    rw [lintegral_countable']
    apply tsum_congr
    intro j
    exact mul_comm _ _
  rw [← he]
  by_cases hi : 0 < i
  · rw [ChainBasic.natKernel_apply_of_pos p hi,
      lintegral_map (measurable_of_countable W) (measurable_of_countable _), lintegral_countable']
    simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    rw [← Equiv.pnatEquivNat.symm.tsum_eq]
    change (∑' j : ℕ, W (j+1) * perimeterAtom rule q γ (i-1) j) ≤ W i
    simpa only [W, Nat.add_sub_cancel, mul_comm] using perimeterAtom_hittingWeight_le hq hr (i-1)
  · have hi0 : i = 0 := by omega
    subst i
    rw [show ChainBasic.natKernel p 0 = Measure.dirac 0 by rfl,
      lintegral_dirac' _ (measurable_of_countable W)]

/-- An all-time excursion from low to high perimeter is bounded by the
ratio of the two barriers for the hitting potential. Applies to the
ordinary and pointed absorbed watches once their chain laws are in hand. -/
theorem measure_perimeter_lowThenHigh_le {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {rule : PerimeterRule} (hr : rule ≠ .infinite)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℕ+} {p : ℕ+} (hX : IsChain (perimeterKernel hq rule) p X μ)
    {z y : ℝ} (hy : 0 < y) {B C : ℝ≥0∞}
    (hB : ∀ k : ℕ, y ≤ k → B ≤ ENNReal.ofReal (perimeterHittingWeight rule q γ k))
    (hC : ∀ k : ℕ, (k : ℝ) ≤ z → ENNReal.ofReal (perimeterHittingWeight rule q γ k) ≤ C) :
    B * μ {w | ∃ i j, i ≤ j ∧ (((X i w).val - 1 : ℕ) : ℝ) ≤ z ∧
      y ≤ (((X j w).val - 1 : ℕ) : ℝ)} ≤ C := by
  let Y (w : Ω) (i : ℕ) : ℕ := (X i w).val
  have hY : Measurable Y := Measurable.of_eval (fun i =>
    (measurable_of_countable _).comp (hX.measurable i))
  have hs : {w | ∃ i j, i ≤ j ∧ (((X i w).val - 1 : ℕ) : ℝ) ≤ z ∧
      y ≤ (((X j w).val - 1 : ℕ) : ℝ)} = Y ⁻¹' lowThenHighEvent (z+1) (y+1) := by
    ext w
    have H (i : ℕ) : (((X i w).val - 1 : ℕ) : ℝ) = (X i w).val - 1 := by
      rw [Nat.cast_sub (X i w).pos, Nat.cast_one]
    simp only [H, Set.mem_ofPred, mem_preimage, lowThenHighEvent, Y, sub_le_iff_le_add, le_sub_iff_add_le]
  rw [hs, ← Measure.map_apply hY (measurableSet_lowThenHighEvent _ _)]
  rw [show μ.map Y = _ from ChainBasic.IsChain.map_nat_eq_canonical hX]
  apply measure_lowThenHigh_le_of_row (fun j => ENNReal.ofReal (perimeterHittingWeight rule q γ (j-1)))
    (translated_perimeter_hitting_row hq hr)
  · intro j hj
    have hj0 : 1 ≤ j := by by_contra! h; interval_cases j; simp at hj; linarith
    apply hB
    rw [Nat.cast_sub hj0, Nat.cast_one]
    linarith
  · intro j hj
    by_cases hj0 : 1 ≤ j
    · apply hC
      rw [Nat.cast_sub hj0, Nat.cast_one]
      linarith
    · have he : j = 0 := by omega
      subst j
      simp only [Nat.zero_sub, perimeterHittingWeight, P61.hUp_eq_two_mul_hDown,
        Nat.cast_zero, mul_zero, zero_mul, zero_div, ENNReal.ofReal_zero]
      exact zero_le

/-- The locally largest retained chain has a hitting potential of order
`p^(θ+3/2)`. -/
theorem largest_hittingWeight_equivalent {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) :
    ∃ B : ℝ, 0 < B ∧ (perimeterHittingWeight .largest q γ) ~[atTop]
      fun k => B * (k : ℝ) ^ (θ+3/2) := by
  obtain ⟨C,hC,h⟩ := perimeterWeight_equivalent hq .largest
  refine ⟨(2 / Real.sqrt Real.pi) / C, by positivity, ?_⟩
  have H := hUp_equivalent.div h
  apply H.trans (Filter.EventuallyEq.isEquivalent ?_)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  change 2 / Real.sqrt Real.pi * (k : ℝ) ^ (1/2 : ℝ) /
    (C * (k : ℝ) ^ (-θ-1)) = (2 / Real.sqrt Real.pi / C) * (k : ℝ) ^ (θ+3/2)
  rw [show θ+3/2 = (1/2 : ℝ) - (-θ-1) by ring, Real.rpow_sub hk' (1/2) (-θ-1)]
  exact (div_mul_div_comm (2 / Real.sqrt Real.pi) C ((k : ℝ) ^ (1/2 : ℝ))
    ((k : ℝ) ^ (-θ-1))).symm

/-- Uniform power bounds on the locally largest hitting potential, with
only the lower bound requiring a large perimeter. -/
theorem largest_hittingWeight_power_bounds {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) :
    ∃ (L U : ℝ) (N : ℕ), 0 < L ∧ 0 < U ∧
      (∀ k ≥ N, L * (k : ℝ) ^ (θ+3/2) ≤ perimeterHittingWeight .largest q γ k) ∧
      ∀ k, perimeterHittingWeight .largest q γ k ≤ U * (k : ℝ) ^ (θ+3/2) := by
  obtain ⟨C,hC,h⟩ := largest_hittingWeight_equivalent hq
  let a := θ+3/2
  let W := perimeterHittingWeight .largest q γ
  have ha : 0 < a := by dsimp [a]; linarith [hq.2.2.2.1]
  have hw (k : ℕ) : 0 ≤ W k := by
    change 0 ≤ hUp k / perimeterWeight .largest q γ k
    rw [P61.hUp_eq_two_mul_hDown]
    exact div_nonneg (by positivity [N12.hDown_pos k]) (tiltedPartition_pos hq k).le
  have hz : ∀ᶠ k : ℕ in atTop, C * (k : ℝ) ^ a ≠ 0 :=
    (eventually_gt_atTop (0 : ℕ)).mono fun k hk =>
      mul_ne_zero hC.ne' (Real.rpow_pos_of_pos (by exact_mod_cast hk) _).ne'
  have H := (isEquivalent_iff_tendsto_one hz).mp h
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((H.eventually_const_lt (show (1/2 : ℝ) < 1 by norm_num)).and
      (H.eventually_lt_const (show (1:ℝ) < 2 by norm_num)))
  let U := 2*C + ∑ j ∈ Finset.range (N+1), W j
  have hU : 0 < U := add_pos_of_pos_of_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hw j)
  refine ⟨C/2,U,N+1,half_pos hC,hU,?_,?_⟩
  · intro k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have h := (lt_div_iff₀ (mul_pos hC (Real.rpow_pos_of_pos hk' a))).mp ((hN k (by omega)).1)
    change C/2 * (k : ℝ) ^ a ≤ W k
    linarith
  · intro k
    by_cases hk0 : k = 0
    · subst k
      have hW : W 0 = 0 := by
        simp only [W, perimeterHittingWeight, P61.hUp_eq_two_mul_hDown, Nat.cast_zero,
          mul_zero, zero_mul, zero_div]
      change W 0 ≤ U * ((0 : ℕ) : ℝ) ^ a
      rw [hW, Nat.cast_zero, Real.zero_rpow ha.ne', mul_zero]
    have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
    by_cases hnk : N ≤ k
    · have h := (div_lt_iff₀ (mul_pos hC (Real.rpow_pos_of_pos hk a))).mp ((hN k hnk).2)
      change W k ≤ U * (k : ℝ) ^ a
      exact h.le.trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hw j))
          (Real.rpow_nonneg hk.le _))
    · have hs : W k ≤ ∑ j ∈ Finset.range (N+1), W j :=
        Finset.single_le_sum (fun j _ => hw j) (Finset.mem_range.mpr (by omega))
      change W k ≤ U * (k : ℝ) ^ a
      have hU' : (∑ j ∈ Finset.range (N+1), W j) ≤ U :=
        le_add_of_nonneg_left (by positivity)
      exact hs.trans (hU'.trans (le_mul_of_one_le_right hU.le
        (Real.one_le_rpow (by exact_mod_cast Nat.pos_of_ne_zero hk0) ha.le)))

/-- The probability of a high excursion for the largest-retained chain
is bounded uniformly in its starting state and over the whole discrete
career by a constant times `(low/high)^(θ+3/2)`. -/
theorem exists_measureReal_largest_lowThenHigh_le {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) :
    ∃ (D : ℝ) (N : ℕ), 0 < D ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {X : ℕ → Ω → ℕ+} {p : ℕ+}, IsChain (perimeterKernel hq .largest) p X μ →
        ∀ {z y : ℝ}, 0 ≤ z → 0 < y → (N : ℝ) ≤ y →
          μ.real {w | ∃ i j, i ≤ j ∧ (((X i w).val - 1 : ℕ) : ℝ) ≤ z ∧
            y ≤ (((X j w).val - 1 : ℕ) : ℝ)} ≤ D * (z/y) ^ (θ+3/2) := by
  obtain ⟨L,U,N,hL,hU,hlo,hhi⟩ := largest_hittingWeight_power_bounds hq
  let a := θ+3/2
  have ha : 0 < a := by dsimp [a]; linarith [hq.2.2.2.1]
  refine ⟨U/L,N,div_pos hU hL,?_⟩
  intro Ω _ μ _ X p hX z y hz hy hNy
  have hLy := mul_pos hL (Real.rpow_pos_of_pos hy a)
  have hUz := mul_nonneg hU.le (Real.rpow_nonneg hz a)
  have H := measure_perimeter_lowThenHigh_le hq (by decide) hX (z := z) hy
    (B := ENNReal.ofReal (L*y^a)) (C := ENNReal.ofReal (U*z^a)) (by
      intro k hk
      apply ENNReal.ofReal_le_ofReal
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy.le hk ha.le) hL.le).trans
        (hlo k (by exact_mod_cast hNy.trans hk))) (by
      intro k hk
      apply ENNReal.ofReal_le_ofReal
      exact (hhi k).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hk ha.le) hU.le))
  have Hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hLy.le, ENNReal.toReal_ofReal hUz] at Hr
  change _ ≤ U/L * (z/y)^a
  rw [Real.div_rpow hz hy.le, div_mul_div_comm]
  exact (le_div_iff₀ hLy).mpr (by simpa only [measureReal_def, mul_comm] using Hr)

/-- The pointed chain has the corresponding all-time bound with the
first power of the threshold ratio. -/
theorem measureReal_pointed_lowThenHigh_le {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℕ+} {p : ℕ+}
    (hX : IsChain (perimeterKernel hq .pointed) p X μ)
    {z y : ℝ} (hz : 0 ≤ z) (hy : 0 < y) :
    μ.real {w | ∃ i j, i ≤ j ∧ (((X i w).val - 1 : ℕ) : ℝ) ≤ z ∧
      y ≤ (((X j w).val - 1 : ℕ) : ℝ)} ≤ z/y := by
  have H := measure_perimeter_lowThenHigh_le hq (by decide) hX (z := z) hy
    (B := ENNReal.ofReal (2*y)) (C := ENNReal.ofReal (2*z))
    (fun k hk => ENNReal.ofReal_le_ofReal (by rw [perimeterHittingWeight_pointed]; linarith))
    (fun k hk => ENNReal.ofReal_le_ofReal (by rw [perimeterHittingWeight_pointed]; linarith))
  have Hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at Hr
  apply (le_div_iff₀ hy).mpr
  simp only [measureReal_def]
  linarith

/-- The discrete small-entrance bound for the actual largest-cycle watch
under ordinary Boltzmann laws, without a finite observation horizon. -/
theorem exists_measureReal_boltzmann_largest_lowThenHigh_le
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) :
    ∃ (D : ℝ) (N : ℕ), 0 < D ∧
      ∀ (A : EdgePeelingAlgorithm), A.IsExhaustive → ∀ {ℓ : ℕ}, 0 < ℓ →
      ∀ {z y : ℝ}, 0 ≤ z → 0 < y → (N : ℝ) ≤ y →
        (boltzmannLaw q ℓ).real {u | ∃ i j, i ≤ j ∧ (A.perimLargest u i : ℝ) ≤ z ∧
          y ≤ (A.perimLargest u j : ℝ)} ≤ D * (z/y) ^ (θ+3/2) := by
  obtain ⟨D,N,hD,H⟩ := exists_measureReal_largest_lowThenHigh_le.{1} hq
  refine ⟨D,N,hD,?_⟩
  intro A hA ℓ hℓ z y hz hy hNy
  let : IsProbabilityMeasure (boltzmannLaw q ℓ) := P64.isProbabilityMeasure_boltzmannLaw hq hℓ
  obtain ⟨P,hP,hX⟩ := exists_isChain_perimLargest hq A hA hℓ
  have he : {u | ∃ i j, i ≤ j ∧ (A.perimLargest u i : ℝ) ≤ z ∧ y ≤ (A.perimLargest u j : ℝ)}
      =ᵐ[boltzmannLaw q ℓ] {u | ∃ i j, i ≤ j ∧ (P i u : ℝ) ≤ z ∧ y ≤ (P j u : ℝ)} := by
    filter_upwards [hP] with u hu
    simp only [hu]
  rw [measureReal_def, measure_congr he, ← measureReal_def]
  have hn (n : ℕ) : n.succPNat.val - 1 = n := Nat.succ_sub_one n
  simpa only [hn] using H hX hz hy hNy

/-- On any coupling of ordinary maps, excursions after a summably
shrinking entrance threshold vanish almost surely, uniformly over all
later watched indices. -/
theorem ae_boltzmann_largest_small_excursions
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (m : ℕ → Ω → BMap) (hm : ∀ n, Measurable (m n))
    (p : ℕ → ℕ) (hp : ∀ n, 0 < p n) (hpInf : Tendsto p atTop atTop)
    (hlaw : ∀ n, μ.map (m n) = boltzmannLaw q (p n))
    (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hs : Summable (fun n => (ε n) ^ (θ+3/2))) :
    ∀ᵐ w ∂μ, ∀ δ > 0, ∀ᶠ n in atTop, ∀ i j : ℕ, i ≤ j →
      (A.perimLargest (m n w) i : ℝ) ≤ ε n * p n →
        (A.perimLargest (m n w) j : ℝ) / p n ≤ δ := by
  obtain ⟨D,N,hD,H⟩ := exists_measureReal_boltzmann_largest_lowThenHigh_le hq
  let a := θ+3/2
  have hbase (d : ℝ) (hd : 0 < d) :
      ∀ᵐ w ∂μ, ∀ᶠ n in atTop, ∀ i j : ℕ, i ≤ j →
        (A.perimLargest (m n w) i : ℝ) ≤ ε n * p n →
        (A.perimLargest (m n w) j : ℝ) < d * p n := by
    let B (n : ℕ) : Set BMap := (fun u i => A.perimLargest u i) ⁻¹'
      lowThenHighEvent (ε n * p n) (d * p n)
    have hmeas (n : ℕ) : NullMeasurableSet (B n) (boltzmannLaw q (p n)) := by
      obtain ⟨P,hP,hX⟩ := exists_isChain_perimLargest hq A hA (hp n)
      let Y (u : BMap) (i : ℕ) := P i u
      have hY : Measurable Y := Measurable.of_eval (fun i =>
        (measurable_of_countable (fun j : ℕ+ => j.val - 1)).comp (hX.measurable i))
      apply ((measurableSet_lowThenHighEvent _ _).preimage hY).nullMeasurableSet.congr
      filter_upwards [hP] with u hu
      have he : Y u = fun i => A.perimLargest u i := funext hu
      change (Y u ∈ lowThenHighEvent _ _) = ((fun i => A.perimLargest u i) ∈ lowThenHighEvent _ _)
      rw [he]
    have hlarge : ∀ᶠ n in atTop, (N : ℝ) ≤ d * p n := by
      have ht : Tendsto (fun n => (p n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hpInf
      have hh := Filter.Tendsto.eventually_ge_atTop ht ((N : ℝ) / d)
      exact hh.mono (fun n hn => by rw [mul_comm d]; exact (div_le_iff₀ hd).mp hn)
    let E (n : ℕ) := if (N : ℝ) ≤ d * p n then (m n) ⁻¹' B n else ∅
    have hbound (n : ℕ) : μ (E n) ≤ ENNReal.ofReal ((D / d^a) * (ε n)^a) := by
      by_cases hn : (N : ℝ) ≤ d * p n
      · rw [show E n = (m n) ⁻¹' B n from ite_eq_left hn,
          ← Measure.map_apply₀ (hm n).aemeasurable ((hlaw n).symm ▸ hmeas n), hlaw n]
        have hp' : (0 : ℝ) < p n := by exact_mod_cast hp n
        have h := H A hA (hp n) (mul_nonneg (hε n) hp'.le) (mul_pos hd hp') hn
        have hmass : boltzmannLaw q (p n) (B n) ≠ ⊤ := by
          let : IsProbabilityMeasure (boltzmannLaw q (p n)) :=
            P64.isProbabilityMeasure_boltzmannLaw hq (hp n)
          exact ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
        rw [← ENNReal.ofReal_toReal hmass]
        apply ENNReal.ofReal_le_ofReal
        refine h.trans_eq ?_
        change D * (ε n * (p n : ℝ) / (d * (p n : ℝ))) ^ a = _
        rw [mul_div_mul_right _ _ hp'.ne', Real.div_rpow (hε n) hd.le]
        ring
      · rw [show E n = ∅ from ite_eq_right hn, measure_empty]
        exact zero_le
    have hsum : (∑' n, μ (E n)) ≠ ⊤ :=
      ne_of_lt ((ENNReal.tsum_le_tsum hbound).trans_lt
        (lt_top_iff_ne_top.mpr (hs.mul_left (D / d^a)).tsum_ofReal_ne_top))
    filter_upwards [ae_eventually_notMem hsum] with w hw
    filter_upwards [hw, hlarge] with n hn hN i j hij hi
    have H : w ∉ (m n) ⁻¹' B n := by simpa only [E, hN, ite_true] using hn
    by_contra! h
    exact H ⟨i,j,hij,hi,h⟩
  have hrat (k : ℕ) := hbase (1 / ((k : ℝ)+1)) (by positivity)
  filter_upwards [ae_all_iff.mpr hrat] with w hw δ hδ
  obtain ⟨k,hk⟩ := exists_nat_ge (1/δ)
  have he : 1 / ((k : ℝ)+1) ≤ δ := by
    apply (div_le_iff₀ (by positivity)).mpr
    have H := (div_le_iff₀ hδ).mp hk
    nlinarith
  filter_upwards [hw k] with n hn i j hij hi
  have hp' : (0 : ℝ) < p n := by exact_mod_cast hp n
  exact ((div_lt_iff₀ hp').mpr (hn i j hij hi)).le.trans he

end GrowthFragmentationMartingales.T68
