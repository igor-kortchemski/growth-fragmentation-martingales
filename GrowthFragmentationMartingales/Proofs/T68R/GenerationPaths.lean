/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.CellPaths
public import GrowthFragmentationMartingales.Proofs.T68R.HeightDensity
public import GrowthFragmentationMartingales.Proofs.P41.GenHistory
public import GrowthFragmentationMartingales.Proofs.S42.TiltedRegularity

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

private theorem eq_of_rightContinuous_evalRat {E : Type*} [TopologicalSpace E] [T2Space E]
    {f g : ℝ≥0 → E} (hf : ∀ t, ContinuousWithinAt f (Ioi t) t)
    (hg : ∀ t, ContinuousWithinAt g (Ioi t) t) (h : CadlagPath.evalRat f = CadlagPath.evalRat g) :
    f = g := by
  funext t
  let R : Set ℝ≥0 := range fun q : ℚ => Real.toNNReal q
  have hne : (𝓝[>] t ⊓ 𝓟 R).NeBot := by
    refine inf_principal_neBot_iff.mpr fun U hU => ?_
    obtain ⟨v, htv, hv⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
    obtain ⟨q, _, hq, hq'⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).mp htv
    exact ⟨_, hv ⟨hq, hq'⟩, q, rfl⟩
  have hf' := (hf t).tendsto.mono_left (inf_le_left (b := 𝓟 R))
  have hg' := (hg t).tendsto.mono_left (inf_le_left (b := 𝓟 R))
  refine tendsto_nhds_unique hf' (hg'.congr' ?_)
  filter_upwards [mem_inf_of_right (mem_principal_self R)] with s hs
  obtain ⟨q, rfl⟩ := hs
  exact (congrFun h q).symm

/-- Coordinate càdlàg regularity transfers through the upper tilt at
a fixed generation. It is tested by the Borel set of rational
evaluations of càdlàg paths. -/
theorem ae_upperTilted_cellAt_isCadlag {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {α ω : ℝ} (hξ : IsCellDriving c ξ ζ μ) {P : Measure (Ω × (ℕ → ℕ))}
    (hP : IsTiltedLaw α 1 ξ ζ μ ω P)
    (h : ∀ᵐ w ∂μ, ∀ u, IsCadlag (cellAt α 1 (ξ w) (ζ w) u)) :
    ∀ᵐ w ∂P, ∀ u, IsCadlag (cellAt α 1 (ξ w.1) (ζ w.1) u) := by
  rw [ae_all_iff]
  intro u
  let X (w : Ω) := cellAt α 1 (ξ w) (ζ w) u
  let S : Set (ℚ → ℝ) := range fun f : CadlagPath ℝ => CadlagPath.evalRat f
  let A := (fun w => CadlagPath.evalRat (X w)) ⁻¹' Sᶜ
  have hA : MeasurableSet[genFiltration α 1 ξ ζ u.length] A := by
    have hEval (r : ℚ) : Measurable[genFiltration α 1 ξ ζ u.length] (fun w => X w ((r : ℝ).toNNReal)) :=
      @N20.measurable_cellAt_generation Ω mΩ μ c ξ ζ α 1 hξ _ u le_rfl (Real.toNNReal r)
    let : MeasurableSpace Ω := genFiltration α 1 ξ ζ u.length
    have H : Measurable (fun w => CadlagPath.evalRat (X w)) :=
      Measurable.of_eval hEval
    exact H CadlagPath.measurableEmbedding_evalRat.measurableSet_range.compl
  have hn : μ A = 0 := by
    apply (measure_eq_zero_iff_ae_notMem (μ := μ) (s := A)).mpr
    filter_upwards [h] with w hw
    exact fun hbad => hbad ⟨⟨X w, hw u⟩, rfl⟩
  filter_upwards [N28.ae_tilted_of_ae_generation hξ hP hA hn] with w hw
  obtain ⟨f, hf⟩ : CadlagPath.evalRat (X w.1) ∈ S := not_not.mp hw
  have he := eq_of_rightContinuous_evalRat
    (fun t => N26.tendsto_cellAt_nhdsGT (α := α) (x := 1) (l := ζ w.1)
      (fun j => (hξ.isDriver j).cadlag w.1) u t)
    f.isCadlag.isRightContinuous hf.symm
  exact he.symm ▸ f.isCadlag

/-- The power in cells beyond generation `n`. The enriched population
records the generation as well as the current size. -/
@[expose] noncomputable def generationPowerTail (α p : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞)
    (n : ℕ) (t : ℝ≥0) : ℝ≥0∞ :=
  ∑' u : {u : Ulam // n < u.length}, ENNReal.ofReal (cellAt α 1 y ζ u t ^ p)

theorem measurable_generationPowerTail_enriched {Ω : Type} [MeasurableSpace Ω]
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} {α p : ℝ} (hp : 0 < p)
    (n : ℕ) {s T : ℝ≥0} (hs : s ≤ T) :
    Measurable[enrichedFiltration α 1 ξ ζ T] (fun w => generationPowerTail α p (ξ w) (ζ w) n s) := by
  classical
  let F (z : ℝ × ℕ) := if n < z.2 then ENNReal.ofReal (z.1 ^ p) else 0
  have hm : Measurable F := Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    (by fun_prop) measurable_const
  have H (w : Ω) : generationPowerTail α p (ξ w) (ζ w) n s =
      ∫⁻ z, F z ∂enrichedPop α 1 (ξ w) (ζ w) s := by
    let S : Set Ulam := {u | n < u.length}
    let Y (u : Ulam) := ENNReal.ofReal (cellAt α 1 (ξ w) (ζ w) u s ^ p)
    have hS : generationPowerTail α p (ξ w) (ζ w) n s = ∑' u, S.indicator Y u :=
      tsum_subtype S Y
    rw [hS, enrichedPop, lintegral_sum_measure]
    apply tsum_congr
    intro u
    by_cases h : 0 < cellAt α 1 (ξ w) (ζ w) u s
    · rw [ite_eq_left h, lintegral_dirac' _ hm]
      by_cases hg : n < u.length <;> simp [F, hg, S, Y]
    · have hzero := le_antisymm (le_of_not_gt h) (N26.cellAt_nonneg zero_le_one (ξ w) (ζ w) u s)
      simp [hzero, S, Y, Real.zero_rpow hp.ne']
  simp_rw [H]
  exact (Measure.measurable_lintegral hm).comp
    ((comap_measurable (fun w => enrichedPop α 1 (ξ w) (ζ w) s)).mono
      (le_iSup₂_of_le s hs le_rfl) le_rfl)

private theorem generationPowerTail_le_of_rat {α p : ℝ} (hp : 0 < p)
    {ξ : Ulam → Path} {ζ : Ulam → ℝ≥0∞} (hy : ∀ u, IsCadlag (ξ u))
    (n : ℕ) {T t : ℝ≥0} (ht : t < T) {b : ℝ≥0∞}
    (h : ∀ r : ℚ, (r : ℝ).toNNReal ≤ T →
      generationPowerTail α p ξ ζ n (r : ℝ).toNNReal ≤ b) :
    generationPowerTail α p ξ ζ n t ≤ b := by
  rw [generationPowerTail, ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  by_contra! hF
  let A (s : ℝ≥0) := ∑ u ∈ F, ENNReal.ofReal (cellAt α 1 ξ ζ (u : Ulam) s ^ p)
  have hA : Tendsto A (𝓝[>] t) (𝓝 (A t)) := by
    apply tendsto_finsetSum
    intro u _
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp
        (N26.tendsto_cellAt_nhdsGT (α := α) (x := 1) (l := ζ) hy u.val t))
  obtain ⟨v, hv, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hA (Ioi_mem_nhds hF))
  obtain ⟨r, _, hr, hr'⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).mp (lt_min hv ht)
  have H := hsub ⟨hr, hr'.trans_le (min_le_left _ _)⟩
  exact (not_lt_of_ge ((ENNReal.sum_le_tsum F).trans (h r (hr'.le.trans (min_le_right _ _))))) H

/-- The discarded generation powers converge to zero on compact
intervals under the upper-root tilt. -/
theorem ae_upperTilted_generationPowerTail_small {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {α p : ℝ} (ha : c.IsAdmissible p) (hα : α ≤ 0) (hξ : IsCellDriving c ξ ζ μ)
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsTiltedLaw α 1 ξ ζ μ p P) :
    ∀ᵐ w ∂P, ∀ (T : ℝ≥0) (ε : ℝ≥0∞), 0 < ε →
      ∃ n, ∀ t ≤ T, generationPowerTail α p (ξ w.1) (ζ w.1) n t ≤ ε := by
  classical
  let A (T : ℕ) (k n : ℕ) : Set Ω := {w | ∃ r : ℚ, (r : ℝ).toNNReal ≤ (T : ℝ≥0) ∧
    (1 : ℝ≥0∞) / (k + 1) < generationPowerTail α p (ξ w) (ζ w) n (r : ℝ).toNNReal}
  have hm (T k n : ℕ) : MeasurableSet[enrichedFiltration α 1 ξ ζ (T : ℝ≥0)] (A T k n) := by
    have H : A T k n = ⋃ r : {r : ℚ // (r : ℝ).toNNReal ≤ (T : ℝ≥0)},
        {w : Ω | (1 : ℝ≥0∞) / (k + 1) < generationPowerTail α p (ξ w) (ζ w) n (r.val : ℝ).toNNReal} := by
      ext w
      exact ⟨fun ⟨r, hr, hw⟩ => mem_iUnion.mpr ⟨⟨r, hr⟩, hw⟩,
        fun hw => let ⟨r, hr⟩ := mem_iUnion.mp hw; ⟨r.val, r.property, hr⟩⟩
    rw [H]
    exact MeasurableSet.iUnion fun r =>
      measurableSet_lt measurable_const (measurable_generationPowerTail_enriched ha.2.1 n r.property)
  have hanti (T k : ℕ) : Antitone (A T k) := by
    intro n m hnm w
    rintro ⟨r, hr, hw⟩
    refine ⟨r, hr, hw.trans_le ?_⟩
    exact ENNReal.tsum_mono_subtype (fun u : Ulam =>
      ENNReal.ofReal (cellAt α 1 (ξ w) (ζ w) u (r : ℝ).toNNReal ^ p))
      (show {u : Ulam | m < u.length} ⊆ {u : Ulam | n < u.length} from
        fun _ hu => hnm.trans_lt hu)
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  have hd (T k : ℕ) : μ (⋂ n, A T k n) = 0 := by
    apply (measure_eq_zero_iff_ae_notMem (μ := μ) (s := ⋂ n, A T k n)).mpr
    filter_upwards [ae_summable_cellAt_power_dominator hξ (α := α) ha zero_le_one]
      with w ⟨d, hsum, hdom⟩ hw
    let e : ℝ≥0∞ := (1 : ℝ≥0∞) / (k + 1)
    have he : 0 < e := ENNReal.div_pos one_ne_zero (by simp)
    obtain ⟨F, hF⟩ := ((ENNReal.tendsto_tsum_compl_atTop_zero hsum.ne).eventually
      (Iio_mem_nhds he)).exists
    let n := F.sup List.length
    obtain ⟨r, _, hr⟩ := mem_iInter.mp hw n
    apply hr.not_ge
    refine (ENNReal.tsum_le_tsum fun u : {u : Ulam // n < u.length} =>
      hdom u.val _).trans ((ENNReal.tsum_mono_subtype d
        (show {u : Ulam | n < u.length} ⊆ {u : Ulam | u ∉ F} from
          fun u hu hf => hu.not_ge (Finset.le_sup (f := List.length) hf))).trans hF.le)
  have H (T k : ℕ) : ∀ᵐ w ∂P, ∃ n, w.1 ∉ A T k n := by
    have hlim := tendsto_measure_iInter_atTop
      (μ := μ) (s := A T k)
      (fun n => ((N6.enrichedFiltration_le hξ α 1 _ _ (hm T k n))).nullMeasurableSet)
      (hanti T k) ⟨0, measure_ne_top _ _⟩
    rw [hd T k] at hlim
    have hlim' := tendsto_upperTilt_measure_popEvent_zero ha hα hξ hP (T : ℝ≥0)
      (A T k) (hm T k) hlim
    have hnull : P {w | ∀ n, w.1 ∈ A T k n} = 0 := by
      apply le_antisymm ?_ bot_le
      exact ge_of_tendsto' hlim' fun n => measure_mono fun w hw => hw n
    apply (measure_eq_zero_iff_ae_notMem.mp hnull).mono
    intro w hw
    exact not_forall.mp hw
  filter_upwards [ae_all_iff.mpr fun T : ℕ => ae_all_iff.mpr (H T)] with w hw
  intro T ε hε
  obtain ⟨a, haT⟩ := exists_nat_gt T
  have hlim : Tendsto (fun k : ℕ => (1 : ℝ≥0∞) / ((k : ℝ≥0∞) + 1)) atTop (𝓝 0) := by
    have H := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, one_div] using H
  obtain ⟨k, hk⟩ := (hlim.eventually_lt_const hε).exists
  obtain ⟨n, hn⟩ := hw a k
  refine ⟨n, fun t ht => (generationPowerTail_le_of_rat ha.2.1
    (fun u => (hξ.isDriver u).cadlag w.1) n (ht.trans_lt haT) ?_).trans hk.le⟩
  intro r hr
  exact le_of_not_gt fun h => hn ⟨r, hr, h⟩


noncomputable def generationDominator (α p : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞)
    (n : ℕ) (u : Ulam) : ℝ≥0∞ :=
  if u.length ≤ n then ⨆ r : ℚ, ENNReal.ofReal (cellAt α 1 y ζ u ((r : ℝ).toNNReal) ^ p) else 0

theorem generationDominator_ge {α p : ℝ} (hp : 0 < p)
    {ξ : Ulam → Path} {ζ : Ulam → ℝ≥0∞} (hy : ∀ u, IsCadlag (ξ u))
    {n : ℕ} {u : Ulam} (hu : u.length ≤ n) (t : ℝ≥0) :
    ENNReal.ofReal (cellAt α 1 ξ ζ u t ^ p) ≤ generationDominator α p ξ ζ n u := by
  let f (s : ℝ≥0) := ENNReal.ofReal (cellAt α 1 ξ ζ u s ^ p)
  have hc : Tendsto f (𝓝[>] t) (𝓝 (f t)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp
        (N26.tendsto_cellAt_nhdsGT (α := α) (x := 1) (l := ζ) hy u t))
  by_contra! h
  obtain ⟨v, htv, hv⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hc (Ioi_mem_nhds h))
  obtain ⟨r, _, hr, hr'⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).mp htv
  have H := hv (show (r : ℝ).toNNReal ∈ Ioo t v from ⟨hr, hr'⟩)
  rw [generationDominator, ite_eq_left hu] at H
  exact (not_lt_of_ge (le_iSup (fun r : ℚ => f (r : ℝ).toNNReal) r)) H

/-- Under the upper tilt, a finite generation restriction still has
summable coordinate suprema over its whole lifetime. -/
theorem ae_upperTilted_generationDominator {Ω : Type} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {α p : ℝ} (ha : c.IsAdmissible p) (hξ : IsCellDriving c ξ ζ μ)
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsTiltedLaw α 1 ξ ζ μ p P) :
    ∀ᵐ w ∂P, ∀ n, (∑' u, generationDominator α p (ξ w.1) (ζ w.1) n u) < ⊤ := by
  rw [ae_all_iff]
  intro n
  let D (w : Ω) (u : Ulam) := generationDominator α p (ξ w) (ζ w) n u
  let A := {w | (∑' u, D w u) = ⊤}
  have hm (u : Ulam) : Measurable[genFiltration α 1 ξ ζ n] (fun w => D w u) := by
    by_cases hu : u.length ≤ n
    · simp only [D, generationDominator, ite_eq_left hu]
      have hcoord (r : ℚ) : Measurable[genFiltration α 1 ξ ζ n] (fun w =>
          ENNReal.ofReal (cellAt α 1 (ξ w) (ζ w) u ((r : ℝ).toNNReal) ^ p)) :=
        ((@N20.measurable_cellAt_generation Ω mΩ μ c ξ ζ α 1 hξ _ u hu
          (Real.toNNReal r)).pow_const _).ennreal_ofReal
      let : MeasurableSpace Ω := genFiltration α 1 ξ ζ n
      exact Measurable.iSup hcoord
    · simp only [D, generationDominator, ite_eq_right hu]
      exact measurable_const
  have hA : MeasurableSet[genFiltration α 1 ξ ζ n] A := by
    let : MeasurableSpace Ω := genFiltration α 1 ξ ζ n
    exact measurableSet_eq_fun (Measurable.tsum hm) measurable_const
  have hnull : μ A = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ae_summable_cellAt_power_dominator hξ (α := α) ha zero_le_one]
      with w ⟨d, hsum, hdom⟩
    have H (u : Ulam) : D w u ≤ d u := by
      unfold D generationDominator
      split
      · exact iSup_le fun r => hdom u (Real.toNNReal r)
      · exact bot_le
    exact ((ENNReal.tsum_le_tsum H).trans_lt hsum).ne
  filter_upwards [N28.ae_tilted_of_ae_generation hξ hP hA hnull] with w hw
  exact lt_top_iff_ne_top.mpr hw


private theorem dist_rankFamily_generation_lt {α p : ℝ} (hp : 1 ≤ p)
    (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (n : ℕ) (t : ℝ≥0)
    (hs : popSum α 1 y ζ p t < ⊤) {ε : ℝ} (hε : 0 < ε)
    (ht : generationPowerTail α p y ζ n t < ENNReal.ofReal (ε ^ p)) :
    dist (rankFamily p (fun u : Ulam => if u.length ≤ n then cellAt α 1 y ζ u t else 0))
      (rankFamily p (fun u : Ulam => cellAt α 1 y ζ u t)) < ε := by
  classical
  let x (u : Ulam) := cellAt α 1 y ζ u t
  let z (u : Ulam) := if u.length ≤ n then x u else 0
  have hx (u : Ulam) : 0 ≤ x u := N26.cellAt_nonneg zero_le_one _ _ _ _
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  let a (u : Ulam) : NNReal := ⟨x u ^ p, Real.rpow_nonneg (hx u) _⟩
  have ha (u : Ulam) : (a u : ℝ≥0∞) = ENNReal.ofReal (x u ^ p) := ENNReal.coe_nnreal_eq _
  have hsum : Summable (fun u => x u ^ p) := by
    apply (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := a)).mp
    have H : (∑' u, (a u : ℝ≥0∞)) = popSum α 1 y ζ p t := by
      unfold popSum
      apply tsum_congr
      intro u
      rw [ha]
      change _ = if 0 < x u then _ else 0
      by_cases h : 0 < x u
      · rw [ite_eq_left h]
      · rw [ite_eq_right h, le_antisymm (le_of_not_gt h) (hx u), Real.zero_rpow hp0,
          ENNReal.ofReal_zero]
    exact H ▸ hs.ne
  have hz (u : Ulam) : 0 ≤ z u := by unfold z; split <;> simp [hx]
  have hzx (u : Ulam) : z u ≤ x u := by unfold z; split <;> simp [hx]
  have hzs : Summable (fun u => z u ^ p) :=
    hsum.of_nonneg_of_le (fun u => Real.rpow_nonneg (hz u) _) fun u =>
      Real.rpow_le_rpow (hz u) (hzx u) (zero_le_one.trans hp)
  have he : (∑' u, x u ^ p) - ∑' u, z u ^ p =
      ∑' u : {u : Ulam // n < u.length}, x u.val ^ p := by
    let S : Set Ulam := {u | n < u.length}
    have H : (∑' u : S, x u.val ^ p) = ∑' u, S.indicator (fun u => x u ^ p) u :=
      tsum_subtype S (fun u => x u ^ p)
    change _ = ∑' u : S, x u.val ^ p
    rw [← hsum.tsum_sub hzs, H]
    apply tsum_congr
    intro u
    by_cases h : u.length ≤ n
    · simp [z, h, S, not_lt_of_ge h]
    · simp [z, h, S, lt_of_not_ge h, Real.zero_rpow hp0]
  have H := T68.dist_rankFamily_rpow_le_of_le hp x z hz hzx hsum
  rw [dist_comm, he] at H
  have hsub : Summable (fun u : {u : Ulam // n < u.length} => x u.val ^ p) :=
    hsum.subtype {u | n < u.length}
  have htail : ENNReal.ofReal (∑' u : {u : Ulam // n < u.length}, x u.val ^ p) =
      generationPowerTail α p y ζ n t :=
    ENNReal.ofReal_tsum_of_nonneg (fun u => Real.rpow_nonneg (hx u.val) _) hsub
  apply (Real.rpow_lt_rpow_iff dist_nonneg hε.le (zero_lt_one.trans_le hp)).mp
  refine H.trans_lt ?_
  have HH := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top (htail.symm ▸ ht)
  simpa only [ENNReal.toReal_ofReal (tsum_nonneg (fun u : {u : Ulam // n < u.length} => Real.rpow_nonneg (hx u.val) p)),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hε.le p)] using HH

/-- The upper-tilted ranked path is càdlàg on the whole time axis.
Generation restriction gives the local uniform path approximation. -/
theorem ae_upperTilted_isCadlag_rankedCell {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {α p : ℝ} (ha : c.IsAdmissible p) (hp : 1 ≤ p) (hα : α ≤ 0)
    (hξ : IsCellDriving c ξ ζ μ) {P : Measure (Ω × (ℕ → ℕ))}
    (hP : IsTiltedLaw α 1 ξ ζ μ p P)
    (hcoord : ∀ᵐ w ∂μ, ∀ u, IsCadlag (cellAt α 1 (ξ w) (ζ w) u))
    (hfin : ∀ᵐ w ∂P, ∀ t, popSum α 1 (ξ w.1) (ζ w.1) p t < ⊤) :
    ∀ᵐ w ∂P, IsCadlag (fun t => rankFamily p fun u : Ulam => cellAt α 1 (ξ w.1) (ζ w.1) u t) := by
  filter_upwards [ae_upperTilted_cellAt_isCadlag hξ hP hcoord,
    ae_upperTilted_generationDominator ha hξ hP,
    ae_upperTilted_generationPowerTail_small ha hα hξ hP, hfin]
    with w hw hd ht hsum
  apply isCadlag_of_compact_approx
  intro T ε hε
  let e := ENNReal.ofReal ((ε / 2) ^ p)
  have he : 0 < e := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (half_pos hε) _)
  have he' : e < ENNReal.ofReal (ε ^ p) :=
    (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hε _)).mpr
      (Real.rpow_lt_rpow (half_pos hε).le (half_lt_self hε) (zero_lt_one.trans_le hp))
  obtain ⟨n, hn⟩ := ht T e he
  let x (u : Ulam) (t : ℝ≥0) := if u.length ≤ n then cellAt α 1 (ξ w.1) (ζ w.1) u t else 0
  have hx (u : Ulam) (t : ℝ≥0) : 0 ≤ x u t := by
    unfold x
    split
    · exact N26.cellAt_nonneg zero_le_one _ _ _ _
    · exact le_rfl
  have hc (u : Ulam) : IsCadlag (x u) := by
    unfold x
    split
    · exact hw u
    · exact IsCadlag.const
  let d := generationDominator α p (ξ w.1) (ζ w.1) n
  have hdom (u : Ulam) (t : ℝ≥0) : ENNReal.ofReal (x u t ^ p) ≤ d u := by
    unfold x
    split
    · exact generationDominator_ge ha.2.1 (fun j => (hξ.isDriver j).cadlag w.1) ‹_› t
    · rw [Real.zero_rpow ha.2.1.ne', ENNReal.ofReal_zero]
      exact bot_le
  refine ⟨fun t => rankFamily p fun u => x u t,
    isCadlag_rankFamily_of_dominator hp x hx hc d (hd n) hdom, fun t hT => ?_⟩
  rw [dist_comm]
  exact dist_rankFamily_generation_lt hp _ _ n t (hsum t) hε ((hn t hT).trans_lt he')


/-- The upper-root tilt in Theorem 6.8 has the ranked path property. -/
theorem aePath_upperTilted_rankedCell_of_proposition6_6
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving cL ξ ζ μ) {P : Measure (Ω × (ℕ → ℕ))}
    (hP : IsTiltedLaw (1 - θ) 1 ξ ζ μ (θ + 3 / 2) P) :
    AEPath P (fun w => rankedCellPath q c γ θ ξ ζ w.1) := by
  have hθ' := hq.2.2.2.2.1
  have hhalf : 1 / 2 < θ := by linarith
  obtain ⟨c', hc', had, _⟩ := P52.exists_admissible_kappaTheta_cell ⟨hhalf, hθ'.le⟩
  have ha : cL.IsAdmissible (θ + 3 / 2) := (P66.kappaThetaCell_unique hhalf hL hc').symm ▸ had
  have hp : 1 ≤ θ + 3 / 2 := by linarith
  have hfin := T68.ae_upperTilted_kappaTheta_popSum_finite hθ hθ' hL hξ hP
  refine ⟨fun t => aemeasurable_rankedCellPath hξ measurable_fst q c γ θ hp hfin t, ?_⟩
  have hcoord : ∀ᵐ w ∂μ, ∀ u, IsCadlag (cellAt (1 - θ) 1 (ξ w) (ζ w) u) :=
    (ae_unit_cellProcess_isCadlag_of_proposition6_6 h66 hq hθ hL hξ).mono fun w hw =>
      isCadlag_cellAt_of_unit zero_le_one (fun u => (hξ.isDriver u).cadlag w) hw
  filter_upwards [ae_upperTilted_isCadlag_rankedCell ha hp (by linarith) hξ hP hcoord hfin] with w hw
  have he : rankedCellPath q c γ θ ξ ζ w.1 =
      (fun t => rankFamily (θ + 3 / 2) fun u : Ulam => cellAt (1 - θ) 1 (ξ w.1) (ζ w.1) u
        ((2 * cq c θ / aq q γ).toNNReal * t)) := by
    funext t
    unfold rankedCellPath
    rw [Real.toNNReal_mul (population_speed_pos hq).le, Real.toNNReal_coe]
  rw [he]
  exact isCadlag_mul_time hw _

end GrowthFragmentationMartingales.T68R
