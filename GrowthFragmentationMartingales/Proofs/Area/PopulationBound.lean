/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Area.FiniteCut
public import GrowthFragmentationMartingales.Proofs.C35.Branching
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Basic

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N26

/-- The nonnegative supermartingale maximal inequality on a finite set of ordered observation
 times, with the initial set allowed to be measurable at the starting time. -/
private theorem mul_measure_finset_crossing_le {Ω T : Type*} [mΩ : MeasurableSpace Ω]
    [LinearOrder T] {μ : Measure Ω} (F : Filtration T mΩ) (X : T → Ω → ℝ≥0∞)
    (hm : ∀ t, Measurable[F t, inferInstance] (X t))
    (hstep : ∀ {s t : T} (_hst : s ≤ t) {A : Set Ω}, MeasurableSet[F s] A →
      (∫⁻ w in A, X t w ∂μ) ≤ ∫⁻ w in A, X s w ∂μ)
    (b : ℝ≥0∞) (S : Finset T) {s : T} (hs : ∀ t ∈ S, s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[F s] A) :
    b * μ (A ∩ ⋃ t ∈ S, {w | b ≤ X t w}) ≤ ∫⁻ w in A, X s w ∂μ := by
  classical
  induction S using Finset.induction_on_min generalizing s A with
  | empty => simp
  | insert t S ht ih =>
    let B : Set Ω := {w | b ≤ X t w}
    have hB : MeasurableSet[F t] B := measurableSet_le measurable_const (hm t)
    have hst : s ≤ t := hs t (Finset.mem_insert_self _ _)
    have hAt : MeasurableSet[F t] A := F.mono hst A hA
    have hb : b * μ (A ∩ B) ≤ ∫⁻ w in A ∩ B, X t w ∂μ := by
      rw [← setLIntegral_const]
      exact setLIntegral_mono' (F.le t _ (hAt.inter hB)) fun w hw => hw.2
    have he : A ∩ (⋃ u ∈ insert t S, {w | b ≤ X u w}) =
        (A ∩ B) ∪ ((A \ B) ∩ ⋃ u ∈ S, {w | b ≤ X u w}) := by
      rw [Finset.set_biUnion_insert]
      ext w
      simp only [B, mem_inter_iff, mem_union, Set.mem_sdiff]
      tauto
    rw [he]
    calc
      _ ≤ b * (μ (A ∩ B) + μ ((A \ B) ∩ ⋃ u ∈ S, {w | b ≤ X u w})) :=
        by gcongr; exact measure_union_le _ _
      _ ≤ (∫⁻ w in A ∩ B, X t w ∂μ) + ∫⁻ w in A \ B, X t w ∂μ := by
        rw [mul_add]
        exact add_le_add hb (ih (fun u hu => (ht u hu).le) (hAt.diff hB))
      _ = ∫⁻ w in A, X t w ∂μ := lintegral_inter_add_sdiff _ _ (F.le t _ hB)
      _ ≤ _ := hstep hst hA

/-- Nonnegative supermartingale observations at any prescribed countable sequence of times
 are almost surely bounded if the integral at the initial time is finite. -/
theorem ae_bounded_observations {Ω T : Type*} [mΩ : MeasurableSpace Ω] [LinearOrder T]
    {μ : Measure Ω} (F : Filtration T mΩ) (X : T → Ω → ℝ≥0∞)
    (hm : ∀ t, Measurable[F t, inferInstance] (X t))
    (hstep : ∀ {s t : T} (_hst : s ≤ t) {A : Set Ω}, MeasurableSet[F s] A →
      (∫⁻ w in A, X t w ∂μ) ≤ ∫⁻ w in A, X s w ∂μ)
    (s : T) (r : ℕ → T) (hr : ∀ i, s ≤ r i) (hfin : (∫⁻ w, X s w ∂μ) ≠ ⊤) :
    ∀ᵐ w ∂μ, ∃ k : ℕ, ∀ i : ℕ, X (r i) w < (2 : ℝ≥0∞) ^ k := by
  classical
  let E (k : ℕ) := ⋃ i, {w | (2 : ℝ≥0∞) ^ k ≤ X (r i) w}
  let C := ∫⁻ w, X s w ∂μ
  have hbound (k : ℕ) : μ (E k) ≤ C * (2⁻¹ : ℝ≥0∞) ^ k := by
    have hb : (2 : ℝ≥0∞) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    have ht : (2 : ℝ≥0∞) ^ k ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    rw [← ENNReal.inv_pow, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl hb) (.inl ht), mul_comm]
    dsimp only [E]
    rw [measure_iUnion_eq_iSup_accumulate, ENNReal.mul_iSup]
    refine iSup_le fun n => ?_
    let S := (Finset.range (n + 1)).image r
    have hS : ∀ t ∈ S, s ≤ t := by
      intro t ht
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      exact hr i
    have he : accumulate (fun i => {w | (2 : ℝ≥0∞) ^ k ≤ X (r i) w}) n =
        ⋃ t ∈ S, {w | (2 : ℝ≥0∞) ^ k ≤ X t w} := by
      ext w
      simp only [accumulate, mem_iUnion, mem_ofPred_eq, S, Finset.mem_image, Finset.mem_range,
        Nat.lt_succ_iff]
      constructor
      · rintro ⟨i, hi, hw⟩
        exact ⟨r i, ⟨i, hi, rfl⟩, hw⟩
      · rintro ⟨_, ⟨i, hi, rfl⟩, hw⟩
        exact ⟨i, hi, hw⟩
    rw [he]
    simpa only [univ_inter, Measure.restrict_univ, C] using
      mul_measure_finset_crossing_le F X hm hstep ((2 : ℝ≥0∞) ^ k) S hS (A := univ) MeasurableSet.univ
  have hs : ∑' k, μ (E k) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hbound)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    exact ENNReal.mul_ne_top hfin (by norm_num)
  filter_upwards [ae_eventually_notMem hs] with w hw
  obtain ⟨k, hk⟩ := hw.exists
  exact ⟨k, fun i => lt_of_not_ge fun hi => hk (mem_iUnion.mpr ⟨i, hi⟩)⟩

open N6 N22

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

omit mΩ in
theorem popFiltration_le_enrichedAt {α x : ℝ} {s t : ℝ≥0} (hst : s ≤ t) :
    popFiltration α x ξ ζ s ≤ enrichedFiltration α x ξ ζ t := by
  apply iSup₂_le
  intro r hr
  exact ((Measure.measurable_map _ measurable_fst).comp
    (comap_measurable (fun v => enrichedPop α x (ξ v) (ζ v) r))).comap_le.trans
      (le_iSup₂_of_le r (hr.trans hst) le_rfl)

private theorem lintegral_pop_power (α x q : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) (t : ℝ≥0) :
    (∫⁻ z, ENNReal.ofReal (z ^ q) ∂pop α x y l t) = popSum α x y l q t := by
  have hf : Measurable (fun z : ℝ => ENNReal.ofReal (z ^ q)) := by fun_prop
  rw [pop, lintegral_map hf measurable_fst, enrichedPop, lintegral_sum_measure, popSum]
  apply tsum_congr
  intro u
  split_ifs
  · exact lintegral_dirac' _ (hf.comp measurable_fst)
  · simp

omit mΩ in
/-- The population root weight is measurable for its own natural filtration. -/
theorem measurable_popSum_popFiltration (α x q : ℝ) (t : ℝ≥0) :
    Measurable[popFiltration α x ξ ζ t, inferInstance] (fun w => popSum α x (ξ w) (ζ w) q t) := by
  simp_rw [← lintegral_pop_power]
  have hf : Measurable (fun z : ℝ => ENNReal.ofReal (z ^ q)) := by fun_prop
  exact (Measure.measurable_lintegral hf).comp ((comap_measurable (fun w => pop α x (ξ w) (ζ w) t)).mono
    (le_iSup₂_of_le t le_rfl le_rfl) le_rfl)

theorem ae_popSum_bounded_observations (h : IsCellDriving c ξ ζ μ) {α x p q : ℝ}
    (ha : c.IsAdmissible p) (hq : c.IsRoot q) (hx : 0 < x) (r : ℕ → ℝ≥0) :
    ∀ᵐ w ∂μ, ∃ k : ℕ, ∀ i, popSum α x (ξ w) (ζ w) q (r i) < (2 : ℝ≥0∞) ^ k := by
  have := (h.isDriver []).isProbabilityMeasure
  let F : Filtration ℝ≥0 mΩ :=
    { seq := popFiltration α x ξ ζ
      mono' := fun s t hst => iSup₂_le fun r hr => le_iSup₂_of_le r (hr.trans hst) le_rfl
      le' := fun t => (popFiltration_le_enrichedAt (α := α) (x := x) (ξ := ξ) (ζ := ζ) (s := t) le_rfl).trans
        (enrichedFiltration_le h α x t) }
  let X (s : ℝ≥0) (w : Ω) := popSum α x (ξ w) (ζ w) q s
  have hm (s : ℝ≥0) : Measurable (X s) := measurable_popSum h α x q s
  have hfin (t : ℝ≥0) : (∫⁻ w, X t w ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_popSum_le h hq ha.1 hx t)
  refine ae_bounded_observations F X (measurable_popSum_popFiltration α x q) ?_ 0 r
    (fun _ => zero_le) (hfin 0)
  intro s t hst A hA
  have hcond := (condExp_popSum_of_mean_bound (α := α) (w := q) ha hx h
    (fun z hz d => lintegral_popSum_le h hq ha.1 hz d) hst).2.1
  have hi : Integrable (fun w => (X t w).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top (hm t).aemeasurable (hfin t)
  have hi' : Integrable (fun w => (X s w).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top (hm s).aemeasurable (hfin s)
  have he : (∫ w in A, (X t w).toReal ∂μ) ≤ ∫ w in A, (X s w).toReal ∂μ := by
    rw [← setIntegral_condExp (F.le s) hi hA]
    exact setIntegral_mono_ae_restrict integrable_condExp.integrableOn hi'.integrableOn
      (ae_restrict_of_ae hcond)
  rw [integral_toReal (hm t).aemeasurable (ae_restrict_of_ae (ae_lt_top (hm t) (hfin t))),
    integral_toReal (hm s).aemeasurable (ae_restrict_of_ae (ae_lt_top (hm s) (hfin s)))] at he
  exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top (hfin t) (setLIntegral_le_lintegral _ _))
    (ne_top_of_le_ne_top (hfin s) (setLIntegral_le_lintegral _ _))).mp he

end GrowthFragmentationMartingales.N26
