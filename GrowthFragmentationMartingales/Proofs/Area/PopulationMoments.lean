/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Area.AreaProjection
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N26

open N6 N19 N20

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- Uniform generation moments pass to the genealogical limit by Fatou's lemma. -/
theorem lintegral_genLimit_rpow_le_of_generation_bound (h : IsCellDriving c ξ ζ μ)
    {α x m r : ℝ} (hm : c.IsRoot m) (hneg : c.levy (Iio 0) ≠ 0) (hx : 0 < x)
    {C : ℝ≥0∞} (hC : ∀ n : ℕ, (∫⁻ w, generationBirthMass α x m (drivingArray h w) n ^ r ∂μ) ≤ C) :
    (∫⁻ w, genLimit α x (ξ w) (ζ w) m ^ r ∂μ) ≤ C := by
  let f (n : ℕ) (w : Ω) := genMartingale α x (ξ w) (ζ w) m n ^ r
  have hf (n : ℕ) : Measurable (f n) := (measurable_genSum h α x m (n + 1)).pow_const _
  have he : (fun w => genLimit α x (ξ w) (ζ w) m ^ r) =ᵐ[μ]
      fun w => liminf (fun n => f n w) atTop := by
    filter_upwards [ae_genMartingale_tendsto_genLimit h (α := α) hm hneg hx] with w hw
    exact ((ENNReal.continuous_rpow_const.tendsto _).comp hw.2).liminf_eq.symm
  rw [lintegral_congr_ae he]
  have hb (n : ℕ) : (∫⁻ w, f n w ∂μ) ≤ C := by
    change (∫⁻ w, genSum α x (ξ w) (ζ w) m (n + 1) ^ r ∂μ) ≤ C
    rw [lintegral_congr_ae ((ae_generationBirthMass_eq_genSum h α m).mono fun w hw =>
      congrArg (· ^ r) (hw x (n + 1)).symm)]
    exact hC (n + 1)
  refine (lintegral_liminf_le hf).trans (Filter.liminf_le_of_le (by isBoundedDefault) ?_)
  intro b h
  obtain ⟨n, hn⟩ := h.exists
  exact hn.trans (hb n)

/-- For nonnegative index the population moments of order at least one are bounded by those
of the terminal genealogical mass. -/
theorem lintegral_popSum_rpow_le_genLimit (h : IsCellDriving c ξ ζ μ) {α x m p r : ℝ}
    (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hx : 0 < x) (hα : 0 ≤ α) (hr : 1 ≤ r)
    {A : Ω → Measure (ℕ → ℕ)} (hA : ∀ᵐ w ∂μ, IsAreaMeasure α x (ξ w) (ζ w) m (A w)) (t : ℝ≥0) :
    (∫⁻ w, popSum α x (ξ w) (ζ w) m t ^ r ∂μ) ≤ ∫⁻ w, genLimit α x (ξ w) (ζ w) m ^ r ∂μ := by
  have := (h.isDriver []).isProbabilityMeasure
  have hroot : c.IsRoot m := ⟨hm.1.le, hm.2.2.1⟩
  let M (w : Ω) := popSum α x (ξ w) (ζ w) m t
  let Z (w : Ω) := genLimit α x (ξ w) (ζ w) m
  have hM : Measurable M := ((measurable_popSum_popFiltration α x m t).mono
    (popFiltration_le_enrichedAt le_rfl) le_rfl).mono (enrichedFiltration_le h α x t) le_rfl
  have hZ : Measurable Z := measurable_genLimit h α x m
  have hMfin : ∀ᵐ w ∂μ, M w < ⊤ := ae_lt_top hM
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_popSum_le h hroot ha.1 hx t))
  have hZfin : ∀ᵐ w ∂μ, Z w < ⊤ :=
    (ae_genMartingale_tendsto_genLimit h (α := α) hroot ha.1 hx).mono fun _ hw => hw.1.lt_top
  have hcond := condExp_genLimit_eq_area_add_popSum_of_nonneg h ha hm hx hα hA t
  have hzero := ae_bornArea_eq_zero_of_nonneg h ha hm hx hα hA t
  have harea := ae_bornArea_eq_measure h hroot ha.1 hx hA
  have he : μ[fun w => (Z w).toReal | enrichedFiltration α x ξ ζ t] =ᵐ[μ] fun w => (M w).toReal := by
    filter_upwards [hcond, hzero, harea] with w hc hz ha'
    change _ = (popSum α x (ξ w) (ζ w) m t).toReal
    rwa [← ha' t, hz, ENNReal.toReal_zero, zero_add] at hc
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  let q := ENNReal.ofReal r
  have hq : 1 ≤ q := by simpa [q] using ENNReal.ofReal_le_ofReal hr
  have hq₀ : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hqfin : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hqr : q.toReal = r := ENNReal.toReal_ofReal hr₀.le
  have hLp := eLpNorm_condExp_le_eLpNorm (μ := μ) (m := enrichedFiltration α x ξ ζ t)
    (fun w => (Z w).toReal) hq
  rw [eLpNorm_congr_ae he,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hq₀ hqfin hM.ennreal_toReal.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hq₀ hqfin hZ.ennreal_toReal.aestronglyMeasurable, hqr] at hLp
  have hpow (F : Ω → ℝ≥0∞) (hf : ∀ᵐ w ∂μ, F w < ⊤) :
      (∫⁻ w, ‖(F w).toReal‖ₑ ^ r ∂μ) = ∫⁻ w, F w ^ r ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hf] with w hw
    rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hw.ne]
  rw [hpow M hMfin, hpow Z hZfin] at hLp
  exact (ENNReal.rpow_le_rpow_iff (one_div_pos.mpr hr₀)).mp hLp

/-- The uniform population moment bound of Theorem 3.7 (`T3`) for orders above one
and strictly below the critical moment. -/
theorem popSum_moment_one_lt (h : IsCellDriving c ξ ζ μ) {α x m p r : ℝ}
    (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hx : 0 < x) (hα : 0 ≤ α)
    (hr : 1 < r) (hrp : r < p / m)
    {A : Ω → Measure (ℕ → ℕ)} (hA : ∀ᵐ w ∂μ, IsAreaMeasure α x (ξ w) (ζ w) m (A w)) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t : ℝ≥0, ∫⁻ w, popSum α x (ξ w) (ζ w) m t ^ r ∂μ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := lintegral_generationBirthMass_rpow_bdd h ha hm hr hrp α hx
  refine ⟨C, hC, fun t => (lintegral_popSum_rpow_le_genLimit h ha hm hx hα hr.le hA t).trans ?_⟩
  exact lintegral_genLimit_rpow_le_of_generation_bound h ⟨hm.1.le, hm.2.2.1⟩ ha.1 hx hbound

end GrowthFragmentationMartingales.N26
