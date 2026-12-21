/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.DriverLLN.GridMax

/-!
# Uniform first-moment bounds on the unit time interval
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.DriverLLN

private lemma integral_norm_eq_two_pos_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : Integrable X μ) :
    (∫ ω, ‖X ω‖ ∂μ) = 2 * (∫ ω, max (X ω) 0 ∂μ) - ∫ ω, X ω ∂μ := by
  have hp := hX.pos_part
  have hn := hX.neg_part
  have hsplit : (∫ ω, X ω ∂μ) =
      (∫ ω, max (X ω) 0 ∂μ) - ∫ ω, max (-X ω) 0 ∂μ := by
    rw [← integral_sub hp hn]
    apply integral_congr_ae
    exact ae_of_all _ fun ω => by
      rcases le_total 0 (X ω) with hω | hω <;> simp [hω]
  have hnorm : (∫ ω, ‖X ω‖ ∂μ) =
      (∫ ω, max (X ω) 0 ∂μ) + ∫ ω, max (-X ω) 0 ∂μ := by
    rw [← integral_add hp hn]
    apply integral_congr_ae
    exact ae_of_all _ fun ω => by
      rcases le_total 0 (X ω) with hω | hω <;> simp [Real.norm_eq_abs, hω]
  linarith

private lemma integral_pos_part_le_exp_div {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {a : ℝ} (ha : 0 < a)
    (hX : Integrable X μ) (hExp : Integrable (fun ω => Real.exp (a * X ω)) μ) :
    (∫ ω, max (X ω) 0 ∂μ) ≤ (∫ ω, Real.exp (a * X ω) ∂μ) / a := by
  have hlin : a * (∫ ω, max (X ω) 0 ∂μ) ≤ ∫ ω, Real.exp (a * X ω) ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono (hX.pos_part.const_mul a) hExp
    intro ω
    change a * max (X ω) 0 ≤ Real.exp (a * X ω)
    rcases le_total 0 (X ω) with hω | hω
    · rw [max_eq_left hω]
      linarith [Real.add_one_le_exp (a * X ω)]
    · rw [max_eq_right hω]
      simpa using Real.exp_nonneg (a * X ω)
  have hlin' : (∫ ω, max (X ω) 0 ∂μ) * a ≤ ∫ ω, Real.exp (a * X ω) ∂μ := by
    nlinarith
  exact (le_div_iff₀ ha).mpr hlin'

/-- Markov's inequality in the real-measure form needed for grid safety. -/
theorem measureReal_abs_tail_le_integral_norm {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Measurable X) (hint : Integrable X μ)
    {R : ℝ} (hR : 0 < R) :
    μ.real {ω | R < |X ω|} ≤ R⁻¹ * ∫ ω, ‖X ω‖ ∂μ := by
  let A : Set Ω := {ω | R < |X ω|}
  have hm : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
  have hle : R * μ.real A ≤ ∫ ω, ‖X ω‖ ∂μ := by
    calc
      R * μ.real A = ∫ ω, A.indicator (fun _ => R) ω ∂μ := by
        rw [integral_indicator_const R hm]
        simp only [smul_eq_mul]
        ring
      _ ≤ ∫ ω, ‖X ω‖ ∂μ := by
        apply integral_mono ((integrable_const R).indicator hm) hint.norm
        intro ω
        by_cases hω : ω ∈ A
        · rw [Set.indicator_of_mem hω]
          exact hω.le
        · rw [Set.indicator_of_notMem hω]
          positivity
  rw [mul_comm]
  apply (le_div_iff₀ hR).mpr
  nlinarith

variable (c : Characteristics) {Ω : Type*} [MeasurableSpace Ω]
  (η : Ω → Path) {ζ : Ω → ℝ≥0∞} (μ : Measure Ω)

/-- A single first-absolute-moment bound for all marginal times in `[0,1]`. -/
theorem exists_uniform_integral_norm_bound (h : IsDriver c η ζ μ) (hkill : c.killing = 0)
    (hzero : c.Psi 0 = 0) {d a : ℝ} (ha : 0 < a) (hfin_a : c.Psi a ≠ ⊤)
    (hder : HasDerivWithinAt (fun q => (c.Psi q).toReal) d (Ici 0) 0)
    (hfin : ∀ᶠ q in 𝓝[>] 0, c.Psi q ≠ ⊤) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ≥0, t ≤ 1 → (∫ ω, ‖η ω t‖ ∂μ) ≤ B := by
  let _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  refine ⟨2 * (max 1 (Real.exp ((c.Psi a).toReal)) / a) + |d|, by positivity, ?_⟩
  intro t ht
  obtain ⟨hint, hmean⟩ := integrable_marginal_and_integral_eq c η ζ μ h hkill hzero ha hfin_a
    hder hfin t
  have hExp := integrable_exp_marginal c η ζ μ h hkill t ha.le hfin_a
  have hpos := integral_pos_part_le_exp_div ha hint hExp
  have hmgf := mgf_marginal c η ζ μ h hkill t ha.le hfin_a
  have henorm : (∫ ω, Real.exp (a * η ω t) ∂μ) = Real.exp (t * (c.Psi a).toReal) := hmgf
  rw [henorm] at hpos
  have hscale : Real.exp ((t : ℝ) * (c.Psi a).toReal) ≤ max 1 (Real.exp ((c.Psi a).toReal)) := by
    by_cases hψ : 0 ≤ (c.Psi a).toReal
    · refine le_max_of_le_right (Real.exp_le_exp.mpr ?_)
      simpa using mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ 1 by exact_mod_cast ht) hψ
    · refine le_max_of_le_left (Real.exp_le_one_iff.mpr ?_)
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hψ)
  have hnorm := integral_norm_eq_two_pos_sub hint
  rw [hmean] at hnorm
  have ht0 : (0 : ℝ) ≤ t := t.2
  have ht1 : (t : ℝ) ≤ 1 := by exact_mod_cast ht
  have hmul : (∫ ω, max (η ω t) 0 ∂μ) ≤ max 1 (Real.exp ((c.Psi a).toReal)) / a := by
    exact hpos.trans (div_le_div_of_nonneg_right hscale ha.le)
  have habs : |t * d| ≤ |d| := by
    rw [abs_mul, abs_of_nonneg ht0]
    exact mul_le_of_le_one_left (abs_nonneg d) ht1
  calc
    (∫ ω, ‖η ω t‖ ∂μ) = 2 * (∫ ω, max (η ω t) 0 ∂μ) - t * d := hnorm
    _ ≤ 2 * (max 1 (Real.exp ((c.Psi a).toReal)) / a) + |(t : ℝ) * d| := by
      linarith [neg_le_abs ((t : ℝ) * d)]
    _ ≤ 2 * (max 1 (Real.exp ((c.Psi a).toReal)) / a) + |d| :=
      by linarith

/-- Ottaviani's safety condition holds uniformly on the unit interval for every sufficiently
large threshold. -/
theorem exists_uniform_grid_safe (h : IsDriver c η ζ μ) (hkill : c.killing = 0)
    (hzero : c.Psi 0 = 0) {d a : ℝ} (ha : 0 < a) (hfin_a : c.Psi a ≠ ⊤)
    (hder : HasDerivWithinAt (fun q => (c.Psi q).toReal) d (Ici 0) 0)
    (hfin : ∀ᶠ q in 𝓝[>] 0, c.Psi q ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ R ≥ C, ∀ t : ℝ≥0, t ≤ 1 →
      (1 / 2 : ℝ) ≤ μ.real {ω | |η ω t| ≤ R} := by
  let _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  obtain ⟨B, hB, hnorm⟩ := exists_uniform_integral_norm_bound c η μ h hkill hzero ha hfin_a
    hder hfin
  refine ⟨4 * B, by positivity, ?_⟩
  intro R hR t ht
  have hR0 : 0 < R := (by positivity : 0 < 4 * B).trans_le hR
  have htail := measureReal_abs_tail_le_integral_norm (h.measurable t)
    ((integrable_marginal_and_integral_eq c η ζ μ h hkill hzero ha hfin_a hder hfin t).1) hR0
  have hb : (∫ ω, ‖η ω t‖ ∂μ) ≤ B := hnorm t ht
  have hprob : μ.real {ω | R < |η ω t|} ≤ 1 / 4 := by
    calc
      μ.real {ω | R < |η ω t|} ≤ R⁻¹ * ∫ ω, ‖η ω t‖ ∂μ := htail
      _ ≤ R⁻¹ * B := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hR0.le)
      _ ≤ 1 / 4 := by
        rw [mul_comm]
        apply (div_le_iff₀ hR0).mpr
        nlinarith
  have hset : {ω | |η ω t| ≤ R} = {ω | R < |η ω t|}ᶜ := by
    ext ω
    simp
  rw [hset]
  have hc : μ.real {ω | R < |η ω t|}ᶜ = μ.real univ - μ.real {ω | R < |η ω t|} :=
    measureReal_compl (measurableSet_lt measurable_const
      (show Measurable (fun ω => |η ω t|) by
        simpa only [Real.norm_eq_abs] using (h.measurable t).norm))
  have hu : μ.real (univ : Set Ω) = 1 := by simp
  rw [hc, hu]
  linarith

end GrowthFragmentationMartingales.DriverLLN
