/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import Mathlib.MeasureTheory.Integral.Gamma

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GrowthFragmentationMartingales.C67

/-- The area candidate of Corollary 6.7 (`cor:area`), as a measure on the space of
the genealogical limit. -/
noncomputable def stableAreaLaw (ρ : Measure ℝ) : Measure ℝ≥0∞ :=
  (ρ.withDensity fun x => ENNReal.ofReal (1 / x)).map ENNReal.ofReal

theorem lintegral_stableAreaLaw (ρ : Measure ℝ) {g : ℝ≥0∞ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂stableAreaLaw ρ = ∫⁻ x, g (ENNReal.ofReal x) * ENNReal.ofReal (1 / x) ∂ρ := by
  have hm : Measurable (fun x : ℝ => g (ENNReal.ofReal x)) :=
    hg.comp ENNReal.measurable_ofReal
  rw [stableAreaLaw, lintegral_map hg ENNReal.measurable_ofReal,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm]
  simp only [Pi.mul_apply, mul_comm]

private theorem ae_pos_of_isPositiveStable {β : ℝ} {ρ : Measure ℝ}
    (hρ : IsPositiveStable β ρ) : ∀ᵐ x ∂ρ, 0 < x := by
  rw [ae_iff]
  simpa only [not_lt, Iic] using hρ.2.1

theorem lintegral_stableAreaLaw_id {β : ℝ} {ρ : Measure ℝ}
    (hρ : IsPositiveStable β ρ) : ∫⁻ y, y ∂stableAreaLaw ρ = 1 := by
  let := hρ.1
  change (∫⁻ y, id y ∂stableAreaLaw ρ) = 1
  rw [lintegral_stableAreaLaw ρ measurable_id]
  calc
    _ = ∫⁻ _ : ℝ, 1 ∂ρ := by
      apply lintegral_congr_ae
      filter_upwards [ae_pos_of_isPositiveStable hρ] with x hx
      rw [id_eq, ← ENNReal.ofReal_mul hx.le, mul_one_div_cancel hx.ne', ENNReal.ofReal_one]
    _ = 1 := by simp

private theorem lintegral_exp_neg_mul (x : ℝ) (hx : 0 < x) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s * x))) =
      ENNReal.ofReal (1 / x) := by
  have he : (∫ s in Ioi (0 : ℝ), Real.exp (-(s * x))) = 1 / x := by
    simpa [neg_mul, mul_comm] using integral_exp_mul_Ioi (a := -x) (by linarith) 0
  have hi : IntegrableOn (fun s : ℝ => Real.exp (-(s * x))) (Ioi 0) := by
    by_contra hn
    rw [integral_undef hn] at he
    exact (one_div_ne_zero hx.ne') he.symm
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le), he]

private theorem integral_stable_laplace {β : ℝ} (hβ : 0 < β) :
    (∫ s in Ioi (0 : ℝ), Real.exp (-((Real.Gamma (1 + 1 / β) * s) ^ β))) = 1 := by
  have hG : 0 < Real.Gamma (1 + 1 / β) := Real.Gamma_pos_of_pos (by positivity)
  rw [integral_comp_mul_left_Ioi (fun s : ℝ => Real.exp (-(s ^ β))) 0 hG,
    mul_zero, smul_eq_mul, integral_exp_neg_rpow hβ, add_comm (1 / β) 1,
    inv_mul_cancel₀ hG.ne']

theorem lintegral_stable_reciprocal {β : ℝ} {ρ : Measure ℝ} (hβ : 0 < β)
    (hρ : IsPositiveStable β ρ) : ∫⁻ x, ENNReal.ofReal (1 / x) ∂ρ = 1 := by
  let := hρ.1
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  calc
    _ = ∫⁻ x, ∫⁻ s, ENNReal.ofReal (Real.exp (-(s * x))) ∂ν ∂ρ := by
      apply lintegral_congr_ae
      filter_upwards [ae_pos_of_isPositiveStable hρ] with x hx
      exact (lintegral_exp_neg_mul x hx).symm
    _ = ∫⁻ s, ∫⁻ x, ENNReal.ofReal (Real.exp (-(s * x))) ∂ρ ∂ν :=
      lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ s, ENNReal.ofReal (Real.exp (-((Real.Gamma (1 + 1 / β) * s) ^ β))) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
      have he := hρ.2.2 s hs.le
      have hi : Integrable (fun x : ℝ => Real.exp (-(s * x))) ρ := by
        by_contra hn
        rw [integral_undef hn] at he
        exact (Real.exp_ne_zero _) he.symm
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le), he]
    _ = 1 := by
      have he := integral_stable_laplace hβ
      have hi : Integrable (fun s : ℝ => Real.exp
          (-((Real.Gamma (1 + 1 / β) * s) ^ β))) ν := by
        by_contra hn
        change (∫ s, Real.exp (-((Real.Gamma (1 + 1 / β) * s) ^ β)) ∂ν) = 1 at he
        rw [integral_undef hn] at he
        exact zero_ne_one he
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le), he, ENNReal.ofReal_one]

theorem stableAreaLaw_univ {β : ℝ} {ρ : Measure ℝ} (hβ : 0 < β)
    (hρ : IsPositiveStable β ρ) : stableAreaLaw ρ univ = 1 := by
  rw [← lintegral_one, lintegral_stableAreaLaw ρ measurable_const]
  simpa only [one_mul] using lintegral_stable_reciprocal hβ hρ

end GrowthFragmentationMartingales.C67
