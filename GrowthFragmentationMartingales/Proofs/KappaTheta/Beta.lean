/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.KappaTheta.Exponent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section

open MeasureTheory Set

namespace GrowthFragmentationMartingales.KappaTheta

/-- The real Beta integral on its domain of ordinary convergence. -/
theorem integral_beta_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ (a - 1) * (1 - x) ^ (b - 1) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  apply Complex.ofReal_injective
  push_cast
  rw [← Complex.Gamma_ofReal a, ← Complex.Gamma_ofReal b, ← Complex.Gamma_ofReal (a + b),
    Complex.ofReal_add, ← Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ) (by simpa) (by simpa),
    Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  push_cast
  rw [Complex.ofReal_cpow hx.1.le, Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
  push_cast
  rfl

private theorem image_inv_unit : (fun t : ℝ => t⁻¹) '' Ioo 0 1 = Ioi 1 := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact (one_lt_inv₀ ht.1).mpr ht.2
  · intro hx
    have hx' : 1 < x := hx
    exact ⟨x⁻¹, mem_Ioo.mpr ⟨inv_pos.mpr (zero_lt_one.trans hx'),
      (inv_lt_one₀ (zero_lt_one.trans hx')).mpr hx'⟩,
      inv_inv x⟩

/-- Inversion maps the right branch of the jump-ratio integral to `(0, 1)`. -/
theorem integral_Ioi_one_inv (f : ℝ → ℝ) :
    ∫ x in Ioi (1 : ℝ), f x = ∫ t in Ioo (0 : ℝ) 1, t⁻¹ ^ 2 * f t⁻¹ := by
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun x : ℝ => x⁻¹)
      (-(t ^ 2)⁻¹) (Ioo 0 1) t := fun _ ht => (hasDerivAt_inv ht.1.ne').hasDerivWithinAt
  have hinj : InjOn (fun x : ℝ => x⁻¹) (Ioo 0 1) := fun _ _ _ _ h => inv_injective h
  rw [← image_inv_unit, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t _
  dsimp only
  rw [smul_eq_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), inv_pow]

theorem integrableOn_Ioi_one_inv (f : ℝ → ℝ) :
    IntegrableOn f (Ioi (1 : ℝ)) ↔ IntegrableOn (fun t => t⁻¹ ^ 2 * f t⁻¹) (Ioo 0 1) := by
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun x : ℝ => x⁻¹)
      (-(t ^ 2)⁻¹) (Ioo 0 1) t := fun _ ht => (hasDerivAt_inv ht.1.ne').hasDerivWithinAt
  have hinj : InjOn (fun x : ℝ => x⁻¹) (Ioo 0 1) := fun _ _ _ _ h => inv_injective h
  rw [← image_inv_unit, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    hderiv hinj f]
  apply integrableOn_congr_fun _ measurableSet_Ioo
  intro t _
  dsimp only
  rw [smul_eq_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), inv_pow]

/-- At `q = 2` the fully compensated positive branch is an ordinary Beta integral. -/
theorem integral_positive_quadratic {θ : ℝ} (hθ₁ : 1 / 2 < θ) (hθ₂ : θ < 2) :
    ∫ x in Ioi (1 : ℝ), x ^ (-θ - 1) * (x - 1) ^ (1 - θ) =
      Real.Gamma (2 * θ - 1) * Real.Gamma (2 - θ) / Real.Gamma (θ + 1) := by
  rw [integral_Ioi_one_inv]
  calc
    _ = ∫ t in Ioo (0 : ℝ) 1, t ^ ((2 * θ - 1) - 1) * (1 - t) ^ ((2 - θ) - 1) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      dsimp only
      rw [show t⁻¹ - 1 = (1 - t) / t by field_simp [ht.1.ne'],
        Real.div_rpow (sub_nonneg.mpr ht.2.le) ht.1.le, Real.inv_rpow ht.1.le,
        ← Real.rpow_two, Real.inv_rpow ht.1.le, ← Real.rpow_neg ht.1.le,
        ← Real.rpow_neg ht.1.le]
      rw [show (2 - θ) - 1 = 1 - θ by ring]
      calc
        _ = (t ^ (-(2 : ℝ)) * t ^ (-(-θ - 1)) / t ^ (1 - θ)) *
            (1 - t) ^ (1 - θ) := by ring
        _ = _ := by
          rw [← Real.rpow_add ht.1, ← Real.rpow_sub ht.1]
          congr 2
          ring
    _ = _ := by
      rw [integral_beta_rpow (by linarith : 0 < 2 * θ - 1) (by linarith : 0 < 2 - θ),
        show 2 * θ - 1 + (2 - θ) = θ + 1 by ring]

end GrowthFragmentationMartingales.KappaTheta
