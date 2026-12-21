/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.KappaTheta.Beta

@[expose] public section

namespace GrowthFragmentationMartingales.KappaTheta

private theorem inv_gamma_reflect {z : ℝ} (hz : Real.Gamma (1 - z) ≠ 0) :
    (Real.Gamma z)⁻¹ = Real.sin (Real.pi * z) * Real.Gamma (1 - z) / Real.pi := by
  have he := (eq_div_iff hz).mpr (Real.Gamma_mul_Gamma_one_sub z)
  rw [he, inv_div, div_div_eq_mul_div, mul_comm (Real.Gamma (1 - z))]

theorem positiveMultiplier_eq_neg_cos (θ : ℝ) :
    positiveMultiplier θ = -Real.cos (Real.pi * θ) := by
  rw [positiveMultiplier, mul_sub, mul_one_div, Real.sin_sub_pi_div_two]

private theorem sin_pi_mul_ne_zero {θ : ℝ} (hθ₀ : 0 < θ) (hθ₂ : θ < 2) (hθ₁ : θ ≠ 1) :
    Real.sin (Real.pi * θ) ≠ 0 := by
  rcases hθ₁.lt_or_gt with h | h
  · exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hθ₀)
      (by simpa only [mul_one] using mul_lt_mul_of_pos_left h Real.pi_pos)).ne'
  · have hh := Real.sin_pos_of_pos_of_lt_pi (x := Real.pi * (θ - 1))
      (mul_pos Real.pi_pos (sub_pos.mpr h))
      (by simpa only [mul_one] using
        mul_lt_mul_of_pos_left (show θ - 1 < 1 by linarith) Real.pi_pos)
    rw [mul_sub, mul_one, Real.sin_sub_pi, neg_pos] at hh
    exact hh.ne

private theorem densityConstant_mul_gamma_neg {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₂ : θ < 2) (hθ₁ : θ ≠ 1) :
    densityConstant θ * Real.Gamma (-θ) = -(Real.sin (Real.pi * θ))⁻¹ := by
  have h := Real.Gamma_mul_Gamma_one_sub (-θ)
  rw [sub_neg_eq_add, add_comm 1 θ, mul_neg, Real.sin_neg] at h
  rw [densityConstant, div_mul_eq_mul_div, mul_comm (Real.Gamma (θ + 1)), h]
  field_simp [Real.pi_ne_zero, sin_pi_mul_ne_zero hθ₀ hθ₂ hθ₁]

/-- Reflection combines the two Gamma terms depending on `q` into `eq:kappatheta`. -/
theorem densityConstant_mul_gamma_branches {θ q : ℝ}
    (hθ₀ : 0 < θ) (hθ₂ : θ < 2) (hθ₁ : θ ≠ 1) (hq : θ < q) (hq₂ : q < 2 * θ + 1) :
    densityConstant θ * Real.Gamma (-θ) *
        (Real.Gamma (q - θ) / Real.Gamma (q - 2 * θ) +
          positiveMultiplier θ * Real.Gamma (2 * θ + 1 - q) / Real.Gamma (θ + 1 - q)) =
      kappaTheta θ q := by
  have hΓ₁ : Real.Gamma (1 - (q - 2 * θ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓ₂ : Real.Gamma (1 - (θ + 1 - q)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [densityConstant_mul_gamma_neg hθ₀ hθ₂ hθ₁, positiveMultiplier_eq_neg_cos,
    div_eq_mul_inv, div_eq_mul_inv, inv_gamma_reflect hΓ₁, inv_gamma_reflect hΓ₂, kappaTheta,
    show 1 - (q - 2 * θ) = 2 * θ + 1 - q by ring,
    show 1 - (θ + 1 - q) = q - θ by ring,
    show Real.pi * (q - 2 * θ) = Real.pi * (q - θ) - Real.pi * θ by ring,
    show Real.pi * (θ + 1 - q) = Real.pi - Real.pi * (q - θ) by ring,
    Real.sin_sub, Real.sin_pi_sub,
    show 1 + 2 * θ - q = 2 * θ + 1 - q by ring]
  field_simp [Real.pi_ne_zero, sin_pi_mul_ne_zero hθ₀ hθ₂ hθ₁]
  ring

/-- The constant terms in the two continued Beta expressions cancel. -/
theorem gamma_constant_branches_cancel {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₂ : θ < 2) (hθ₁ : θ ≠ 1) :
    Real.Gamma (-θ) * Real.Gamma (-θ) / Real.Gamma (-2 * θ) / 2 +
      positiveMultiplier θ * (Real.Gamma (2 * θ + 1) * Real.Gamma (-θ) /
        Real.Gamma (θ + 1)) = 0 := by
  have hg : Real.Gamma (-θ) ≠ 0 := by
    intro he
    have hr := Real.Gamma_mul_Gamma_one_sub (-θ)
    rw [he, zero_mul, mul_neg, Real.sin_neg] at hr
    exact (div_ne_zero Real.pi_ne_zero (neg_ne_zero.mpr
      (sin_pi_mul_ne_zero hθ₀ hθ₂ hθ₁))) hr.symm
  have hr₁ : Real.Gamma (1 - (-2 * θ)) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hr₂ : Real.Gamma (1 - (θ + 1)) ≠ 0 := by
    simpa only [show 1 - (θ + 1) = -θ by ring] using hg
  rw [div_eq_mul_inv (Real.Gamma (-θ) * Real.Gamma (-θ)), inv_gamma_reflect hr₁,
    div_eq_mul_inv (Real.Gamma (2 * θ + 1) * Real.Gamma (-θ)), inv_gamma_reflect hr₂,
    positiveMultiplier_eq_neg_cos,
    show 1 - (-2 * θ) = 2 * θ + 1 by ring, show 1 - (θ + 1) = -θ by ring,
    show Real.pi * (-2 * θ) = -(2 * (Real.pi * θ)) by ring,
    show Real.pi * (θ + 1) = Real.pi * θ + Real.pi by ring,
    Real.sin_neg, Real.sin_two_mul, Real.sin_add_pi]
  ring

end GrowthFragmentationMartingales.KappaTheta
