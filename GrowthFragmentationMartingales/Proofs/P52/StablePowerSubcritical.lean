/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.StablePowerIntegral

public section

open MeasureTheory Set

namespace GrowthFragmentationMartingales.P52

/-- Below index one the positive-jump stable power integral needs no linear compensation. -/
theorem integral_stable_power_positive_subcritical {θ u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hu : u < θ) :
    ∫ x in Ioi (1 : ℝ), (x ^ u - 1) * (x - 1) ^ (-θ - 1) = KappaTheta.gammaBeta (θ - u) (-θ) := by
  rw [KappaTheta.integral_Ioi_one_inv]
  calc
    _ = ∫ t in Ioo (0 : ℝ) 1, (1 - t) ^ (-θ - 1) * (t ^ (θ - u - 1) - t ^ (θ - 1)) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      dsimp only
      rw [show t⁻¹ - 1 = (1 - t) / t by field_simp [ht.1.ne'],
        Real.div_rpow (sub_nonneg.mpr ht.2.le) ht.1.le, Real.inv_rpow ht.1.le,
        ← Real.rpow_two (t⁻¹), Real.inv_rpow ht.1.le,
        ← Real.rpow_neg ht.1.le, ← Real.rpow_neg ht.1.le]
      have h₁ : t ^ (θ - u - 1) = t ^ (-2 : ℝ) * t ^ (-u) / t ^ (-θ - 1) := by
        rw [← Real.rpow_add ht.1, ← Real.rpow_sub ht.1]
        congr 1
        ring
      have h₂ : t ^ (θ - 1) = t ^ (-2 : ℝ) / t ^ (-θ - 1) := by
        rw [← Real.rpow_sub ht.1]
        congr 1
        ring
      rw [h₁, h₂]
      ring
    _ = ∫ t in Ioo (0 : ℝ) 1, t ^ (-θ - 1) *
        ((1 - t) ^ (θ - u - 1) - (1 - t) ^ (θ - 1)) := by
      have he := intervalIntegral.integral_comp_sub_left
        (fun t : ℝ => (1 - t) ^ (-θ - 1) * (t ^ (θ - u - 1) - t ^ (θ - 1))) (a := 0) (b := 1) 1
      simpa only [sub_self, sub_zero, sub_sub_cancel, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo] using he.symm
    _ = _ := by
      rw [integral_beta_sub (sub_pos.mpr hu) hθ₀ (by linarith) (by linarith)]
      simp [KappaTheta.gammaBeta]

/-- Below index one the negative branch uses only the power difference and the exit tail. -/
theorem integral_stable_power_negative_subcritical {θ u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hu : -1 < u) :
    (∫ t in Ioo (0 : ℝ) 1, t ^ (-θ - 1) * ((1 - t) ^ u - 1)) - 1 / θ =
      KappaTheta.gammaBeta (1 + u) (-θ) := by
  have he := integral_beta_sub (a := 1 + u) (c := 1) (b := -θ)
    (by linarith) zero_lt_one (by linarith) (by linarith)
  simp only [show 1 + u - 1 = u by ring, sub_self, Real.rpow_zero] at he
  rw [he]
  simp only [KappaTheta.gammaBeta]
  rw [Real.Gamma_one, one_mul,
    show 1 + -θ = -θ + 1 by ring, Real.Gamma_add_one (by linarith : -θ ≠ 0)]
  have hg : Real.Gamma (-θ) ≠ 0 := by
    intro hz
    have hh := Real.Gamma_add_one (by linarith : -θ ≠ 0)
    rw [hz, mul_zero] at hh
    exact (Real.Gamma_pos_of_pos (by linarith : 0 < -θ + 1)).ne' hh
  field_simp [hg, hθ₀.ne']
  ring

/-- The subcritical stable jump power integral, including the negative exit tail. -/
noncomputable def stablePowerIntegralSubcritical (θ h u : ℝ) : ℝ :=
  KappaTheta.densityConstant θ *
    (Real.sin (Real.pi * (θ - h)) * (∫ x in Ioi (1 : ℝ), (x ^ u - 1) * (x - 1) ^ (-θ - 1)) +
      Real.sin (Real.pi * h) * ((∫ t in Ioo (0 : ℝ) 1, t ^ (-θ - 1) * ((1 - t) ^ u - 1)) - 1 / θ))

theorem stablePowerIntegralSubcritical_eq_gamma {θ h u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hu₀ : -1 < u) (huθ : u < θ) :
    stablePowerIntegralSubcritical θ h u =
      Real.sin (Real.pi * (u - h)) / Real.pi * Real.Gamma (θ - u) * Real.Gamma (1 + u) := by
  rw [stablePowerIntegralSubcritical, integral_stable_power_positive_subcritical hθ₀ hθ₁ huθ,
    integral_stable_power_negative_subcritical hθ₀ hθ₁ hu₀]
  exact stable_power_gamma hθ₀ (by linarith) hθ₁.ne hu₀ huθ

/-- The upper stable Gamma quotient for indices strictly below one. -/
theorem stablePowerIntegralSubcritical_upper {θ h q : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hh : 0 < h) (hq : q ∈ Ioo (0 : ℝ) (θ - h)) :
    stablePowerIntegralSubcritical θ h (q + h) = hyperPhi 1 (θ - h) h q := by
  rw [stablePowerIntegralSubcritical_eq_gamma hθ₀ hθ₁ (by linarith [hq.1]) (by linarith [hq.2]),
    hyperPhi_one_eq_sin, add_sub_cancel_right,
    show θ - (q + h) = θ - h - q by ring, show 1 + (q + h) = 1 + h + q by ring]

/-- The lower stable Gamma quotient for indices strictly below one. -/
theorem stablePowerIntegralSubcritical_lower {θ q : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hq : q ∈ Ioo (0 : ℝ) (θ + 1 / 2)) :
    stablePowerIntegralSubcritical θ (1 / 2) (q - 1 / 2) = lowerSpineExponent θ q := by
  rw [stablePowerIntegralSubcritical_eq_gamma hθ₀ hθ₁ (by linarith [hq.1]) (by linarith [hq.2])]
  change _ = -(Real.Gamma (θ + 1 / 2 - q) / Real.Gamma (1 - q)) *
    (Real.Gamma (1 / 2 + q) / Real.Gamma q)
  rw [← kappaTheta_lower_shift, kappaTheta,
    show Real.pi * (q - 1 / 2 - 1 / 2) = Real.pi * q - Real.pi by ring,
    Real.sin_sub_pi,
    show Real.pi * (θ + 1 / 2 + q - θ) = Real.pi * q + Real.pi / 2 by ring,
    Real.cos_add_pi_div_two,
    show θ - (q - 1 / 2) = 1 + 2 * θ - (θ + 1 / 2 + q) by ring,
    show 1 + (q - 1 / 2) = θ + 1 / 2 + q - θ by ring]
  ring

end GrowthFragmentationMartingales.P52
