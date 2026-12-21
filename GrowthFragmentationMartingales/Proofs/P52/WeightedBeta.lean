/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.KappaTheta.BranchSum

public section

open MeasureTheory Set

namespace GrowthFragmentationMartingales.P52

open KappaTheta

theorem inv_gamma_reflect {x : ℝ} (h : Real.Gamma (1 - x) ≠ 0) :
    (Real.Gamma x)⁻¹ = Real.sin (Real.pi * x) * Real.Gamma (1 - x) / Real.pi := by
  have he := (eq_div_iff h).mpr (Real.Gamma_mul_Gamma_one_sub x)
  rw [he, inv_div, div_div_eq_mul_div, mul_comm (Real.Gamma (1 - x))]

theorem sin_pi_mul_ne_zero {θ : ℝ} (hθ₀ : 0 < θ) (hθ₂ : θ < 2) (hθ₁ : θ ≠ 1) :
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

theorem densityConstant_mul_gamma_neg {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₂ : θ < 2) (hθ₁ : θ ≠ 1) :
    densityConstant θ * Real.Gamma (-θ) = -(Real.sin (Real.pi * θ))⁻¹ := by
  have h := Real.Gamma_mul_Gamma_one_sub (-θ)
  rw [sub_neg_eq_add, add_comm 1 θ, mul_neg, Real.sin_neg] at h
  rw [densityConstant, div_mul_eq_mul_div, mul_comm (Real.Gamma (θ + 1)), h, div_neg,
    neg_div]
  field_simp [Real.pi_ne_zero, sin_pi_mul_ne_zero hθ₀ hθ₂ hθ₁]

/-- Reflection combines the weighted Beta terms that depend on the moment parameter. -/
theorem weighted_beta_branches {θ h q : ℝ}
    (hθ₀ : 0 < θ) (hθ₂ : θ < 2) (hθ₁ : θ ≠ 1)
    (hq : θ < q) (hq₂ : q < 2 * θ + 1) :
    densityConstant θ *
      (Real.sin (Real.pi * h) * gammaBeta (q - θ) (-θ) +
        Real.sin (Real.pi * (θ - h)) * gammaBeta (2 * θ + 1 - q) (-θ)) =
      Real.sin (Real.pi * (θ + h - q)) / Real.pi *
        Real.Gamma (q - θ) * Real.Gamma (2 * θ + 1 - q) := by
  have hΓ₁ : Real.Gamma (1 - (q - 2 * θ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓ₂ : Real.Gamma (1 - (θ + 1 - q)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  simp only [gammaBeta, show q - θ + -θ = q - 2 * θ by ring,
    show 2 * θ + 1 - q + -θ = θ + 1 - q by ring]
  rw [inv_gamma_reflect hΓ₁, inv_gamma_reflect hΓ₂,
    show 1 - (q - 2 * θ) = 2 * θ + 1 - q by ring,
    show 1 - (θ + 1 - q) = q - θ by ring]
  calc
    _ = densityConstant θ * Real.Gamma (-θ) *
        (Real.sin (Real.pi * h) * Real.sin (Real.pi * (q - 2 * θ)) +
          Real.sin (Real.pi * (θ - h)) * Real.sin (Real.pi * (θ + 1 - q))) /
        Real.pi * Real.Gamma (q - θ) * Real.Gamma (2 * θ + 1 - q) := by ring
    _ = _ := by
      have htrig (a b d : ℝ) :
          Real.sin d * Real.sin (a - b) + Real.sin (b - d) * Real.sin a =
            Real.sin b * Real.sin (a - d) := by
        simp only [Real.sin_sub]
        ring
      rw [densityConstant_mul_gamma_neg hθ₀ hθ₂ hθ₁,
        show Real.pi * (q - 2 * θ) = Real.pi * (q - θ) - Real.pi * θ by ring,
        show Real.pi * (θ + 1 - q) = Real.pi - Real.pi * (q - θ) by ring,
        show Real.pi * (θ - h) = Real.pi * θ - Real.pi * h by ring,
        Real.sin_pi_sub, htrig,
        show Real.pi * (θ + h - q) = -(Real.pi * (q - θ) - Real.pi * h) by ring,
        Real.sin_neg]
      field_simp [Real.pi_ne_zero, sin_pi_mul_ne_zero hθ₀ hθ₂ hθ₁]

/-- The constant term of the weighted compensated integrals is the killing
coefficient of Proposition 5.2 (prop:hyper), away from the pole at θ = 1. -/
theorem weighted_beta_constant {θ h : ℝ}
    (hθ₀ : 0 < θ) (hθ₂ : θ < 2) (hθ₁ : θ ≠ 1) :
    -densityConstant θ *
      (Real.sin (Real.pi * h) * gammaBeta (-θ) (-θ) / 2 +
        Real.sin (Real.pi * (θ - h)) * gammaBeta (2 * θ + 1) (-θ)) =
      2 * Real.cos (Real.pi * h) * Real.Gamma (2 * θ) / Real.Gamma θ := by
  have hΓ : Real.Gamma (1 - (-2 * θ)) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hreflect := densityConstant_mul_gamma_neg hθ₀ hθ₂ hθ₁
  have hdiag : Real.Gamma (-θ) * (Real.Gamma (-2 * θ))⁻¹ / 2 =
      Real.cos (Real.pi * θ) * (Real.Gamma (2 * θ + 1) * (Real.Gamma (θ + 1))⁻¹) := by
    have hg : Real.Gamma (θ + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [inv_gamma_reflect hΓ, show 1 - (-2 * θ) = 2 * θ + 1 by ring,
      show Real.pi * (-2 * θ) = -(2 * (Real.pi * θ)) by ring, Real.sin_neg, Real.sin_two_mul]
    have hr := Real.Gamma_mul_Gamma_one_sub (-θ)
    rw [show 1 - -θ = θ + 1 by ring, mul_neg, Real.sin_neg, div_neg] at hr
    calc
      _ = Real.cos (Real.pi * θ) * Real.Gamma (2 * θ + 1) *
          ((Real.Gamma (-θ) * Real.Gamma (θ + 1)) * (-Real.sin (Real.pi * θ)) / Real.pi) *
          (Real.Gamma (θ + 1))⁻¹ := by field_simp [hg, Real.pi_ne_zero]
      _ = _ := by
        rw [hr]
        field_simp [hg, Real.pi_ne_zero, sin_pi_mul_ne_zero hθ₀ hθ₂ hθ₁]
  simp only [gammaBeta, show -θ + -θ = -2 * θ by ring,
    show 2 * θ + 1 + -θ = θ + 1 by ring]
  calc
    _ = -(densityConstant θ * Real.Gamma (-θ)) *
        (Real.sin (Real.pi * h) * (Real.Gamma (-θ) * (Real.Gamma (-2 * θ))⁻¹ / 2) +
          Real.sin (Real.pi * (θ - h)) *
            (Real.Gamma (2 * θ + 1) * (Real.Gamma (θ + 1))⁻¹)) := by ring
    _ = Real.cos (Real.pi * h) * (Real.Gamma (2 * θ + 1) / Real.Gamma (θ + 1)) := by
      rw [hreflect, hdiag, mul_sub, Real.sin_sub]
      field_simp [sin_pi_mul_ne_zero hθ₀ hθ₂ hθ₁, (Real.Gamma_pos_of_pos (show 0 < θ + 1 by linarith)).ne']
      ring
    _ = _ := by
      rw [Real.Gamma_add_one (s := 2 * θ) (by positivity), Real.Gamma_add_one hθ₀.ne']
      field_simp [hθ₀.ne', (Real.Gamma_pos_of_pos hθ₀).ne']

/-- The killing coefficient has the sign and vanishing criterion of
Proposition 5.2 (prop:hyper), including θ = 1. -/
theorem killing_sign {θ h : ℝ} (hθ : 0 < θ) (hh : h ∈ Ioo (0 : ℝ) 1) :
    (0 ≤ 2 * Real.cos (Real.pi * h) * Real.Gamma (2 * θ) / Real.Gamma θ ↔ h ≤ 1 / 2) ∧
    (2 * Real.cos (Real.pi * h) * Real.Gamma (2 * θ) / Real.Gamma θ = 0 ↔ h = 1 / 2) := by
  have ha : Real.pi * h ∈ Icc 0 Real.pi :=
    ⟨(mul_pos Real.pi_pos hh.1).le,
      by simpa only [mul_one] using mul_le_mul_of_nonneg_left hh.2.le Real.pi_pos.le⟩
  have hb : Real.pi / 2 ∈ Icc 0 Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have htwo : 0 < Real.Gamma (2 * θ) := Real.Gamma_pos_of_pos (by positivity)
  have hgamma := Real.Gamma_pos_of_pos hθ
  have hn : (0 : ℝ) < 2 * Real.Gamma (2 * θ) / Real.Gamma θ :=
    div_pos (mul_pos (by norm_num) htwo) hgamma
  rw [show 2 * Real.cos (Real.pi * h) * Real.Gamma (2 * θ) / Real.Gamma θ =
    Real.cos (Real.pi * h) * (2 * Real.Gamma (2 * θ) / Real.Gamma θ) by ring,
    mul_nonneg_iff_of_pos_right hn, mul_eq_zero, or_iff_left hn.ne',
    ← Real.cos_pi_div_two, Real.strictAntiOn_cos.le_iff_ge hb ha,
    ← mul_one_div, mul_le_mul_iff_right₀ Real.pi_pos]
  have hb' : Real.pi * (1 / 2) ∈ Icc 0 Real.pi := by rwa [mul_one_div]
  exact ⟨Iff.rfl, fun he => mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos ha hb' he),
    fun he => by rw [he]⟩

/-- The linear term left by the two compensated integrals with the hypergeometric weights. -/
noncomputable def weightedBranchSlope (θ h : ℝ) : ℝ :=
  densityConstant θ * (Real.sin (Real.pi * h) * gammaBeta (1 - θ) (1 - θ) / 2 +
    Real.sin (Real.pi * (θ - h)) *
      (gammaBeta (2 * θ + 1) (-θ) - gammaBeta (2 * θ) (-θ)))

/-- The two convergent branch integrals evaluate to the shifted hypergeometric Gamma
expression plus the killing coefficient and the term linear in the moment parameter. -/
theorem weighted_branch_integrals {θ h q : ℝ}
    (hθ₀ : 0 < θ) (hθ₂ : θ < 2) (hθ₁ : θ ≠ 1)
    (hq : θ < q) (hq₂ : q < 2 * θ + 1) :
    densityConstant θ *
      (Real.sin (Real.pi * h) * (∫ x in Ioo (1 / 2 : ℝ) 1, symmetricNegative (-θ) q x) +
        Real.sin (Real.pi * (θ - h)) * (∫ x in Ioi (1 : ℝ), positiveKernel θ q x)) =
      Real.sin (Real.pi * (θ + h - q)) / Real.pi *
          Real.Gamma (q - θ) * Real.Gamma (2 * θ + 1 - q) +
        2 * Real.cos (Real.pi * h) * Real.Gamma (2 * θ) / Real.Gamma θ +
        weightedBranchSlope θ h * q := by
  have hn := integral_symmetricNegative (b := -θ) (q := q) (by linarith) (by linarith)
    (neg_ne_zero.mpr hθ₀.ne') (fun he => hθ₁ (by linarith))
  unfold positiveKernel
  rw [hn, integral_positive_compensated hθ₀ hθ₂ hθ₁ hq₂,
    ← weighted_beta_branches (h := h) hθ₀ hθ₂ hθ₁ hq hq₂,
    ← weighted_beta_constant (h := h) hθ₀ hθ₂ hθ₁, weightedBranchSlope]
  simp only [gammaBeta, div_eq_mul_inv, show -θ + q = q - θ by ring,
    show -θ + 1 = 1 - θ by ring,
    show 2 * θ + 1 - q + -θ = θ + 1 - q by ring,
    show 2 * θ + 1 + -θ = θ + 1 by ring, show 2 * θ + -θ = θ by ring]
  ring

end GrowthFragmentationMartingales.P52
