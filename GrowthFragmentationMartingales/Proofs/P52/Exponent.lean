/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section5
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

public section

open Set

namespace GrowthFragmentationMartingales.P52

/-- Reflection in eq:phiplus when the parameter β̂ equals one. -/
theorem hyperPhi_one_eq_sin (γ γh z : ℝ) :
    hyperPhi 1 γ γh z =
      Real.sin (Real.pi * z) / Real.pi *
        Real.Gamma (γ - z) * Real.Gamma (1 + γh + z) := by
  have h := Real.Gamma_mul_Gamma_one_sub (-z)
  rw [sub_neg_eq_add, mul_neg, Real.sin_neg, div_neg] at h
  unfold hyperPhi
  calc
    _ = -(Real.Gamma (γ - z) * Real.Gamma (1 + γh + z) /
        (Real.Gamma (-z) * Real.Gamma (1 + z))) := by rw [neg_mul, div_mul_div_comm]
    _ = _ := by
      rw [h, div_neg, neg_neg, div_div_eq_mul_div]
      ring

/-- The reflected expression in the cell's moment variable at the classified shift. -/
theorem hyperPhi_one_recenter (θ h q : ℝ) :
    hyperPhi 1 (θ - h) h (q - (1 + θ + h)) =
      Real.sin (Real.pi * (θ + h - q)) / Real.pi *
        Real.Gamma (q - θ) * Real.Gamma (2 * θ + 1 - q) := by
  rw [hyperPhi_one_eq_sin,
    show Real.pi * (q - (1 + θ + h)) = -(Real.pi * (θ + h - q)) - Real.pi by ring,
    Real.sin_sub_pi, Real.sin_neg, neg_neg,
    show θ - h - (q - (1 + θ + h)) = 2 * θ + 1 - q by ring,
    show 1 + h + (q - (1 + θ + h)) = q - θ by ring]
  ring

/-- At θ = 1 the recentered exponent splits into the distinguished cumulant and
an affine term, with killing coefficient 2 cos(π γ̂). -/
theorem hyperPhi_one_recenter_at_index_one (h : ℝ) {q : ℝ} (hq : q ∈ Ioo (1 : ℝ) 3) :
    hyperPhi 1 (1 - h) h (q - (1 + 1 + h)) =
      Real.sin (Real.pi * h) * kappaTheta 1 q + Real.cos (Real.pi * h) * (q - 2) := by
  rw [hyperPhi_one_recenter, kappaTheta,
    show Real.pi * (1 + h - q) = Real.pi * h - Real.pi * (q - 1) by ring,
    Real.sin_sub, show 2 * (1 : ℝ) + 1 - q = 3 - q by ring,
    show 1 + 2 * (1 : ℝ) - q = 3 - q by ring]
  have hs : Real.sin (Real.pi * (q - 1)) * Real.Gamma (q - 1) * Real.Gamma (3 - q) /
      Real.pi = 2 - q := by
    by_cases hq₂ : q = 2
    · subst q
      norm_num [Real.sin_pi]
    have hne : Real.sin (Real.pi * (q - 1)) ≠ 0 := by
      have hangle : Real.pi * (q - 1) - Real.pi = Real.pi * (q - 2) := by ring
      have hlo : -Real.pi < Real.pi * (q - 2) := by
        nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hq.1)]
      have hhi : Real.pi * (q - 2) < Real.pi := by
        nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hq.2)]
      intro he
      have he' : Real.sin (Real.pi * (q - 2)) = 0 := by
        rw [← hangle, Real.sin_sub_pi, he, neg_zero]
      exact hq₂ (by
        have := (Real.sin_eq_zero_iff_of_lt_of_lt hlo hhi).mp he'
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left Real.pi_ne_zero))
    rw [show 3 - q = (2 - q) + 1 by ring, Real.Gamma_add_one (sub_ne_zero.mpr (Ne.symm hq₂))]
    have he := Real.Gamma_mul_Gamma_one_sub (q - 1)
    rw [show 1 - (q - 1) = 2 - q by ring] at he
    calc
      _ = Real.sin (Real.pi * (q - 1)) * (Real.Gamma (q - 1) * Real.Gamma (2 - q)) *
          (2 - q) / Real.pi := by ring
      _ = _ := by rw [he]; field_simp [Real.pi_ne_zero, hne]
  linear_combination -(Real.cos (Real.pi * h)) * hs

/-- The upper shift of eq:kappatheta is eq:phiplus, including the endpoint γ = 1. -/
theorem kappaTheta_upper_shift (θ z : ℝ) :
    kappaTheta θ (θ + 3 / 2 + z) = hyperPhi 1 (θ - 1 / 2) (1 / 2) z := by
  rw [hyperPhi_one_eq_sin, kappaTheta,
    show Real.pi * (θ + 3 / 2 + z - θ) = (Real.pi * z + Real.pi / 2) + Real.pi by ring,
    Real.cos_add_pi, Real.cos_add_pi_div_two, neg_neg,
    show θ + 3 / 2 + z - θ = 1 + 1 / 2 + z by ring,
    show 1 + 2 * θ - (θ + 3 / 2 + z) = θ - 1 / 2 - z by ring]
  ring

/-- The lower shift of eq:kappatheta in the Gamma quotient form. -/
theorem kappaTheta_lower_shift (θ z : ℝ) :
    kappaTheta θ (θ + 1 / 2 + z) =
      -(Real.Gamma (θ + 1 / 2 - z) / Real.Gamma (1 - z)) *
        (Real.Gamma (1 / 2 + z) / Real.Gamma z) := by
  have h := Real.Gamma_mul_Gamma_one_sub z
  rw [kappaTheta,
    show Real.pi * (θ + 1 / 2 + z - θ) = Real.pi * z + Real.pi / 2 by ring,
    Real.cos_add_pi_div_two,
    show θ + 1 / 2 + z - θ = 1 / 2 + z by ring,
    show 1 + 2 * θ - (θ + 1 / 2 + z) = θ + 1 / 2 - z by ring]
  calc
    _ = -(Real.Gamma (θ + 1 / 2 - z) * Real.Gamma (1 / 2 + z) /
        (Real.pi / Real.sin (Real.pi * z))) := by rw [div_div_eq_mul_div]; ring
    _ = _ := by rw [← h, mul_comm (Real.Gamma z), ← div_mul_div_comm, neg_mul]

/-- The upper shift of the explicit cell on its open interval of finite moments. -/
theorem psi_upper_shift {θ : ℝ} {cL cp : Characteristics}
    (hκ : ∀ q ∈ Ioo θ (2 * θ + 1), cL.kappa q = (kappaTheta θ q : EReal))
    (hshift : cp.IsShiftOf cL (θ + 3 / 2)) {z : ℝ} (hz : z ∈ Ioo 0 (θ - 1 / 2)) :
    cp.Psi z = (hyperPhi 1 (θ - 1 / 2) (1 / 2) z : EReal) := by
  rw [hshift z hz.1.le, add_comm z, hκ _ ⟨by linarith [hz.1], by linarith [hz.2]⟩,
    kappaTheta_upper_shift]

/-- The lower shift of the explicit cell on its open interval of finite moments. -/
theorem psi_lower_shift {θ : ℝ} {cL cm : Characteristics}
    (hκ : ∀ q ∈ Ioo θ (2 * θ + 1), cL.kappa q = (kappaTheta θ q : EReal))
    (hshift : cm.IsShiftOf cL (θ + 1 / 2)) {z : ℝ} (hz : z ∈ Ioo 0 (θ + 1 / 2)) :
    cm.Psi z = ((-(Real.Gamma (θ + 1 / 2 - z) / Real.Gamma (1 - z)) *
        (Real.Gamma (1 / 2 + z) / Real.Gamma z) : ℝ) : EReal) := by
  rw [hshift z hz.1.le, add_comm z, hκ _ ⟨by linarith [hz.1], by linarith [hz.2]⟩,
    kappaTheta_lower_shift]

end GrowthFragmentationMartingales.P52
