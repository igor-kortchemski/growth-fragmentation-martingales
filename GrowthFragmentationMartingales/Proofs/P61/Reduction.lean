/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.P61.Forest
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

@[expose] public section

open Asymptotics Filter
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.P61

/-- The constant of Proposition 6.1 in the normalization of the leaf-time stable walk. -/
theorem c0Const_eq {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) :
    let a := θ + 1 / 2
    let A := c * Real.Gamma (-a) / (2 * γ * √Real.pi)
    c0Const c γ θ = 1 / (2 * |Real.Gamma (-(1 / a))|) * A ^ (-(1 / a)) := by
  intro a A
  have ha₁ : 1 < a := by have := hq.2.2.2.1; dsimp [a]; linarith
  have ha₂ : a < 2 := by have := hq.2.2.2.2.1; dsimp [a]; linarith
  have ha : 0 < a := by linarith
  have hG : 0 < Real.Gamma (-a) := by
    have hg := BGW.StableTrees.Attraction.negGamma_eq ha₁ ha₂
    exact pos_of_mul_pos_right (hg.1 ▸ hg.2.2) ha.le
  have hG' := Real.Gamma_pos_of_pos (show 0 < 1 + a by positivity)
  have hc := hq.2.1
  have hγ := hq.2.2.1
  have hA : 0 < A := by dsimp [A]; positivity
  have hcos : Real.cos (Real.pi * (θ + 1)) = Real.sin (Real.pi * -a) := by
    rw [show Real.pi * (θ + 1) = Real.pi * a + Real.pi / 2 by dsimp [a]; ring,
      Real.cos_add_pi_div_two, mul_neg, Real.sin_neg]
  have hreflection := Real.Gamma_mul_Gamma_one_sub (-a)
  rw [sub_neg_eq_add, ← hcos] at hreflection
  have hcosne : Real.cos (Real.pi * (θ + 1)) ≠ 0 := by
    intro hz
    rw [hz, div_zero] at hreflection
    exact (mul_pos hG hG').ne' hreflection
  have hreflection' := (eq_div_iff hcosne).mp hreflection
  have hscale : 2 * γ * Real.cos (Real.pi * (θ + 1)) * Real.Gamma (θ + 3 / 2) /
      (c * √Real.pi) = A⁻¹ := by
    have hπ := Real.pi_pos
    rw [show θ + 3 / 2 = 1 + a by dsimp [a]; ring]
    dsimp [A]
    rw [← one_div]
    apply (eq_div_iff (by positivity)).mpr
    calc
      _ = (Real.Gamma (-a) * Real.Gamma (1 + a) * Real.cos (Real.pi * (θ + 1))) /
          (√Real.pi * √Real.pi) := by field_simp
      _ = _ := by
        rw [hreflection', ← pow_two, Real.sq_sqrt hπ.le, div_self hπ.ne']
  change 1 / (2 * |Real.Gamma (-(1 / a))|) *
    (2 * γ * Real.cos (Real.pi * (θ + 1)) * Real.Gamma (θ + 3 / 2) /
      (c * √Real.pi)) ^ (1 / a) = _
  rw [hscale, Real.inv_rpow hA.le, Real.rpow_neg hA.le]

theorem boundary_coefficient (γ : ℝ) (ℓ : ℕ) :
    (Nat.choose (2 * ℓ) ℓ : ℝ) * (1 / (4 * γ)) ^ ℓ = hDown ℓ * γ ^ (-(ℓ : ℤ)) := by
  rw [hDown, div_pow, one_pow, mul_pow, zpow_neg, zpow_natCast]
  ring

/-- Summing the prescribed-face pointed coefficients yields `eq:egalbullet`. -/
theorem pointedTotal_of_pointedCoeff {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hℓ : 0 < ℓ)
    (pointedCoeff : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ≥0∞) * partW q ℓ (j + 1) =
      (Nat.choose (2 * ℓ) ℓ : ℝ≥0∞) * ENNReal.ofReal (1 / (4 * γ)) ^ ℓ *
        forestLeafMass (mobileOffspring q γ hq) ℓ j) :
    partWpt q ℓ = ENNReal.ofReal (hDown ℓ * γ ^ (-(ℓ : ℤ))) := by
  have hγ := hq.2.2.1
  rw [partWpt, ite_eq_right hℓ.ne', tsum_eq_zero_add' ENNReal.summable]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  simp_rw [pointedCoeff]
  rw [ENNReal.tsum_mul_left, forestLeafMass_tsum hq, mul_one, ← boundary_coefficient,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast]

/-- The fixed-size pointed enumeration identity suffices for Proposition 6.1.
The premise isolates the prescribed-face enumeration and its vertex-count shift. -/
theorem proposition6_1_of_pointedCoeff
    (pointedCoeff : ∀ (q : ℕ → ℝ≥0) (c γ θ : ℝ) (hq : IsWeightClass q c γ θ)
      (ℓ : ℕ), 0 < ℓ → ∀ j : ℕ,
        ((j + 1 : ℕ) : ℝ≥0∞) * partW q ℓ (j + 1) =
          (Nat.choose (2 * ℓ) ℓ : ℝ≥0∞) * ENNReal.ofReal (1 / (4 * γ)) ^ ℓ *
            forestLeafMass (mobileOffspring q γ hq) ℓ j) :
    Proposition6_1 := by
  intro q c γ θ hq ℓ hℓ
  let a := θ + 1 / 2
  let A := c * Real.Gamma (-a) / (2 * γ * √Real.pi)
  let D := (ℓ : ℝ) * A ^ (-(1 / a)) / |Real.Gamma (-(1 / a))|
  let B := hDown ℓ * γ ^ (-(ℓ : ℤ))
  let C := c0Const c γ θ * hUp ℓ * γ ^ (-(ℓ : ℤ))
  have hγ := hq.2.2.1
  have hℓ' : 0 < ℓ := hℓ
  have he : B * D = C := by
    dsimp [B, C, D]
    rw [hUp_eq_two_mul_hDown, c0Const_eq hq]
    ring
  have hexp : -(4 * (θ + 1) / (2 * θ + 1)) = -(2 + 1 / a) := by
    have ha : a ≠ 0 := by have := hq.2.2.2.1; dsimp [a]; linarith
    rw [show 2 * θ + 1 = 2 * a by dsimp [a]; ring]
    field_simp [ha]
    dsimp [a]
    ring
  have hshift : (fun j : ℕ => ((j + 1 : ℕ) : ℝ)) ~[atTop] fun j => (j : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one, Function.comp_def, Real.norm_natCast] using
      (IsEquivalent.refl (u := fun j : ℕ => (j : ℝ))).add_const_of_norm_tendsto_atTop
        (c := 1) (by simpa only [Function.comp_def, Real.norm_natCast] using
          (tendsto_natCast_atTop_atTop : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop))
  have hprob := forestLeafMass_equivalent hq hℓ'
  have hb := (IsEquivalent.refl (u := fun _ : ℕ => B)).mul hprob
  have hshifted : (fun j : ℕ => (partW q ℓ (j + 1)).toReal) ~[atTop]
      fun j => C * (((j + 1 : ℕ) : ℝ)) ^ (-(2 + 1 / a)) := by
    refine (EventuallyEq.isEquivalent ?_).trans ((hb.div hshift).trans
      ((EventuallyEq.isEquivalent (v := fun j : ℕ => C * (j : ℝ) ^ (-(2 + 1 / a))) ?_).trans ?_))
    · filter_upwards with j
      have hh := congrArg ENNReal.toReal (pointedCoeff q c γ θ hq ℓ hℓ' j)
      simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (4 * γ))] at hh
      rw [boundary_coefficient γ] at hh
      change (partW q ℓ (j + 1)).toReal =
        B * (forestLeafMass (mobileOffspring q γ hq) ℓ j).toReal / ((j + 1 : ℕ) : ℝ)
      exact (eq_div_iff (by positivity)).mpr (by simpa only [mul_comm] using hh)
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
      have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
      change (B * (D * (j : ℝ) ^ (-(1 + 1 / a)))) / (j : ℝ) =
        C * (j : ℝ) ^ (-(2 + 1 / a))
      rw [show -(2 + 1 / a) = -(1 + 1 / a) + (-1) by ring, Real.rpow_add hj',
        Real.rpow_neg_one, ← he]
      ring
    · exact (IsEquivalent.refl (u := fun _ : ℕ => C)).mul
        ((hshift.rpow (r := -(2 + 1 / a)) (fun j => Nat.cast_nonneg j)).symm)
  rw [hexp]
  refine (EventuallyEq.isEquivalent ?_).trans
    ((hshifted.comp_tendsto (tendsto_sub_atTop_nat 1)).trans (EventuallyEq.isEquivalent ?_))
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simp [Nat.sub_add_cancel hn]
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    change C * (((n - 1 + 1 : ℕ) : ℝ)) ^ (-(2 + 1 / a)) =
      C * (n : ℝ) ^ (-(2 + 1 / a))
    rw [Nat.sub_add_cancel hn]

end GrowthFragmentationMartingales.P61
