/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.PartitionSeries
public import GrowthFragmentationMartingales.Proofs.P66.StieltjesBeta

public section

open Asymptotics Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.P66

private theorem offspring_factorial_equivalent {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) :
    (fun k : ℕ => (P61.mobileOffspring q γ hq k).toReal * (k : ℝ) * ((k : ℝ) - 1)) ~[atTop]
      fun k => (2 * c / √Real.pi) * (k : ℝ) ^ (1 / 2 - θ) := by
  have hshift : (fun k : ℕ => (k : ℝ) - 1) ~[atTop] fun k => (k : ℝ) := by
    apply isEquivalent_of_tendsto_one
    have hu : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hh : Tendsto (fun k : ℕ => 1 - (k : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hu
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    change 1 - (k : ℝ)⁻¹ = ((k : ℝ) - 1) / k
    field_simp
  have h := ((P61.mobileOffspring_equivalent hq).mul
    (IsEquivalent.refl (u := fun k : ℕ => (k : ℝ)))).mul hshift
  apply h.trans (EventuallyEq.isEquivalent ?_)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  change 2 * c / √Real.pi * (k : ℝ) ^ (-(θ + 1 / 2 + 1)) * k * k =
    2 * c / √Real.pi * (k : ℝ) ^ (1 / 2 - θ)
  rw [show 1 / 2 - θ = -(θ + 1 / 2 + 1) + 2 by ring, Real.rpow_add hk',
    Real.rpow_two]
  ring

private theorem tendsto_hDown_mul_sqrt :
    Tendsto (fun n : ℕ => hDown n * (n : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 (1 / √Real.pi)) := by
  apply (P61.hDown_equivalent.mul (IsEquivalent.refl
    (u := fun n : ℕ => (n : ℝ) ^ (1 / 2 : ℝ)))).symm.tendsto_nhds
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  change 1 / √Real.pi = (1 / √Real.pi) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ)
  rw [mul_assoc, ← Real.rpow_add hn', neg_add_cancel, Real.rpow_zero, mul_one]

/-- The exponentially tilted unpointed disk partition function has the
perimeter equivalent of `eq:asymptowl`. -/
theorem unpointedPerimeterEquivalent {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) :
    (fun m : ℕ => (partWfull q m).toReal * γ ^ (m + 1)) ~[atTop]
      fun m => c / (2 * Real.cos ((1 + θ) * Real.pi)) * (m : ℝ) ^ (-θ - 1) := by
  let μ := P61.mobileOffspring q γ hq
  let u (k : ℕ) := (μ k).toReal * (k : ℝ) * ((k : ℝ) - 1)
  let r := 1 / 2 - θ
  let B := c / (2 * Real.cos ((1 + θ) * Real.pi))
  let S (m : ℕ) := ∑' k : ℕ, u (k + 1) / ((m : ℝ) + k + 1)
  have hc := hq.2.1
  have hγ := hq.2.2.1
  have hμ : (μ 0).toReal = 4 * γ := ENNReal.toReal_ofReal (by positivity)
  have hr : -1 < r := by have := hq.2.2.2.2.1; dsimp [r]; linarith
  have hr' : r < 0 := by have := hq.2.2.2.1; dsimp [r]; linarith
  have hu (k : ℕ) : 0 ≤ u k := by
    cases k with
    | zero => simp [u]
    | succ k =>
      have h : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_succ, add_sub_cancel_right]
        positivity
      exact mul_nonneg (by positivity) h
  have hcosarg : Real.sin (Real.pi * (r + 1)) = Real.cos ((1 + θ) * Real.pi) := by
    rw [← Real.sin_add_pi_div_two]
    have hangle : (1 + θ) * Real.pi + Real.pi / 2 = 3 * Real.pi - Real.pi * (r + 1) := by
      dsimp [r]
      ring
    rw [hangle, show 3 * Real.pi - Real.pi * (r + 1) =
      (Real.pi - Real.pi * (r + 1)) + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_pi_sub]
  have hS : Tendsto (fun n : ℕ => (n : ℝ) ^ (-r) * S n) atTop
      (𝓝 ((2 * c / √Real.pi) * (Real.pi / Real.cos ((1 + θ) * Real.pi)))) := by
    have ht := tendsto_stieltjes_sum hu (offspring_factorial_equivalent hq) hr hr'
    rw [integral_stieltjesKernel hr hr', hcosarg] at ht
    exact ht
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hh := hi.const_add 1
    rw [add_zero] at hh
    have h := hh.inv₀ one_ne_zero
    rw [inv_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    change (1 + (n : ℝ)⁻¹)⁻¹ = _
    field_simp
  have hB : 0 < B := by
    have h := cq_pos hq
    unfold cq at h
    have hd := (div_pos_iff_of_pos_left (mul_pos Real.pi_pos hc)).mp h
    exact div_pos hc (mul_pos zero_lt_two
      (pos_of_mul_pos_right hd (Real.Gamma_pos_of_pos (by linarith [hq.2.2.2.1])).le))
  have ht := ((tendsto_hDown_mul_sqrt.mul hS).mul hratio).const_mul (γ / (μ 0).toReal)
  rw [mul_one, hμ] at ht
  have hconst : γ / (4 * γ) *
      (1 / √Real.pi * (2 * c / √Real.pi * (Real.pi / Real.cos ((1 + θ) * Real.pi)))) = B := by
    have hden : 2 * Real.cos ((1 + θ) * Real.pi) ≠ 0 := by
      intro he
      simp [B, he] at hB
    have hcos : Real.cos ((1 + θ) * Real.pi) ≠ 0 := fun he => hden (by simp [he])
    unfold B
    rw [show 1 / √Real.pi * (2 * c / √Real.pi *
        (Real.pi / Real.cos ((1 + θ) * Real.pi))) =
        (2 * c / Real.cos ((1 + θ) * Real.pi)) * (Real.pi / (√Real.pi)^2) by ring,
      Real.sq_sqrt Real.pi_pos.le, div_self Real.pi_pos.ne', mul_one]
    field_simp [hγ.ne', hcos]
    ring
  rw [hconst] at ht
  have hw : Tendsto (fun n : ℕ => (partWfull q n).toReal * γ ^ (n + 1) *
      (n : ℝ) ^ (θ + 1)) atTop (𝓝 B) := by
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hs (k : ℕ) :
        (μ (k + 1)).toReal * ((k : ℝ) + 1) * k /
          (((n : ℝ) + 1) * ((n : ℝ) + k + 1)) =
          ((n : ℝ) + 1)⁻¹ * (u (k + 1) / ((n : ℝ) + k + 1)) := by
      unfold u
      rw [Nat.cast_succ, add_sub_cancel_right]
      rw [div_mul_eq_div_div, ← one_div, mul_comm (1 / ((n : ℝ) + 1))]
      ring
    rw [pow_succ, ← mul_assoc ((partWfull q n).toReal), partWfull_mul_pow_eq_offspring_series hq hn]
    rw [← hμ]
    change γ / (μ 0).toReal * (hDown n * (n : ℝ) ^ (1 / 2 : ℝ) *
      ((n : ℝ) ^ (-r) * S n) * ((n : ℝ) / ((n : ℝ) + 1))) =
      (hDown n / (μ 0).toReal *
        (∑' k : ℕ, (μ (k + 1)).toReal * ((k : ℝ) + 1) * k /
          (((n : ℝ) + 1) * ((n : ℝ) + k + 1)))) * γ * (n : ℝ) ^ (θ + 1)
    simp_rw [hs]
    rw [tsum_mul_left, show (θ + 1) = 1 / 2 + -r + 1 by dsimp [r]; ring,
      Real.rpow_add hn', Real.rpow_add hn', Real.rpow_one]
    change _ = (hDown n / (μ 0).toReal * (((n : ℝ) + 1)⁻¹ * S n)) * γ * _
    ring
  apply isEquivalent_of_tendsto_one
  have hlim := hw.div_const B
  rw [div_self hB.ne'] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  change (partWfull q n).toReal * γ ^ (n + 1) * (n : ℝ) ^ (θ + 1) / B =
    (partWfull q n).toReal * γ ^ (n + 1) / (B * (n : ℝ) ^ (-θ - 1))
  rw [show -θ - 1 = -(θ + 1) by ring, Real.rpow_neg hn'.le, div_mul_eq_div_div, div_inv_eq_mul]
  ring

/-- The negative walk atoms have the complementary power-law constant from
`eq:defnu` and `eq:asymptowl`. -/
theorem stepLaw_neg_equivalent {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) :
    (fun m : ℕ => stepLaw q γ (-(m : ℤ) - 1)) ~[atTop]
      fun m => c / Real.cos ((1 + θ) * Real.pi) * (m : ℝ) ^ (-θ - 1) := by
  have h := (IsEquivalent.refl (u := fun _ : ℕ => (2 : ℝ))).mul
    (unpointedPerimeterEquivalent hq)
  apply (h.congr_left (Eventually.of_forall fun m => ?_)).trans
    (EventuallyEq.isEquivalent (Eventually.of_forall fun m => ?_))
  · change 2 * ((partWfull q m).toReal * γ ^ (m + 1)) = _
    rw [stepLaw_neg_succ, pow_succ]
    ring
  · change 2 * (c / (2 * Real.cos ((1 + θ) * Real.pi)) * (m : ℝ) ^ (-θ - 1)) = _
    rw [div_mul_eq_div_div]
    ring

end GrowthFragmentationMartingales.P66
