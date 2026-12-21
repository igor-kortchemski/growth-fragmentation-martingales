/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.ConvolutionIndex
public import GrowthFragmentationMartingales.Proofs.P63.SizeAsymptotic

@[expose] public section

open Asymptotics Filter Set
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.P63

/-- The power governing the fixed-perimeter coefficients in Proposition 6.1. -/
noncomputable def sizeExponent (θ : ℝ) : ℝ := 4 * (θ + 1) / (2 * θ + 1)

theorem sizeExponent_pos {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) :
    0 < sizeExponent θ := by
  have hθ : 0 < θ := by have := hq.2.2.2.1; linarith
  unfold sizeExponent
  positivity

theorem hUp_pos {ℓ : ℕ} (hℓ : 0 < ℓ) : 0 < hUp ℓ := by
  rw [P61.hUp_eq_two_mul_hDown, hDown]
  have hc : 0 < Nat.choose (2 * ℓ) ℓ := Nat.choose_pos (by omega)
  have hℓ' : 0 < (ℓ : ℝ) := by exact_mod_cast hℓ
  positivity

theorem partW_rescaled_tendsto {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => (partW q k n).toReal / ((n : ℝ) + 1) ^ (-sizeExponent θ)) atTop
      (𝓝 (c0Const c γ θ * (hUp k * γ ^ (-(k : ℤ))))) := by
  let C := c0Const c γ θ * (hUp k * γ ^ (-(k : ℤ)))
  have hp := proposition6_1_proof q c γ θ hq k hk
  have hshift : (fun n : ℕ => (n : ℝ) + 1) ~[atTop] fun n => (n : ℝ) := by
    exact (IsEquivalent.refl (u := fun n : ℕ => (n : ℝ))).add_const_of_norm_tendsto_atTop
      (c := 1) (by simpa only [Function.comp_def, Real.norm_natCast] using
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
  have hs := hshift.rpow (r := -sizeExponent θ) (fun n => Nat.cast_nonneg n)
  have hp' : (fun n : ℕ => (partW q k n).toReal) ~[atTop]
      fun n => C * (n : ℝ) ^ (-sizeExponent θ) := by
    apply hp.congr_right (Eventually.of_forall ?_)
    intro n
    dsimp [C, sizeExponent]
    ring
  have hd := hp'.div hs
  have he : (fun n : ℕ => (partW q k n).toReal / ((n : ℝ) + 1) ^ (-sizeExponent θ)) ~[atTop]
      fun _ => C := by
    apply hd.congr_right
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change C * (n : ℝ) ^ (-sizeExponent θ) / (n : ℝ) ^ (-sizeExponent θ) = C
    rw [mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (by exact_mod_cast hn) _).ne']
  exact he.tendsto_const

private theorem inv_power_ratio_le {t N : ℕ} {D p : ℝ} (hD : 0 ≤ D) (hp : 0 ≤ p)
    (h : (N : ℝ) + 1 ≤ D * ((t : ℝ) + 1)) :
    ((t : ℝ) + 1) ^ (-p) ≤ D ^ p * (((N : ℝ) + 1) ^ (-p)) := by
  have ht : 0 < (t : ℝ) + 1 := by positivity
  have hN : 0 < (N : ℝ) + 1 := by positivity
  have hs := Real.rpow_le_rpow hN.le h hp
  rw [Real.mul_rpow hD ht.le] at hs
  rw [Real.rpow_neg ht.le, Real.rpow_neg hN.le, ← div_eq_mul_inv, ← one_div]
  exact (div_le_div_iff₀ (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos hN _)).mpr
    (by simpa only [one_mul] using hs)

/-- Uniform coefficient-ratio bound when the remaining size is at least a
fixed fraction of the full size. -/
theorem partW_ratio_le_of_linear_size {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) {D : ℝ} (hD : 0 < D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ t : ℕ,
      (N : ℝ) + 1 ≤ D * ((t : ℝ) + 1) →
      (partW q k t).toReal / (partW q ℓ N).toReal ≤ C := by
  let p := sizeExponent θ
  let U (n : ℕ) := ((n : ℝ) + 1) ^ (-p)
  let cℓ := c0Const c γ θ * (hUp ℓ * γ ^ (-(ℓ : ℤ)))
  have hγ := hq.2.2.1
  have hc := c0Const_pos hq
  have hcℓ : 0 < cℓ := by dsimp [cℓ]; exact mul_pos hc (mul_pos (hUp_pos hℓ) (by positivity))
  obtain ⟨B, hB⟩ := (partW_rescaled_tendsto hq hk).bddAbove_range
  let B' := max B 0
  have hb : ∀ t, (partW q k t).toReal ≤ B' * U t := fun t =>
    (div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).mp
      ((hB (Set.mem_range_self t)).trans (le_max_left _ _))
  have hlow : ∀ᶠ N in atTop, cℓ / 2 < (partW q ℓ N).toReal / U N :=
    (partW_rescaled_tendsto hq hℓ).eventually_const_lt (by linarith)
  refine ⟨B' * D ^ p / (cℓ / 2), by dsimp [B']; positivity, ?_⟩
  filter_upwards [hlow] with N hN t ht
  have hu : 0 < U N := Real.rpow_pos_of_pos (by positivity) _
  have hl := (lt_div_iff₀ hu).mp hN
  have hv : 0 < (partW q ℓ N).toReal := (mul_pos (by positivity) hu).trans hl
  have hpow : U t ≤ D ^ p * U N := inv_power_ratio_le hD.le (sizeExponent_pos hq).le ht
  apply (div_le_iff₀ hv).mpr
  calc
    _ ≤ B' * U t := hb t
    _ ≤ B' * (D ^ p * U N) := mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
    _ = (B' * D ^ p / (cℓ / 2)) * ((cℓ / 2) * U N) := by
      field_simp [hcℓ.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hl.le (by dsimp [B']; positivity)

/-- The ratio bound applies uniformly to every tuple after removing its
first largest coordinate. -/
theorem partW_ratio_le_restored {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {k ℓ K : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (b : ℕ) (j : Fin K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ x : OtherSizes j,
      FitsTotal b N j x →
      (partW q k (N - (b + ∑ i, x.val i))).toReal / (partW q ℓ N).toReal ≤ C := by
  obtain ⟨C, hC, h⟩ := partW_ratio_le_of_linear_size hq hk hℓ
    (D := (2 * K + 1 : ℝ)) (by positivity)
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, eventually_ge_atTop (2 * b)] with N hN hb x hx
  let t := N - (b + ∑ i, x.val i)
  have ht : N ≤ b + K * t := total_le_mul_largest b N j x hx
  have h₂ : N ≤ 2 * (K * t) := by omega
  have hh : (N : ℝ) ≤ 2 * ((K : ℝ) * (t : ℝ)) := by exact_mod_cast h₂
  apply hN t
  have hK : 0 ≤ (K : ℝ) := Nat.cast_nonneg _
  have ht' : 0 ≤ (t : ℝ) := Nat.cast_nonneg _
  nlinarith

end GrowthFragmentationMartingales.P63
