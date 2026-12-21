/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Proposition6_1

@[expose] public section

open Asymptotics Filter
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.P63

/-- The leading constant of Proposition 6.1 is positive. -/
theorem c0Const_pos {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) :
    0 < c0Const c γ θ := by
  let a := θ + 1 / 2
  have ha₁ : 1 < a := by have := hq.2.2.2.1; dsimp [a]; linarith
  have ha₂ : a < 2 := by have := hq.2.2.2.2.1; dsimp [a]; linarith
  have ha : 0 < a := by linarith
  have hinv : 1 / a < 1 := (div_lt_iff₀ ha).mpr (by simpa using ha₁)
  have hg : Real.Gamma (-(1 / a)) ≠ 0 := by
    apply Real.Gamma_ne_zero
    intro k he
    cases k with
    | zero => simp at he; exact ha.ne' he
    | succ k =>
      have hk : 1 ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
      linarith
  have hga : 0 < Real.Gamma (-a) := by
    have hh := BGW.StableTrees.Attraction.negGamma_eq ha₁ ha₂
    exact pos_of_mul_pos_right (hh.1 ▸ hh.2.2) ha.le
  have hc := hq.2.1
  have hγ := hq.2.2.1
  rw [P61.c0Const_eq hq]
  change 0 < 1 / (2 * |Real.Gamma (-(1 / a))|) *
    (c * Real.Gamma (-a) / (2 * γ * √Real.pi)) ^ (-(1 / a))
  positivity

private theorem nat_sub_cast_equivalent (s : ℕ) :
    (fun N : ℕ => ((N - s : ℕ) : ℝ)) ~[atTop] fun N => (N : ℝ) := by
  have h := (IsEquivalent.refl (u := fun N : ℕ => (N : ℝ))).add_const_of_norm_tendsto_atTop
    (c := -(s : ℝ)) (by simpa only [Function.comp_def, Real.norm_natCast] using
      (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop))
  apply h.congr_left
  filter_upwards [eventually_ge_atTop s] with N hN
  simp only [← sub_eq_add_neg, Nat.cast_sub hN]

/-- Removing any fixed finite portion gives the partition-function ratio
used when a designated filling carries all the remaining size. -/
theorem partW_sub_ratio_tendsto {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (s : ℕ) :
    Tendsto (fun N : ℕ => (partW q k (N - s)).toReal / (partW q ℓ N).toReal) atTop
      (𝓝 ((hUp k * γ ^ (-(k : ℤ))) / (hUp ℓ * γ ^ (-(ℓ : ℤ))))) := by
  let a := -(4 * (θ + 1) / (2 * θ + 1))
  let C (j : ℕ) := hUp j * γ ^ (-(j : ℤ))
  let d := c0Const c γ θ
  have hd : 0 < d := c0Const_pos hq
  have hg : 0 < γ := hq.2.2.1
  have hC (j : ℕ) (hj : 0 < j) : 0 < C j := by
    have hd' : 0 < hDown j := by
      have hc : 0 < Nat.choose (2 * j) j := Nat.choose_pos (by omega)
      unfold hDown
      positivity
    have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
    dsimp [C]
    rw [P61.hUp_eq_two_mul_hDown]
    positivity
  have H (j : ℕ) (hj : 0 < j) :
      (fun N : ℕ => (partW q j N).toReal) ~[atTop] fun N => (d * C j) * (N : ℝ) ^ a := by
    have H := proposition6_1_proof q c γ θ hq j hj
    apply H.congr_right (Eventually.of_forall ?_)
    intro N
    dsimp [C, a, d]
    ring
  have hshift := (nat_sub_cast_equivalent s).rpow (r := a) (fun N => Nat.cast_nonneg N)
  have hk' : (fun N : ℕ => (partW q k (N - s)).toReal) ~[atTop] fun N => (d * C k) * (N : ℝ) ^ a :=
    ((H k hk).comp_tendsto (tendsto_sub_atTop_nat s)).trans
      ((IsEquivalent.refl (u := fun _ : ℕ => d * C k)).mul hshift)
  have he := hk'.div (H ℓ hℓ)
  have he' : (fun N : ℕ => (partW q k (N - s)).toReal / (partW q ℓ N).toReal) ~[atTop]
      fun _ => C k / C ℓ := by
    apply he.congr_right
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hn : 0 < (N : ℝ) := by exact_mod_cast hN
    have hp : (N : ℝ) ^ a ≠ 0 := (Real.rpow_pos_of_pos hn _).ne'
    change ((d * C k) * (N : ℝ) ^ a) / ((d * C ℓ) * (N : ℝ) ^ a) = C k / C ℓ
    field_simp [hd.ne', (hC ℓ hℓ).ne', hp]
  exact he'.tendsto_const

end GrowthFragmentationMartingales.P63
