/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P61.Offspring
public import BGW.RandomMaps.LabelledMobileAuxBase
public import BGW.Tree.Tilting

@[expose] public section

open scoped ENNReal NNReal
open BGW BGW.RandomMaps

namespace GrowthFragmentationMartingales.P61

/-- The non-normalized shape weight, after summing over the local label bridges. -/
noncomputable def shapeMass (q : ℕ → ℝ≥0) : ℕ → ℝ≥0∞
  | 0 => 1
  | k + 1 => (Nat.card (LabelBridge (k + 1)) : ℝ≥0∞) * (q (k + 1) : ℝ≥0∞)

/-- At the critical radius the offspring atoms are an exponential tilt of the BDG/JS
mobile weights. -/
theorem mobileMass_eq_tilt (q : ℕ → ℝ≥0) {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    mobileMass q γ k = ENNReal.ofReal (4 * γ) * ENNReal.ofReal (1 / (4 * γ)) ^ k *
      shapeMass q k := by
  let a := ENNReal.ofReal (4 * γ)
  let z := ENNReal.ofReal (1 / (4 * γ))
  have haz : a * z = 1 := by
    dsimp [a, z]
    rw [← ENNReal.ofReal_mul (by positivity), mul_one_div, div_self (by positivity),
      ENNReal.ofReal_one]
  cases k with
  | zero => simp [mobileMass, shapeMass]
  | succ k =>
    have hchoose : Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 1) (k + 1) := by
      convert Nat.choose_symm (show k + 1 ≤ 2 * k + 1 by omega) using 2
      omega
    change (Nat.choose (2 * k + 1) (k + 1) : ℝ≥0∞) * (q (k + 1) : ℝ≥0∞) * z ^ k =
      a * z ^ (k + 1) * shapeMass q (k + 1)
    rw [shapeMass, card_labelBridge (Nat.succ_pos k), show k.succ - 1 = k by omega,
      show 2 * k.succ - 1 = 2 * k + 1 by omega, hchoose,
      pow_succ', ← mul_assoc, ← mul_assoc, haz, one_mul]
    ac_rfl

/-- For a whole mobile shape the exponential tilt contributes a single leaf-mass factor. -/
theorem mobileOffspring_treeWeight {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (t : PlaneTree) :
    t.weight (mobileOffspring q γ hq) =
      ENNReal.ofReal (4 * γ) * t.weight (fun k => shapeMass q k) := by
  let a := ENNReal.ofReal (4 * γ)
  let z := ENNReal.ofReal (1 / (4 * γ))
  have hγ := hq.2.2.1
  have haz : a * z = 1 := by
    dsimp [a, z]
    rw [← ENNReal.ofReal_mul (by positivity), mul_one_div, div_self (by positivity),
      ENNReal.ofReal_one]
  have hfun : (fun k => mobileOffspring q γ hq k) =
      fun k => a * z ^ k * shapeMass q k :=
    funext fun k => mobileMass_eq_tilt q hγ k
  change t.weight (fun k => mobileOffspring q γ hq k) = _
  rw [hfun, PlaneTree.weight_tilt]
  have hsize : t.size = t.size - 1 + 1 := by have := t.size_pos; omega
  nth_rewrite 1 [hsize]
  rw [pow_succ']
  calc
    _ = a * (a ^ (t.size - 1) * z ^ (t.size - 1)) * t.weight (shapeMass q) := by ac_rfl
    _ = _ := by rw [← mul_pow, haz, one_pow, mul_one]

/-- Removing the weight at the root of a mobile leaves the product of its subtree weights.
The factor `4γ` occurs once for each component after the tilt. -/
theorem shapeMass_children {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (f : Fin ℓ → PlaneTree) :
    (∏ i, (f i).weight (mobileOffspring q γ hq)) =
      ENNReal.ofReal (4 * γ) ^ ℓ * ∏ i, (f i).weight (shapeMass q) := by
  simp_rw [mobileOffspring_treeWeight hq, Finset.prod_mul_distrib]
  simp

end GrowthFragmentationMartingales.P61
