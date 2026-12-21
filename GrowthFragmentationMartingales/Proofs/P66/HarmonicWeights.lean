/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.RegularVariation
public import GrowthFragmentationMartingales.Proofs.P61.OffspringTail

public section

open Asymptotics Filter
open scoped Topology

namespace GrowthFragmentationMartingales.P66

private theorem hDown_pos (n : ℕ) : 0 < hDown n := by
  unfold hDown
  have h : 0 < (Nat.choose (2 * n) n : ℝ) := by
    exact_mod_cast Nat.choose_pos (show n ≤ 2 * n by omega)
  positivity

private theorem hUp_pos {n : ℕ} (hn : 0 < n) : 0 < hUp n := by
  rw [P61.hUp_eq_two_mul_hDown]
  exact mul_pos (mul_pos zero_lt_two (by exact_mod_cast hn)) (hDown_pos n)

/-- The upper harmonic function is asymptotic to a multiple of the square root. -/
theorem hUp_equivalent :
    (fun n : ℕ => hUp n) ~[atTop] fun n => (2 / √Real.pi) * (n : ℝ) ^ (1 / 2 : ℝ) := by
  have h := (IsEquivalent.refl (u := fun n : ℕ => 2 * (n : ℝ))).mul P61.hDown_equivalent
  apply (h.congr_left (Eventually.of_forall fun n => (P61.hUp_eq_two_mul_hDown n).symm)).trans
  apply EventuallyEq.isEquivalent
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  change 2 * (n : ℝ) * (1 / √Real.pi * (n : ℝ) ^ (-(1 / 2 : ℝ))) =
    2 / √Real.pi * (n : ℝ) ^ (1 / 2 : ℝ)
  rw [show (1 / 2 : ℝ) = 1 + -(1 / 2 : ℝ) by ring, Real.rpow_add hn', Real.rpow_one]
  ring_nf

/-- The pointed harmonic function decreases with the perimeter. -/
theorem hDown_antitone : Antitone hDown := by
  apply antitone_nat_of_succ_le
  intro n
  have hdiff : hUp (n + 1) = hUp n + hDown n := by
    simp only [hUp, Finset.sum_range_succ]
  rw [P61.hUp_eq_two_mul_hDown (n + 1), P61.hUp_eq_two_mul_hDown n] at hdiff
  have hpos : 0 < 2 * ((n + 1 : ℕ) : ℝ) := by positivity
  apply (mul_le_mul_iff_right₀ hpos).mp
  rw [hdiff]
  have hd := (hDown_pos n).le
  push_cast
  linarith

/-- Uniform ratio bound for the upper transform. -/
theorem hUp_ratio_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 0 < m → 0 < n →
      hUp m / hUp n ≤ C * ((m : ℝ) / n) ^ (1 / 2 : ℝ) :=
  power_ratio_bound (by positivity) (fun _ hn => hUp_pos hn) hUp_equivalent

/-- Uniform ratio bound for the pointed transform on positive states. -/
theorem hDown_ratio_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 0 < m → 0 < n →
      hDown m / hDown n ≤ C * ((m : ℝ) / n) ^ (-(1 / 2 : ℝ)) :=
  power_ratio_bound (by positivity) (fun n _ => hDown_pos n) P61.hDown_equivalent

/-- The upper transform has an exact first difference at consecutive states. -/
theorem hUp_succ_ratio {n : ℕ} (hn : 0 < n) :
    hUp (n + 1) / hUp n = 1 + 1 / (2 * (n : ℝ)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hdiff : hUp (n + 1) = hUp n + hDown n := by
    simp only [hUp, Finset.sum_range_succ]
  rw [hdiff, add_div, div_self (hUp_pos hn).ne', P61.hUp_eq_two_mul_hDown,
    one_div]
  field_simp [hn'.ne', (hDown_pos n).ne']

/-- The upper and pointed harmonic ratios differ by an exact linear factor in the jump. -/
theorem hDown_ratio_sub_hUp_ratio {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    hDown m / hDown n - hUp m / hUp n =
      (((n : ℝ) - m) / m) * (hUp m / hUp n) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [P61.hUp_eq_two_mul_hDown m, P61.hUp_eq_two_mul_hDown n]
  field_simp [(hDown_pos n).ne', hm'.ne', hn'.ne']

end GrowthFragmentationMartingales.P66
