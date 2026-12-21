/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.PartitionAsymptotic

public section

open scoped NNReal

namespace GrowthFragmentationMartingales.P66

/-- All nonzero walk atoms obey the same power-law upper bound, with
a constant allowed to depend on the weight sequence. -/
theorem stepLaw_abs_bound {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℤ, k ≠ 0 →
      stepLaw q γ k ≤ C * (k.natAbs : ℝ) ^ (-θ - 1) := by
  obtain ⟨A, hA, hplus⟩ := stepLaw_pos_bound hq
  obtain ⟨B, hB, hminus⟩ := power_upper_bound (stepLaw_neg_equivalent hq)
  let r := -θ - 1
  let D := B * (2 : ℝ) ^ (-r)
  let C := max A (max D (2 * γ))
  have hC : 0 < C := hA.trans_le (le_max_left _ _)
  have hD : D ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hγ : 2 * γ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hr : r ≤ 0 := by have := hq.2.2.2.1; dsimp [r]; linarith
  refine ⟨C, hC, ?_⟩
  intro k hk
  cases k with
  | ofNat m =>
    have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; exact hk (by simp [h]))
    simpa using (hplus m hm).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) r))
  | negSucc m =>
    change stepLaw q γ (Int.negSucc m) ≤ C * ((m + 1 : ℕ) : ℝ) ^ r
    rw [show Int.negSucc m = -(m : ℤ) - 1 by omega]
    by_cases hm : m = 0
    · subst m
      have hzero : stepLaw q γ (-(0 : ℤ) - 1) = 2 * γ := by
        simpa [partWfull] using stepLaw_neg_succ q γ 0
      simpa only [Int.natCast_zero, Nat.zero_add, Nat.cast_one, Real.one_rpow, mul_one]
        using hzero.le.trans hγ
    · have hp : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
      have hh : ((m + 1 : ℕ) : ℝ) / 2 ≤ m := by
        have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hm
        push_cast
        linarith
      have hhalf : 0 < ((m + 1 : ℕ) : ℝ) / 2 := by positivity
      have he := Real.rpow_le_rpow_of_nonpos hhalf hh hr
      rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 2)] at he
      calc
        _ ≤ B * (m : ℝ) ^ r := hminus m (Nat.pos_of_ne_zero hm)
        _ ≤ B * (((m + 1 : ℕ) : ℝ) ^ r / (2 : ℝ) ^ r) := mul_le_mul_of_nonneg_left he hB.le
        _ = D * ((m + 1 : ℕ) : ℝ) ^ r := by
          unfold D
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg (by positivity) r)

end GrowthFragmentationMartingales.P66
