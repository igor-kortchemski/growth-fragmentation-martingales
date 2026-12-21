/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.HarmonicRows
public import Mathlib.Algebra.BigOperators.Intervals

public section

namespace GrowthFragmentationMartingales.P66

/-- The upper harmonic function increases with perimeter. -/
theorem hUp_monotone : Monotone hUp := by
  intro m n h
  unfold hUp
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h)
    (fun i _ _ => (N12.hDown_pos i).le)

private theorem abs_hDown_sub_le {m k : ℕ} (hm : 0 < m) (hk : m ≤ 2 * k) :
    |hDown k - hDown m| ≤ 2 * |(k : ℝ) - m| / m * hDown m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have ht : (m : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hk
  rcases le_total m k with h | h
  · have hs : (m : ℝ) ≤ k := by exact_mod_cast h
    have hu := hUp_monotone h
    rw [P61.hUp_eq_two_mul_hDown, P61.hUp_eq_two_mul_hDown] at hu
    have hd := hDown_antitone h
    rw [abs_of_nonpos (sub_nonpos.mpr hd), neg_sub, abs_of_nonneg (sub_nonneg.mpr hs)]
    calc
      _ ≤ ((k : ℝ) - m) / k * hDown m := by
        apply (mul_le_mul_iff_right₀ hk').mp
        field_simp [hk'.ne']
        linarith
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (N12.hDown_pos _).le
        calc
          _ ≤ ((k : ℝ) - m) / m :=
            div_le_div_of_nonneg_left (sub_nonneg.mpr hs) hm' hs
          _ ≤ _ := by rw [mul_div_assoc]; linarith [div_nonneg (sub_nonneg.mpr hs) hm'.le]
  · have hs : (k : ℝ) ≤ m := by exact_mod_cast h
    have hu := hUp_monotone h
    rw [P61.hUp_eq_two_mul_hDown, P61.hUp_eq_two_mul_hDown] at hu
    have hd := hDown_antitone h
    rw [abs_of_nonneg (sub_nonneg.mpr hd), abs_of_nonpos (sub_nonpos.mpr hs), neg_sub]
    calc
      _ ≤ ((m : ℝ) - k) / k * hDown m := by
        apply (mul_le_mul_iff_right₀ hk').mp
        field_simp [hk'.ne']
        linarith
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (N12.hDown_pos _).le
        apply (div_le_div_iff₀ hk' hm').mpr
        nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht)]

private theorem hUp_interval_linear_error {m a b : ℕ} (hab : a ≤ b) {B : ℝ}
    (hB : ∀ i ∈ Finset.Ico a b, |hDown i - hDown m| ≤ B) :
    |hUp b - hUp a - ((b : ℝ) - a) * hDown m| ≤ ((b : ℝ) - a) * B := by
  have he : (∑ i ∈ Finset.Ico a b, (hDown i - hDown m)) =
      hUp b - hUp a - ((b : ℝ) - a) * hDown m := by
    rw [Finset.sum_sub_distrib, Finset.sum_Ico_eq_sub _ hab, Finset.sum_const,
      Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hab]
    rfl
  rw [← he]
  calc
    _ ≤ ∑ i ∈ Finset.Ico a b, |hDown i - hDown m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.Ico a b, B := Finset.sum_le_sum hB
    _ = _ := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hab]

/-- Around a positive starting perimeter the upper harmonic ratio has a
quadratic remainder and linear term one half of the relative increment. -/
theorem hUp_ratio_linear_error {m k : ℕ} (hm : 0 < m) (hk : m ≤ 2 * k) :
    |hUp k / hUp m - 1 - (((k : ℝ) - m) / m) / 2| ≤ (((k : ℝ) - m) / m) ^ 2 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hwm : 0 < hUp m := by
    rw [P61.hUp_eq_two_mul_hDown]
    exact mul_pos (mul_pos zero_lt_two hmR) (N12.hDown_pos _)
  let d : ℝ := (k : ℝ) - m
  let B : ℝ := 2 * |d| / m * hDown m
  have hterm (i : ℕ) (hi : min m k ≤ i) (hi' : i ≤ max m k) :
      |hDown i - hDown m| ≤ B := by
    have ht : m ≤ 2 * i := by omega
    refine (abs_hDown_sub_le hm ht).trans ?_
    have hdist : |(i : ℝ) - m| ≤ |d| := by
      rcases le_total m k with h | h
      · have hmI : m ≤ i := by rwa [min_eq_left h] at hi
        have hIk : i ≤ k := by rwa [max_eq_right h] at hi'
        have hmr : (m : ℝ) ≤ i := by exact_mod_cast hmI
        have hik : (i : ℝ) ≤ k := by exact_mod_cast hIk
        dsimp [d]
        rw [abs_of_nonneg (sub_nonneg.mpr hmr), abs_of_nonneg (sub_nonneg.mpr (hmr.trans hik))]
        linarith
      · have hkI : k ≤ i := by rwa [min_eq_right h] at hi
        have hIm : i ≤ m := by rwa [max_eq_left h] at hi'
        have hkr : (k : ℝ) ≤ i := by exact_mod_cast hkI
        have him : (i : ℝ) ≤ m := by exact_mod_cast hIm
        dsimp [d]
        rw [abs_of_nonpos (sub_nonpos.mpr him), abs_of_nonpos (sub_nonpos.mpr (hkr.trans him))]
        linarith
    unfold B
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdist (by norm_num)) hmR.le)
      (N12.hDown_pos _).le
  have herr : |hUp k - hUp m - d * hDown m| ≤ |d| * B := by
    rcases le_total m k with h | h
    · have hR : (m : ℝ) ≤ k := by exact_mod_cast h
      rw [abs_of_nonneg (sub_nonneg.mpr hR : 0 ≤ d)]
      exact hUp_interval_linear_error h (fun i hi =>
        hterm i (min_le_left _ _ |>.trans (Finset.mem_Ico.mp hi).1)
          ((Finset.mem_Ico.mp hi).2.le.trans (le_max_right _ _)))
    · have hR : (k : ℝ) ≤ m := by exact_mod_cast h
      have hh := hUp_interval_linear_error (m := m) (B := B) h (fun i hi =>
        hterm i (min_le_right _ _ |>.trans (Finset.mem_Ico.mp hi).1)
          ((Finset.mem_Ico.mp hi).2.le.trans (le_max_left _ _)))
      have he : hUp k - hUp m - d * hDown m = -(hUp m - hUp k - ((m : ℝ) - k) * hDown m) := by
        unfold d
        ring
      rw [he, abs_neg, abs_of_nonpos (sub_nonpos.mpr hR : d ≤ 0)]
      simpa only [d, neg_sub] using hh
  have he : hUp k / hUp m - 1 - d / m / 2 =
      (hUp k - hUp m - d * hDown m) / hUp m := by
    have hh := N12.hDown_pos m
    rw [P61.hUp_eq_two_mul_hDown m]
    field_simp [hmR.ne', hh.ne']
  change |hUp k / hUp m - 1 - d / m / 2| ≤ (d / m) ^ 2
  rw [he, abs_div, abs_of_pos hwm]
  apply (div_le_iff₀ hwm).mpr
  refine herr.trans_eq ?_
  rw [P61.hUp_eq_two_mul_hDown]
  unfold B
  calc
    _ = 2 * |d| ^ 2 / m * hDown m := by ring
    _ = _ := by
      rw [sq_abs]
      field_simp [hmR.ne']

end GrowthFragmentationMartingales.P66
