/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.HarmonicRows
public import GrowthFragmentationMartingales.Proofs.P66.StepBounds

public section

open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P66

theorem kernel_sub (l j : ℕ) :
    T68.kernel l j = hDown l / ((l : ℝ) + 1) - hDown l / ((l : ℝ) + j + 1) := by
  rw [T68.kernel_eq]
  have h1 : (l : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (l : ℝ) + j + 1 ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

private noncomputable def partialColumn (n i j : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (n + 1),
    (hDown l / ((l : ℝ) + i + 1)) * (hDown (n - l) / (((n - l : ℕ) : ℝ) + j + 1))

private theorem partialColumn_eq (n i j : ℕ) :
    partialColumn n i j =
      (binomialFactor i * hDown (n + i + 1) + binomialFactor j * hDown (n + j + 1)) /
        ((n : ℝ) + i + j + 2) := by
  let den : ℝ := (n : ℝ) + i + j + 2
  have hd : 0 < den := by dsimp [den]; positivity
  have he (l : ℕ) (hl : l ∈ Finset.range (n + 1)) :
      hDown l / ((l : ℝ) + i + 1) * (hDown (n - l) / (((n - l : ℕ) : ℝ) + j + 1)) =
        (hDown l * hDown (n - l) / ((l : ℝ) + i + 1) +
          hDown l * hDown (n - l) / (((n - l : ℕ) : ℝ) + j + 1)) / den := by
    have hl' : l ≤ n := by have := Finset.mem_range.mp hl; omega
    have h1 : (l : ℝ) + i + 1 ≠ 0 := by positivity
    have h2 : ((n - l : ℕ) : ℝ) + j + 1 ≠ 0 := by positivity
    field_simp [h1, h2, hd.ne']
    rw [Nat.cast_sub hl']
    dsimp [den]
    ring
  have hr :
      (∑ l ∈ Finset.range (n + 1), hDown l * hDown (n - l) / (((n - l : ℕ) : ℝ) + j + 1)) =
        ∑ l ∈ Finset.range (n + 1), hDown l * hDown (n - l) / ((l : ℝ) + j + 1) := by
    rw [← Finset.sum_range_reflect
      (fun l => hDown l * hDown (n - l) / ((l : ℝ) + j + 1)) (n + 1)]
    apply Finset.sum_congr rfl
    intro l hl
    have hl' : l ≤ n := by have := Finset.mem_range.mp hl; omega
    rw [show n + 1 - 1 - l = n - l by omega, show n - (n - l) = l by omega,
      mul_comm (hDown l) (hDown (n - l))]
  unfold partialColumn
  rw [Finset.sum_congr rfl he, ← Finset.sum_div, Finset.sum_add_distrib, hr,
    hDown_weighted_convolution, hDown_weighted_convolution]
  unfold binomialFactor
  dsimp [den]
  ring

/-- Symmetric column form of the disk recurrence. -/
theorem largest_column_identity (n i j : ℕ) :
    binomialFactor i * T68.kernel (n + 1 + i) j +
      binomialFactor j * T68.kernel (n + 1 + j) i +
      (∑ l ∈ Finset.range (n + 1), T68.kernel l i * T68.kernel (n - l) j) =
        2 * (T68.kernel (n + 1) i + T68.kernel (n + 1) j) := by
  have hs : (∑ l ∈ Finset.range (n + 1), T68.kernel l i * T68.kernel (n - l) j) =
      partialColumn n 0 0 - partialColumn n 0 j - partialColumn n i 0 + partialColumn n i j := by
    have he (l : ℕ) : T68.kernel l i * T68.kernel (n - l) j =
        (hDown l / ((l : ℝ) + 0 + 1)) * (hDown (n - l) / (((n - l : ℕ) : ℝ) + 0 + 1)) -
        (hDown l / ((l : ℝ) + 0 + 1)) * (hDown (n - l) / (((n - l : ℕ) : ℝ) + j + 1)) -
        (hDown l / ((l : ℝ) + i + 1)) * (hDown (n - l) / (((n - l : ℕ) : ℝ) + 0 + 1)) +
        (hDown l / ((l : ℝ) + i + 1)) * (hDown (n - l) / (((n - l : ℕ) : ℝ) + j + 1)) := by
      rw [kernel_sub, kernel_sub]
      simp only [add_zero]
      ring
    simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [partialColumn, Nat.cast_zero]
  rw [hs]
  have hz : binomialFactor 0 = 2 := by norm_num [binomialFactor, hDown]
  simp only [partialColumn_eq, hz, kernel_sub, Nat.cast_zero, add_zero,
    Nat.cast_add, Nat.cast_one]
  rw [show n + 1 + i = n + i + 1 by omega, show n + 1 + j = n + j + 1 by omega]
  ring_nf

end GrowthFragmentationMartingales.P66
