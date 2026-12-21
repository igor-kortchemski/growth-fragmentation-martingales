/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.WalkMoments
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

namespace GrowthFragmentationMartingales.P66

/-- Two central-binomial sequences convolve to the constant sequence. -/
theorem hDown_convolution (n : ℕ) :
    (∑ l ∈ Finset.range (n + 1), hDown l * hDown (n - l)) = 1 := by
  let C (n : ℕ) := ∑ l ∈ Finset.range (n + 1), hDown l * hDown (n - l)
  have hrec (n : ℕ) : C (n + 1) = C n := by
    have hs :
        (∑ l ∈ Finset.range (n + 2), (l : ℝ) * (hDown l * hDown (n + 1 - l))) =
          ∑ l ∈ Finset.range (n + 2), ((n + 1 - l : ℕ) : ℝ) * (hDown l * hDown (n + 1 - l)) := by
      rw [← Finset.sum_range_reflect
        (fun l => (l : ℝ) * (hDown l * hDown (n + 1 - l))) (n + 2)]
      apply Finset.sum_congr rfl
      intro l hl
      have hl' : l ≤ n + 1 := by have := Finset.mem_range.mp hl; omega
      rw [show n + 2 - 1 - l = n + 1 - l by omega,
        show n + 1 - (n + 1 - l) = l by omega, mul_comm (hDown (n + 1 - l)) (hDown l)]
    have hw : ((n : ℝ) + 1) * C (n + 1) =
        2 * ∑ l ∈ Finset.range (n + 2),
          ((n + 1 - l : ℕ) : ℝ) * (hDown l * hDown (n + 1 - l)) := by
      unfold C
      rw [Finset.mul_sum]
      symm
      calc
        _ = (∑ l ∈ Finset.range (n + 2), (l : ℝ) * (hDown l * hDown (n + 1 - l))) +
            ∑ l ∈ Finset.range (n + 2), ((n + 1 - l : ℕ) : ℝ) * (hDown l * hDown (n + 1 - l)) := by
          rw [hs, two_mul]
        _ = _ := ?_
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l hl
      have hl' : l ≤ n + 1 := by have := Finset.mem_range.mp hl; omega
      rw [Nat.cast_sub hl', Nat.cast_succ]
      ring
    have hc : (2 * ∑ l ∈ Finset.range (n + 2),
          ((n + 1 - l : ℕ) : ℝ) * (hDown l * hDown (n + 1 - l))) = ((n : ℝ) + 1) * C n := by
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      rw [Finset.mul_sum]
      have hterm (l : ℕ) (hl : l ∈ Finset.range (n + 1)) :
          2 * ((n + 1 - l : ℕ) : ℝ) * (hDown l * hDown (n + 1 - l)) =
            ((n - l : ℕ) : ℝ) * (hDown l * hDown (n - l)) + hDown l * hDown (n - l) +
              ((n - l : ℕ) : ℝ) * (hDown l * hDown (n - l)) := by
        have hl' : l ≤ n := by have := Finset.mem_range.mp hl; omega
        rw [show n + 1 - l = n - l + 1 by omega, Nat.cast_succ]
        linear_combination hDown l * T68.hDown_succ (n - l)
      trans ∑ l ∈ Finset.range (n + 1),
          (((n - l : ℕ) : ℝ) * (hDown l * hDown (n - l)) + hDown l * hDown (n - l) +
            ((n - l : ℕ) : ℝ) * (hDown l * hDown (n - l)))
      · exact Finset.sum_congr rfl (fun l hl => by simpa only [mul_assoc] using hterm l hl)
      have hs' :
          (∑ l ∈ Finset.range (n + 1), (l : ℝ) * (hDown l * hDown (n - l))) =
            ∑ l ∈ Finset.range (n + 1), ((n - l : ℕ) : ℝ) * (hDown l * hDown (n - l)) := by
        rw [← Finset.sum_range_reflect (fun l => (l : ℝ) * (hDown l * hDown (n - l))) (n + 1)]
        apply Finset.sum_congr rfl
        intro l hl
        have hl' : l ≤ n := by have := Finset.mem_range.mp hl; omega
        rw [show n + 1 - 1 - l = n - l by omega, show n - (n - l) = l by omega,
          mul_comm (hDown (n - l)) (hDown l)]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      calc
        _ = ((∑ l ∈ Finset.range (n + 1), (l : ℝ) * (hDown l * hDown (n - l))) +
              ∑ l ∈ Finset.range (n + 1), hDown l * hDown (n - l)) +
            ∑ l ∈ Finset.range (n + 1), ((n - l : ℕ) : ℝ) * (hDown l * hDown (n - l)) := by rw [hs']
        _ = _ := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          unfold C
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l hl
          have hl' : l ≤ n := by have := Finset.mem_range.mp hl; omega
          rw [Nat.cast_sub hl']
          ring
    exact (mul_left_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0)) (hw.trans hc)
  change C n = 1
  induction n with
  | zero => norm_num [C, hDown]
  | succ n ih => exact (hrec n).trans ih

/-- The finite weighted convolution of two harmonic weights. -/
theorem hDown_weighted_convolution (n j : ℕ) :
    (∑ l ∈ Finset.range (n + 1), hDown l * hDown (n - l) / ((l : ℝ) + j + 1)) =
      2 * hDown (n + j + 1) / ((2 * (j : ℝ) + 1) * hDown j) := by
  let S (n : ℕ) := ∑ l ∈ Finset.range (n + 1), hDown l * hDown (n - l) / ((l : ℝ) + j + 1)
  have hrec (n : ℕ) : ((n : ℝ) + j + 2) * S (n + 1) = ((n : ℝ) + j + 3 / 2) * S n := by
    have hsplit : ((n : ℝ) + j + 2) * S (n + 1) =
        1 + ∑ l ∈ Finset.range (n + 2),
          ((n + 1 - l : ℕ) : ℝ) * (hDown l * hDown (n + 1 - l) / ((l : ℝ) + j + 1)) := by
      calc
        _ = (∑ l ∈ Finset.range (n + 2), hDown l * hDown (n + 1 - l)) +
            ∑ l ∈ Finset.range (n + 2),
              ((n + 1 - l : ℕ) : ℝ) * (hDown l * hDown (n + 1 - l) / ((l : ℝ) + j + 1)) := by
          unfold S
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro l hl
          have hl' : l ≤ n + 1 := by have := Finset.mem_range.mp hl; omega
          rw [Nat.cast_sub hl', Nat.cast_succ]
          have hh : (l : ℝ) + j + 1 ≠ 0 := by positivity
          field_simp [hh]
          ring
        _ = _ := by rw [hDown_convolution]
    rw [hsplit, Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    have he (l : ℕ) (hl : l ∈ Finset.range (n + 1)) :
        ((n + 1 - l : ℕ) : ℝ) * (hDown l * hDown (n + 1 - l) / ((l : ℝ) + j + 1)) =
          ((n : ℝ) + j + 3 / 2) * (hDown l * hDown (n - l) / ((l : ℝ) + j + 1)) -
            hDown l * hDown (n - l) := by
      have hl' : l ≤ n := by have := Finset.mem_range.mp hl; omega
      rw [show n + 1 - l = n - l + 1 by omega, Nat.cast_succ]
      have h := T68.hDown_succ (n - l)
      rw [Nat.cast_sub hl'] at h ⊢
      have hh : (l : ℝ) + j + 1 ≠ 0 := by positivity
      field_simp [hh]
      linear_combination hDown l * h
    rw [Finset.sum_congr rfl he, Finset.sum_sub_distrib, ← Finset.mul_sum, hDown_convolution]
    unfold S
    ring
  change S n = _
  induction n with
  | zero =>
    simp only [S, Finset.sum_range_one, Nat.sub_self, zero_add, Nat.cast_zero]
    have he : hDown 0 = 1 := by norm_num [hDown]
    rw [he, one_mul, ← T68.hDown_succ]
    have hpos := N12.hDown_pos (j + 1)
    field_simp [hpos.ne']
  | succ n ih =>
    apply mul_left_cancel₀ (a := (n : ℝ) + j + 2) (by positivity)
    rw [hrec, ih, show n + 1 + j + 1 = (n + j + 1) + 1 by omega]
    have he := T68.hDown_succ (n + j + 1)
    push_cast at he
    have hpos := N12.hDown_pos j
    field_simp [hpos.ne']
    linear_combination -he

/-- Convolution with a single negative column of the step-law mixture. -/
theorem hDown_kernel_convolution (n j : ℕ) :
    (∑ l ∈ Finset.range (n + 1), T68.kernel l j * hDown (n - l)) =
      2 * hDown (n + 1) - 2 * hDown (n + j + 1) / ((2 * (j : ℝ) + 1) * hDown j) := by
  have he (l : ℕ) : T68.kernel l j * hDown (n - l) =
      hDown l * hDown (n - l) / ((l : ℝ) + 1) -
        hDown l * hDown (n - l) / ((l : ℝ) + j + 1) := by
    rw [T68.kernel_eq]
    have h1 : (l : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (l : ℝ) + j + 1 ≠ 0 := by positivity
    field_simp [h1, h2]
    ring
  simp_rw [he, Finset.sum_sub_distrib]
  rw [show (∑ l ∈ Finset.range (n + 1), hDown l * hDown (n - l) / ((l : ℝ) + 1)) =
      2 * hDown (n + 1) by simpa [hDown] using hDown_weighted_convolution n 0,
    hDown_weighted_convolution]

/-- First-moment convolution used to pass from the lower to the upper
harmonic function. -/
theorem hDown_kernel_weighted_convolution (n j : ℕ) :
    (∑ l ∈ Finset.range (n + 1), ((l : ℝ) + 1) * T68.kernel l j * hDown (n - l)) =
      (j : ℝ) * (2 * hDown (n + j + 1) / ((2 * (j : ℝ) + 1) * hDown j)) := by
  rw [← hDown_weighted_convolution, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [T68.kernel_eq]
  have h1 : (l : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (l : ℝ) + j + 1 ≠ 0 := by positivity
  field_simp [h1, h2]

end GrowthFragmentationMartingales.P66
