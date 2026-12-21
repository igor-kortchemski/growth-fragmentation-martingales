/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L23.Accumulation
public import GrowthFragmentationMartingales.Proofs.L23.SumMomentRecurrence

public section

open scoped ENNReal

namespace GrowthFragmentationMartingales.N19

private theorem sum_eq_add_remainder {ι : Type*} [DecidableEq ι] (x : ι → ℝ≥0∞) (i : ι) :
    (∑' j, x j) = x i + ∑' j, if j = i then 0 else x j := by
  rw [ENNReal.tsum_eq_add_tsum_ite (f := x) i]
  congr 1
  apply tsum_congr
  intro j
  by_cases h : j = i <;> simp [h]

private theorem mul_rpow_pred (z : ℝ≥0∞) {r : ℝ} (hr : 1 ≤ r) :
    z * z ^ (r - 1) = z ^ r := by
  calc
    _ = z ^ (1 : ℝ) * z ^ (r - 1) := by rw [ENNReal.rpow_one]
    _ = _ := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (sub_nonneg.mpr hr)]
      congr 1
      ring

/-- At powers at least one, the power of the total dominates the sum of the powers. -/
theorem tsum_rpow_le_rpow_tsum {ι : Type*} (x : ι → ℝ≥0∞) {r : ℝ} (hr : 1 ≤ r) :
    (∑' i, x i ^ r) ≤ (∑' i, x i) ^ r := by
  rw [← mul_rpow_pred _ hr, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [← mul_rpow_pred _ hr]
  exact mul_le_mul_right (ENNReal.rpow_le_rpow (ENNReal.le_tsum (f := x) i) (sub_nonneg.mpr hr)) _

/-- The comparison is strict when two summands are positive and the sum is finite. -/
theorem tsum_rpow_lt_rpow_tsum {ι : Type*} (x : ι → ℝ≥0∞) {r : ℝ} (hr : 1 < r)
    (hx : (∑' i, x i) ≠ ⊤) {i j : ι} (hij : i ≠ j) (hi : 0 < x i) (hj : 0 < x j) :
    (∑' i, x i ^ r) < (∑' i, x i) ^ r := by
  classical
  let S := ∑' k, x k
  have hle (k : ι) : x k ≤ S := ENNReal.le_tsum k
  have hS (k : ι) : x k ≠ ⊤ := ne_top_of_le_ne_top hx (hle k)
  have hlt : x i < S := by
    have hh := ENNReal.le_tsum (f := fun k => if k = i then 0 else x k) j
    rw [ite_eq_right hij.symm] at hh
    rw [show S = _ from sum_eq_add_remainder x i]
    exact ENNReal.lt_add_right (hS i) (hj.trans_le hh).ne'
  rw [← mul_rpow_pred _ hr.le, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_lt_tsum (i := i) (ne_top_of_le_ne_top
    (ENNReal.rpow_lt_top_of_nonneg (zero_le_one.trans hr.le) hx).ne
    (tsum_rpow_le_rpow_tsum x hr.le)) ?_ ?_
  · intro k
    rw [← mul_rpow_pred _ hr.le]
    exact mul_le_mul_right (ENNReal.rpow_le_rpow (hle k) (sub_nonneg.mpr hr.le)) _
  · rw [← mul_rpow_pred _ hr.le]
    exact (ENNReal.mul_lt_mul_iff_right hi.ne' (hS i)).mpr
      (ENNReal.rpow_lt_rpow hlt (sub_pos.mpr hr))

private theorem rpow_add_le_linear {x y : ℝ≥0∞} (hx : x ≠ ⊤) (hy : y ≠ ⊤)
    {r : ℝ} (hr : 1 < r) :
    (x + y) ^ r ≤ x ^ r + ENNReal.ofReal r * y * (x + y) ^ (r - 1) := by
  have h := capped_add_rpow_le x.toNNReal y.toNNReal (x.toNNReal + y.toNNReal) hr
  simpa only [min_self, min_eq_left le_self_add, ENNReal.coe_add, ENNReal.coe_toNNReal hx,
    ENNReal.coe_toNNReal hy] using h

/-- The gap between the power of the sum and the power of the largest term is bounded
by mixed terms, with only the first power on the distinguished summand. -/
theorem rpow_tsum_sub_rpow_iSup_le {ι : Type*} [DecidableEq ι] (x : ι → ℝ≥0∞) {r : ℝ} (hr : 1 < r)
    (hx : (∑' i, x i) ≠ ⊤) :
    (∑' i, x i) ^ r - (⨆ i, x i) ^ r ≤
      ENNReal.ofReal r * 2 ^ (r - 1) * ∑' i, x i * (∑' j, if j = i then 0 else x j) ^ (r - 1) := by
  let S := ∑' i, x i
  let H (i : ι) := ∑' j, if j = i then 0 else x j
  let R (i : ι) := x i * H i ^ (r - 1)
  have ht := sub_nonneg.mpr hr.le
  have hS (i : ι) : S = x i + H i := sum_eq_add_remainder x i
  have hx' (i : ι) : x i ≠ ⊤ := ne_top_of_le_ne_top hx (ENNReal.le_tsum (f := x) i)
  have hH (i : ι) : H i ≤ S := hS i ▸ le_add_self
  have hR (i : ι) (hi : x i ≤ H i) : x i * S ^ (r - 1) ≤ 2 ^ (r - 1) * R i := by
    have hh : S ≤ 2 * H i := by rw [hS i, two_mul]; exact add_le_add_left hi _
    calc
      _ ≤ x i * (2 * H i) ^ (r - 1) :=
        mul_le_mul_right (ENNReal.rpow_le_rpow hh ht) _
      _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ ht, mul_left_comm]
  by_cases hb : ∃ i, H i < x i
  · obtain ⟨i, hi⟩ := hb
    have hcomp (j : ι) (hj : j ≠ i) : x j ≤ H j := by
      have hh := ENNReal.le_tsum (f := fun k => if k = i then 0 else x k) j
      have hh' := ENNReal.le_tsum (f := fun k => if k = j then 0 else x k) i
      rw [ite_eq_right hj] at hh
      rw [ite_eq_right hj.symm] at hh'
      exact hh.trans (hi.le.trans hh')
    have hmix : H i * S ^ (r - 1) ≤ 2 ^ (r - 1) * ∑' j, R j := by
      change (∑' j, if j = i then 0 else x j) * S ^ (r - 1) ≤ _
      rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun j => ?_
      by_cases hj : j = i
      · simp [hj]
      · simpa only [hj, ite_false] using hR j (hcomp j hj)
    have htop : H i ≠ ⊤ := ne_top_of_le_ne_top hx (hH i)
    apply tsub_le_iff_right.mpr
    calc
      S ^ r ≤ x i ^ r + ENNReal.ofReal r * H i * S ^ (r - 1) := by
        simpa only [← hS i] using rpow_add_le_linear (hx' i) htop hr
      _ ≤ (⨆ j, x j) ^ r + ENNReal.ofReal r * 2 ^ (r - 1) * ∑' i, R i := by
        rw [mul_assoc, mul_assoc]
        exact add_le_add (ENNReal.rpow_le_rpow (le_iSup x i) (zero_le_one.trans hr.le))
          (mul_le_mul_right hmix _)
      _ = _ := add_comm _ _
  · have hmix : S ^ r ≤ 2 ^ (r - 1) * ∑' j, R j := by
      rw [← mul_rpow_pred S hr.le, show S = ∑' j, x j from rfl, ← ENNReal.tsum_mul_right,
        ← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum (fun j => hR j (le_of_not_gt (fun h => hb ⟨j, h⟩)))
    exact tsub_le_self.trans (hmix.trans (by
      rw [mul_assoc]
      exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr hr.le)))

end GrowthFragmentationMartingales.N19
