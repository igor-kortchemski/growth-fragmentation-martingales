/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.PartitionSeries

@[expose] public section

open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P66

/-- The exponentially tilted disk partition function. -/
noncomputable def tiltedPartition (q : ℕ → ℝ≥0) (γ : ℝ) (m : ℕ) : ℝ :=
  (partWfull q m).toReal * γ ^ m

private theorem hDown_comparison {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    (m : ℝ) / n * hDown m ≤ hDown n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast hm.trans_le hmn
  have hup : hUp m ≤ hUp n := by
    unfold hUp
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hmn)
      (fun i _ _ => by unfold hDown; positivity)
  rw [P61.hUp_eq_two_mul_hDown, P61.hUp_eq_two_mul_hDown] at hup
  apply (mul_le_mul_iff_right₀ (mul_pos zero_lt_two hn)).mp
  calc
    _ = 2 * (m : ℝ) * hDown m := by field_simp
    _ ≤ _ := hup

/-- The disk partition weights at two positive perimeters obey a uniform
lower ratio bound. -/
theorem tiltedPartition_comparison {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    ((m : ℝ) / n) ^ (3 : ℕ) * tiltedPartition q γ m ≤ tiltedPartition q γ n := by
  let μ := P61.mobileOffspring q γ hq
  let a (k : ℕ) := ((k : ℝ) + 1) * (μ (k + 1)).toReal
  let t (j k : ℕ) := a k * (k : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + k + 1))
  let R : ℝ := (m : ℝ) / n
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hn : 0 < n := hm.trans_le hmn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hnz : (μ 0).toReal ≠ 0 :=
    (ENNReal.toReal_pos (P61.mobileOffspring_zero_pos hq).ne' (μ.apply_ne_top 0)).ne'
  have ha := offspring_first_moment (P61.mobileOffspring_critical hq)
  change HasSum a 1 at ha
  have ha0 (k : ℕ) : 0 ≤ a k := by unfold a; positivity
  have ht0 (j k : ℕ) : 0 ≤ t j k := by dsimp [t, a]; positivity
  have hsum (j : ℕ) : Summable (t j) := by
    refine Summable.of_nonneg_of_le (ht0 j) (fun k => ?_) ha.summable
    have hh : (0 : ℝ) < ((j : ℝ) + 1) * ((j : ℝ) + k + 1) := by positivity
    have hk : (k : ℝ) ≤ ((j : ℝ) + 1) * ((j : ℝ) + k + 1) := by
      calc
        _ ≤ (j : ℝ) + k + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j])
    exact (div_le_iff₀ hh).mpr (mul_le_mul_of_nonneg_left hk (by dsimp [a]; positivity))
  have hterm (k : ℕ) : R ^ 2 * t m k ≤ t n k := by
    have hmden : (0 : ℝ) < ((m : ℝ) + 1) * ((m : ℝ) + k + 1) := by positivity
    have hnden : (0 : ℝ) < ((n : ℝ) + 1) * ((n : ℝ) + k + 1) := by positivity
    have hleft : R * ((n : ℝ) + 1) ≤ (m : ℝ) + 1 := by
      dsimp [R]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hn').mpr
      nlinarith
    have hright : R * ((n : ℝ) + k + 1) ≤ (m : ℝ) + k + 1 := by
      dsimp [R]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hn').mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hmn') (Nat.cast_nonneg (α := ℝ) k)]
    have hden := mul_le_mul hleft hright (by positivity) (by positivity)
    have hden' : R ^ 2 * (((n : ℝ) + 1) * ((n : ℝ) + k + 1)) ≤
        ((m : ℝ) + 1) * ((m : ℝ) + k + 1) := by
      convert hden using 1
      ring
    unfold t
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hmden hnden).mpr
    calc
      _ = (R ^ 2 * (((n : ℝ) + 1) * ((n : ℝ) + k + 1))) * (a k * k) := by ring
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_right hden' (mul_nonneg (ha0 k) (Nat.cast_nonneg (α := ℝ) k)) using 1
        ring
  have hsumcomp : R ^ 2 * (∑' k, t m k) ≤ ∑' k, t n k := by
    rw [← tsum_mul_left]
    exact ((hsum m).mul_left _).tsum_le_tsum hterm (hsum n)
  have hw (j : ℕ) (hj : 0 < j) : tiltedPartition q γ j =
      hDown j / (μ 0).toReal * ∑' k, t j k := by
    unfold tiltedPartition
    rw [partWfull_mul_pow_eq_offspring_series hq hj]
    change hDown j / (μ 0).toReal * _ = _
    congr 1
    apply tsum_congr
    intro k
    unfold t a
    ring
  rw [hw m hm, hw n hn]
  change R ^ 3 * _ ≤ _
  calc
    _ = (R * hDown m / (μ 0).toReal) * (R ^ 2 * ∑' k, t m k) := by ring
    _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right (hDown_comparison hm hmn)
      ENNReal.toReal_nonneg) hsumcomp (mul_nonneg (sq_nonneg _) (tsum_nonneg (ht0 m)))
      (by unfold hDown; positivity)

/-- The first difference between two nearby disk weights is at most linear
in their relative perimeter difference. -/
theorem tiltedPartition_sub_le {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    tiltedPartition q γ m - tiltedPartition q γ n ≤
      (3 * ((n : ℝ) - m) / n) * tiltedPartition q γ m := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hm.trans_le hmn
  have hR : 0 ≤ (m : ℝ) / n := by positivity
  have hw : 0 ≤ tiltedPartition q γ m := by unfold tiltedPartition; positivity [hq.2.2.1]
  have h := tiltedPartition_comparison hq hm hmn
  have hlin : 1 - ((m : ℝ) / n) ^ (3 : ℕ) ≤ 3 * ((n : ℝ) - m) / n := by
    rw [mul_div_assoc, sub_div, div_self hn'.ne']
    nlinarith [mul_nonneg (sq_nonneg ((m : ℝ) / n - 1)) (by linarith : 0 ≤ (m : ℝ) / n + 2)]
  calc
    _ ≤ (1 - ((m : ℝ) / n) ^ (3 : ℕ)) * tiltedPartition q γ m := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hlin hw

end GrowthFragmentationMartingales.P66
