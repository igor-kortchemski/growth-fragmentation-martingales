/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P61.OffspringTail
public import GrowthFragmentationMartingales.Proofs.Weights.Nondegenerate
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

public section

open Filter Asymptotics
open scoped Topology

namespace GrowthFragmentationMartingales.T68

theorem hDown_succ (n : ℕ) :
    (2 * ((n : ℝ) + 1)) * hDown (n + 1) = (2 * (n : ℝ) + 1) * hDown n := by
  have h : hUp (n + 1) = hUp n + hDown n := Finset.sum_range_succ _ _
  rw [P61.hUp_eq_two_mul_hDown, P61.hUp_eq_two_mul_hDown, Nat.cast_succ] at h
  linarith

theorem tendsto_hDown_zero : Tendsto hDown atTop (𝓝 0) := by
  apply P61.hDown_equivalent.tendsto_nhds_iff.mpr
  simpa only [mul_zero, Function.comp_def] using
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).const_mul (1 / √Real.pi)

private theorem hasSum_diskKernel_zero :
    HasSum (fun n : ℕ => hDown n / ((n : ℝ) + 1)) 2 := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => by unfold hDown; positivity) _).mpr
  have hterm (n : ℕ) : hDown n / ((n : ℝ) + 1) = 2 * (hDown n - hDown (n + 1)) := by
    apply (div_eq_iff (by positivity)).mpr
    linarith [hDown_succ n]
  simp only [hterm, ← Finset.mul_sum, Finset.sum_range_sub']
  have hh : hDown 0 = 1 := by norm_num [hDown]
  rw [hh]
  simpa using (tendsto_const_nhds.sub tendsto_hDown_zero :
    Tendsto (fun n : ℕ => 1 - hDown n) atTop (𝓝 (1 - 0))).const_mul 2

theorem summable_diskKernel (k : ℕ) :
    Summable (fun n : ℕ => hDown n / ((n : ℝ) + (k + 1))) := by
  exact Summable.of_nonneg_of_le (fun n => by unfold hDown; positivity)
    (fun n => div_le_div_of_nonneg_left (by unfold hDown; positivity) (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) k])) hasSum_diskKernel_zero.summable

/-- The central-binomial kernel in the negative-step partition sum.
The recurrence is obtained by telescoping the adjacent binomial coefficients. -/
theorem tsum_diskKernel (k : ℕ) :
    (∑' n : ℕ, hDown n / ((n : ℝ) + (k + 1))) =
      2 / ((2 * (k : ℝ) + 1) * hDown k) := by
  let S (j : ℕ) := ∑' n : ℕ, hDown n / ((n : ℝ) + (j + 1))
  have hs : ∀ j : ℕ, Summable (fun n : ℕ => hDown n / ((n : ℝ) + (j + 1))) := summable_diskKernel
  have hb : S 0 = 2 := by
    simpa [S] using hasSum_diskKernel_zero.tsum_eq
  have hrec (j : ℕ) : ((j : ℝ) + 3 / 2) * S (j + 1) = ((j : ℝ) + 1) * S j := by
    let a (n : ℕ) := (n : ℝ) * hDown n / ((n : ℝ) + ((j : ℝ) + 1))
    have ha : Tendsto a atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_hDown_zero
      · intro n
        dsimp [a]
        unfold hDown
        positivity
      · intro n
        apply (div_le_iff₀ (by positivity)).mpr
        have hn : 0 ≤ hDown n := by unfold hDown; positivity
        nlinarith [mul_nonneg hn (show 0 ≤ (j : ℝ) + 1 by positivity)]
    have ht (n : ℕ) : a (n + 1) - a n =
        ((j : ℝ) + 1) * (hDown n / ((n : ℝ) + ((j : ℝ) + 1))) -
          ((j : ℝ) + 3 / 2) * (hDown n / ((n : ℝ) + (((j + 1 : ℕ) : ℝ) + 1))) := by
      simp only [a, Nat.cast_add, Nat.cast_one]
      have h : ((n : ℝ) + 1) * hDown (n + 1) = ((n : ℝ) + 1 / 2) * hDown n := by
        linarith [hDown_succ n]
      rw [h]
      field_simp
      ring
    have hh := ((hs j).mul_left ((j : ℝ) + 1)).sub ((hs (j + 1)).mul_left ((j : ℝ) + 3 / 2))
    have hc : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (a (n + 1) - a n)) atTop
        (𝓝 (((j : ℝ) + 1) * S j - ((j : ℝ) + 3 / 2) * S (j + 1))) := by
      simp_rw [ht]
      convert hh.hasSum.tendsto_sum_nat using 1
      unfold S
      rw [Summable.tsum_sub ((hs j).mul_left _) ((hs (j + 1)).mul_left _),
        tsum_mul_left, tsum_mul_left]
    have hz : a 0 = 0 := by simp [a]
    simp only [Finset.sum_range_sub, hz, sub_zero] at hc
    exact (sub_eq_zero.mp (tendsto_nhds_unique hc ha)).symm
  change S k = _
  induction k with
  | zero => norm_num [hb, hDown]
  | succ k ih =>
    apply (mul_left_cancel₀ (a := (k : ℝ) + 3 / 2) (by positivity))
    rw [hrec, ih, Nat.cast_add, Nat.cast_one]
    have h := hDown_succ k
    rw [← h]
    field_simp [(N12.hDown_pos (k + 1)).ne']
    ring

end GrowthFragmentationMartingales.T68
