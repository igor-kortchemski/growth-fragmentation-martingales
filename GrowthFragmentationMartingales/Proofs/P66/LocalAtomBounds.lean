/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.AtomLimit
public import GrowthFragmentationMartingales.Proofs.P66.StepBounds

public section

open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P66

/-- On the range of ratios from one half to two the three decorated atom
formulas have a uniform bound by the common walk power law. -/
theorem perimeterAtom_local_bound {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (rule : PerimeterRule) :
    ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 0 < n → n ≤ 2 * k → k ≤ 2 * n → k ≠ n →
      (perimeterAtom rule q γ n k).toReal ≤
        C * (((k : ℤ) - n).natAbs : ℝ) ^ (-θ - 1) := by
  obtain ⟨B, hB, hweight⟩ := perimeterWeight_equivalent hq rule
  obtain ⟨D, hD, hratio⟩ := power_ratio_bound hB
    (f := perimeterWeight rule q γ) (fun n hn => by
      cases rule with
      | infinite =>
        rw [perimeterWeight, P61.hUp_eq_two_mul_hDown]
        exact mul_pos (mul_pos zero_lt_two (by exact_mod_cast hn)) (N12.hDown_pos n)
      | pointed => exact N12.hDown_pos n
      | largest => exact tiltedPartition_pos hq n)
    hweight
  obtain ⟨E, hE, hstep⟩ := stepLaw_abs_bound hq
  let r := perimeterWeightExponent θ rule
  let M := (1 / 2 : ℝ) ^ r + (2 : ℝ) ^ r
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨D * M * E, by positivity, ?_⟩
  intro n k hn hnk hkn hne
  have hk : 0 < k := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hnkR : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hnk
  have hknR : (k : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hkn
  let x := (k : ℝ) / n
  have hx : 0 < x := div_pos hkR hnR
  have hx₀ : 1 / 2 ≤ x := (le_div_iff₀ hnR).mpr (by linarith)
  have hx₁ : x ≤ 2 := (div_le_iff₀ hnR).mpr hknR
  have hpow : x ^ r ≤ M := by
    rcases le_total 0 r with hr | hr
    · exact (Real.rpow_le_rpow hx.le hx₁ hr).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) r))
    · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hx₀ hr).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) r))
  have hW : perimeterWeight rule q γ k / perimeterWeight rule q γ n ≤ D * M :=
    (hratio k n hk hn).trans (mul_le_mul_of_nonneg_left hpow hD.le)
  have hf : splitFactor rule n k ≤ 1 := by
    cases rule <;> unfold splitFactor <;> split_ifs <;> norm_num
  have hs : 0 ≤ stepLaw q γ ((k : ℤ) - n) := by
    have hγ := hq.2.2.1
    unfold stepLaw
    split <;> positivity
  have hw (j : ℕ) : 0 ≤ perimeterWeight rule q γ j := by
    cases rule with
    | infinite => unfold perimeterWeight hUp; exact Finset.sum_nonneg fun i _ => (N12.hDown_pos i).le
    | pointed => exact (N12.hDown_pos j).le
    | largest => exact (tiltedPartition_pos hq j).le
  have hw' := div_nonneg (hw k) (hw n)
  rw [toReal_perimeterAtom hq rule hn]
  calc
    _ ≤ stepLaw q γ ((k : ℤ) - n) * (perimeterWeight rule q γ k / perimeterWeight rule q γ n) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hs hf) hw'
    _ ≤ (E * (((k : ℤ) - n).natAbs : ℝ) ^ (-θ - 1)) * (D * M) :=
      mul_le_mul (hstep _ (by omega)) hW hw' (by positivity)
    _ = _ := by ring

private theorem abs_log_le_two_mul_abs_sub_one {x : ℝ} (hx : 1 / 2 ≤ x) :
    |Real.log x| ≤ 2 * |x - 1| := by
  have hp : 0 < x := by linarith
  have hu := Real.log_le_sub_one_of_pos hp
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hl
  have he : x⁻¹ - 1 = (1 - x) / x := by field_simp
  rw [he] at hl
  have hb : (1 - x) / x ≤ 2 * |x - 1| := by
    apply (div_le_iff₀ hp).mpr
    have hab := neg_abs_le (x - 1)
    nlinarith [mul_nonneg (abs_nonneg (x - 1)) (show 0 ≤ 2 * x - 1 by linarith)]
  exact abs_le.mpr ⟨by linarith, by linarith [le_abs_self (x - 1), abs_nonneg (x - 1)]⟩

/-- Uniform local bound for the quadratic log-jump test, prior to summing
over jumps in a shrinking relative-perimeter window. -/
theorem perimeterAtom_log_sq_bound {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (rule : PerimeterRule) :
    ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 0 < n → n ≤ 2 * k → k ≤ 2 * n → k ≠ n →
      (Real.log ((k : ℝ) / n)) ^ 2 * (perimeterAtom rule q γ n k).toReal ≤
        C * (((k : ℝ) / n) - 1) ^ 2 * (((k : ℤ) - n).natAbs : ℝ) ^ (-θ - 1) := by
  obtain ⟨C, hC, h⟩ := perimeterAtom_local_bound hq rule
  refine ⟨4 * C, by positivity, ?_⟩
  intro n k hn hnk hkn hne
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnkR : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hnk
  let x := (k : ℝ) / n
  have hx : 1 / 2 ≤ x := (le_div_iff₀ hnR).mpr (by linarith)
  have hlog := abs_log_le_two_mul_abs_sub_one hx
  have hsq : (Real.log x) ^ 2 ≤ 4 * (x - 1) ^ 2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg (Real.log x)) hlog 2
    rw [mul_pow, sq_abs, sq_abs] at hh
    convert hh using 1
    norm_num
  change (Real.log x) ^ 2 * _ ≤ _
  calc
    _ ≤ (4 * (x - 1) ^ 2) * (C * (((k : ℤ) - n).natAbs : ℝ) ^ (-θ - 1)) :=
      mul_le_mul hsq (h n k hn hnk hkn hne) ENNReal.toReal_nonneg (by positivity)
    _ = _ := by ring

end GrowthFragmentationMartingales.P66
