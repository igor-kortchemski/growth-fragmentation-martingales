/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.LocalAtomBounds
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

public section

open Set MeasureTheory
open scoped NNReal

namespace GrowthFragmentationMartingales.P66

/-- Power sum used to bound small jumps uniformly up to a finite cutoff. -/
theorem sum_discrete_rpow_le {r : ℝ} (hr : -1 < r) (D : ℕ) :
    (∑ i ∈ Finset.range D, ((i + 1 : ℕ) : ℝ) ^ r) ≤
      (1 + 1 / (r + 1)) * (D : ℝ) ^ (r + 1) := by
  have hr' : 0 < r + 1 := by linarith
  by_cases hn : 0 ≤ r
  · have hs : (∑ i ∈ Finset.range D, ((i + 1 : ℕ) : ℝ) ^ r) ≤ (D : ℝ) * (D : ℝ) ^ r := by
      calc
        _ ≤ ∑ _i ∈ Finset.range D, (D : ℝ) ^ r := by
          apply Finset.sum_le_sum
          intro i hi
          exact Real.rpow_le_rpow (by positivity)
            (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)) hn
        _ = _ := by simp
    have he : (D : ℝ) ^ (r + 1) = (D : ℝ) * (D : ℝ) ^ r := by
      rw [Real.rpow_add' (Nat.cast_nonneg D) hr'.ne', Real.rpow_one, mul_comm]
    rw [← he] at hs
    exact hs.trans (le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg D) _)
      (by have := one_div_nonneg.mpr hr'.le; linarith))
  · have ha : AntitoneOn (fun x : ℝ => x ^ r) (Ioc 0 (0 + (D : ℝ))) :=
      fun x hx _ _ hxy => Real.rpow_le_rpow_of_nonpos hx.1 hxy (le_of_not_ge hn)
    have hi : IntegrableOn (fun x : ℝ => x ^ r) (Icc 0 (0 + (D : ℝ))) := by
      have hh := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := (D : ℝ)) hr
      rw [zero_add, integrableOn_Icc_iff_integrableOn_Ioc]
      exact hh.1
    have hs := ha.sum_le_integral_of_integrableOn hi
    simp only [zero_add, integral_rpow (Or.inl hr), Real.zero_rpow hr'.ne', sub_zero] at hs
    exact hs.trans (by
      rw [div_eq_mul_inv, one_div, add_mul, one_mul, mul_comm (r + 1)⁻¹]
      linarith [Real.rpow_nonneg (Nat.cast_nonneg D) (r + 1)])

/-- Sum of the scaled quadratic masses along either side of the starting
perimeter, up to (D) lattice steps from its center. -/
theorem perimeterAtom_quadratic_cutoff {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : PerimeterRule) :
    ∃ B : ℝ, 0 < B ∧ ∀ (m D : ℕ) (k : ℕ → ℕ), 0 < m →
      (∀ i < D, m ≤ 2 * k i ∧ k i ≤ 2 * m ∧ ((k i : ℤ) - m).natAbs = i + 1) →
      (m : ℝ) ^ θ * (∑ i ∈ Finset.range D,
        Real.log ((k i : ℝ) / m) ^ 2 * (perimeterAtom rule q γ m (k i)).toReal) ≤
          B * ((D : ℝ) / m) ^ (2 - θ) := by
  obtain ⟨C, hC, hbound⟩ := perimeterAtom_log_sq_bound hq rule
  have ht : 0 < 2 - θ := by linarith [hq.2.2.2.2.1]
  refine ⟨C * (1 + 1 / (2 - θ)), by positivity, ?_⟩
  intro m D k hm hk
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  let A := C * (m : ℝ) ^ (θ - 2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hterm (i : ℕ) (hi : i ∈ Finset.range D) :
      (m : ℝ) ^ θ *
        (Real.log ((k i : ℝ) / m) ^ 2 * (perimeterAtom rule q γ m (k i)).toReal) ≤
        A * ((i + 1 : ℕ) : ℝ) ^ (1 - θ) := by
    obtain ⟨hl, hu, hd⟩ := hk i (Finset.mem_range.mp hi)
    have hne : k i ≠ m := by
      intro he
      simp [he] at hd
    have habs : |(k i : ℝ) - (m : ℝ)| = ((i + 1 : ℕ) : ℝ) := by
      have hh : |((k i : ℤ) - (m : ℤ))| = ((i + 1 : ℕ) : ℤ) := by
        rw [Int.abs_eq_natAbs, hd]
      exact_mod_cast hh
    have hsq : (((k i : ℝ) / m) - 1) ^ 2 =
        (((i + 1 : ℕ) : ℝ) / m) ^ 2 := by
      have he : (k i : ℝ) / m - 1 = ((k i : ℝ) - m) / m := by
        rw [sub_div, div_self hmR.ne']
      rw [he, div_pow, div_pow, ← sq_abs (_ - _), habs]
    calc
      _ ≤ (m : ℝ) ^ θ * (C * (((k i : ℝ) / m) - 1) ^ 2 *
          ((((k i : ℤ) - m).natAbs : ℝ) ^ (-θ - 1))) :=
        mul_le_mul_of_nonneg_left (hbound m (k i) hm hl hu hne) (by positivity)
      _ = _ := by
        rw [hd, hsq, div_pow]
        have hrm : (m : ℝ) ^ (θ - 2) = (m : ℝ) ^ θ / (m : ℝ) ^ 2 := by
          rw [Real.rpow_sub hmR, Real.rpow_two]
        have hri : ((i + 1 : ℕ) : ℝ) ^ (1 - θ) =
            ((i + 1 : ℕ) : ℝ) ^ 2 * ((i + 1 : ℕ) : ℝ) ^ (-θ - 1) := by
          rw [show 1 - θ = 2 + (-θ - 1) by ring, Real.rpow_add (by positivity),
            Real.rpow_two]
        dsimp only [A]
        rw [hrm, hri]
        ring
  calc
    _ ≤ A * (∑ i ∈ Finset.range D, ((i + 1 : ℕ) : ℝ) ^ (1 - θ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    _ ≤ A * ((1 + 1 / (2 - θ)) * (D : ℝ) ^ (2 - θ)) := by
      apply mul_le_mul_of_nonneg_left _ hA
      convert sum_discrete_rpow_le (r := 1 - θ) (by linarith) D using 1
      ring_nf
    _ = _ := by
      rw [Real.div_rpow (by positivity) hmR.le]
      have he : (θ - 2) = -(2 - θ) := by ring
      dsimp only [A]
      rw [he, Real.rpow_neg hmR.le, div_eq_mul_inv]
      ring

end GrowthFragmentationMartingales.P66
