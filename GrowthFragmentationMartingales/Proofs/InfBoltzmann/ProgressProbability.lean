/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Algebra.BigOperators.Intervals

public section

open Set MeasureTheory

namespace GrowthFragmentationMartingales.InfBoltzmann

/-- A fixed positive decrease in expected remaining work on each
failure event rules out indefinite failure. A two-step estimate can be
used by taking the even subsequence. -/
theorem ae_eventually_leaves_of_bounded_drift {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (bad : ℕ → Set Ω)
    (work : ℕ → ℝ) (hw : ∀ n, 0 ≤ work n) {δ : ℝ} (hδ : 0 < δ)
    (hdrift : ∀ n, δ * μ.real (bad n) ≤ work n - work (n + 1)) :
    ∀ᵐ x ∂μ, ∃ n, x ∉ bad n := by
  let S := ⋂ n, bad n
  have hsum (n : ℕ) : (n : ℝ) * (δ * μ.real S) ≤ work 0 - work n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hSn : μ.real S ≤ μ.real (bad n) := measureReal_mono (iInter_subset bad n)
      have hd := (mul_le_mul_of_nonneg_left hSn hδ.le).trans (hdrift n)
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith
  have hz : μ.real S = 0 := by
    by_contra hn
    have hp : 0 < μ.real S := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
    obtain ⟨n, hn⟩ := exists_nat_gt (work 0 / (δ * μ.real S))
    have ht := (div_lt_iff₀ (mul_pos hδ hp)).mp hn
    linarith [hsum n, hw n]
  apply ae_iff.mpr
  have he : {x | ¬ ∃ n, x ∉ bad n} = S := by
    ext x
    simp [S]
  rw [he]
  exact (ENNReal.toReal_eq_zero_iff (μ S)).mp hz |>.resolve_right (measure_ne_top μ S)

end GrowthFragmentationMartingales.InfBoltzmann
