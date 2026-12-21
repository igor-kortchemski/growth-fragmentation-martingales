/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.RegularVariation
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

public section

open Set MeasureTheory
open scoped NNReal

namespace GrowthFragmentationMartingales.P66

/-- The nonnegative step atoms are nonnegative as real masses. -/
theorem stepLaw_nat_nonneg (q : ℕ → ℝ≥0) {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    0 ≤ stepLaw q γ (k : ℤ) := by
  simp only [stepLaw, Int.natCast_nonneg, ite_true, Int.toNat_natCast]
  positivity

/-- The positive-step tail above `n` has the power bound needed for the
exponential logarithmic-jump test. -/
theorem stepLaw_pos_weighted_tail {q : ℕ → ℝ≥0} {c γ θ β : ℝ}
    (hq : IsWeightClass q c γ θ) (hβ : β < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      Summable (fun j : ℕ => ((j + (n + 1) : ℕ) : ℝ) ^ β * stepLaw q γ (j + (n + 1) : ℕ)) ∧
      (∑' j : ℕ, ((j + (n + 1) : ℕ) : ℝ) ^ β * stepLaw q γ (j + (n + 1) : ℕ)) ≤
        C * (n : ℝ) ^ (β - θ) := by
  obtain ⟨A, hA, hbound⟩ := stepLaw_pos_bound hq
  have hγ := hq.2.2.1
  refine ⟨A / (θ - β), div_pos hA (sub_pos.mpr hβ), ?_⟩
  intro n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let r := β - θ - 1
  have hr : r < -1 := by dsimp [r]; linarith
  let f : ℕ → ℝ := fun k => (k : ℝ) ^ β * stepLaw q γ (k : ℤ)
  have hnonneg (k : ℕ) : 0 ≤ f k :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (stepLaw_nat_nonneg q hγ k)
  have hcomp (k : ℕ) (hk : 0 < k) : f k ≤ A * (k : ℝ) ^ r := by
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    calc
      f k ≤ (k : ℝ) ^ β * (A * (k : ℝ) ^ (-θ - 1)) :=
        mul_le_mul_of_nonneg_left (hbound k hk) (Real.rpow_nonneg hk'.le _)
      _ = A * (k : ℝ) ^ r := by
        rw [show r = β + (-θ - 1) by dsimp [r]; ring, Real.rpow_add hk']
        ring
  have hs := (summable_nat_add_iff (n + 1)).mpr (Real.summable_nat_rpow.mpr hr)
  have hf : Summable (fun j : ℕ => f (j + (n + 1))) :=
    Summable.of_nonneg_of_le (fun _ => hnonneg _) (fun _ => hcomp _ (by omega))
      (hs.mul_left A)
  refine ⟨hf, ?_⟩
  have hanti : AntitoneOn (fun x : ℝ => x ^ r) (Ici (n : ℝ)) :=
    fun _ hx _ _ hxy => Real.rpow_le_rpow_of_nonpos (hn'.trans_le hx) hxy (by linarith)
  have hint := hanti.tsum_comp_add_le_integral n (integrableOn_Ioi_rpow_of_lt hr hn')
    (fun x hx => Real.rpow_nonneg (hn'.trans (mem_Ioi.mp hx)).le _)
  rw [integral_Ioi_rpow_of_lt hr hn', show r + 1 = β - θ by dsimp [r]; ring] at hint
  change (∑' j : ℕ, f (j + (n + 1))) ≤ _
  calc
    _ ≤ ∑' j : ℕ, A * ((j + (n + 1) : ℕ) : ℝ) ^ r :=
      hf.tsum_le_tsum (fun _ => hcomp _ (by omega)) (hs.mul_left A)
    _ ≤ A * (-(n : ℝ) ^ (β - θ) / (β - θ)) := by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (by simpa only [Nat.add_right_comm, Nat.add_assoc] using hint) hA.le
    _ = _ := by rw [show β - θ = -(θ - β) by ring, div_neg, neg_div, neg_neg]; ring

end GrowthFragmentationMartingales.P66
