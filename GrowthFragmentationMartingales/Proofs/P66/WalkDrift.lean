/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.LargestRows

public section

open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P66

/-- Each column of the negative step-law mixture has the complementary mass
to its positive atom. -/
theorem kernel_column_hasSum (j : ℕ) :
    HasSum (fun l : ℕ => T68.kernel l j) (2 - binomialFactor j) := by
  have hh := (T68.summable_diskKernel 0).hasSum.sub (T68.summable_diskKernel j).hasSum
  rw [T68.tsum_diskKernel, T68.tsum_diskKernel] at hh
  have hh' : HasSum (fun l : ℕ => hDown l / ((l : ℝ) + 1) -
      hDown l / ((l : ℝ) + j + 1)) (2 - binomialFactor j) := by
    simpa [binomialFactor, hDown, add_assoc] using hh
  simpa only [← kernel_sub] using hh'

/-- The common step law is normalized throughout the weight class, including
the Cauchy case and the range without a finite first moment. -/
theorem stepLaw_hasSum_one {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) :
    HasSum (stepLaw q γ) 1 := by
  let a := columnCoefficient q γ hq
  let v (k : ℕ) := stepLaw q γ (Int.negSucc k)
  let f (z : ℕ × ℕ) := a z.1 * T68.kernel z.2 z.1
  have ha : HasSum a (1 / 2) := (T68.mean_succ _ (P61.mobileOffspring_critical hq)).div_const _
  have ha0 (j : ℕ) : 0 ≤ a j := by unfold a columnCoefficient T68.offspringProb; positivity
  have hpos (j : ℕ) : a j * binomialFactor j = stepLaw q γ j := (stepLaw_pos_eq_column hq j).symm
  have hcol (j : ℕ) : HasSum (fun l => f (j, l)) (a j * (2 - binomialFactor j)) :=
    (kernel_column_hasSum j).mul_left _
  have he (j : ℕ) : a j * (2 - binomialFactor j) = 2 * a j - stepLaw q γ j := by
    rw [mul_sub, hpos, mul_comm (a j) 2]
  have hs : HasSum (fun j => a j * (2 - binomialFactor j))
      (1 - ∑' j : ℕ, stepLaw q γ j) := by
    simp_rw [he]
    convert (ha.mul_left 2).sub (stepLaw_nat_summable hq).hasSum using 1
    norm_num
  have hf : Summable f := by
    apply (summable_prod_of_nonneg fun z => mul_nonneg (ha0 _) (kernel_nonneg _ _)).mpr
    refine ⟨fun j => (hcol j).summable, ?_⟩
    change Summable (fun j => ∑' l, f (j, l))
    simp_rw [fun j => (hcol j).tsum_eq]
    exact hs.summable
  have hfn : Summable (fun z : ℕ × ℕ => f (z.2, z.1)) := hf.prod_symm
  have hv (l : ℕ) : v l = ∑' j : ℕ, f (j, l) := T68.negative_eq_kernel hq l
  have hvsum : HasSum v (1 - ∑' j : ℕ, stepLaw q γ j) := by
    have ht : (∑' l, v l) = 1 - ∑' j : ℕ, stepLaw q γ j := by
      simp_rw [hv]
      have hswap : (∑' z : ℕ × ℕ, f (z.2, z.1)) = ∑' z, f z :=
        (Equiv.prodComm ℕ ℕ).tsum_eq f
      rw [← hfn.tsum_prod, hswap, hf.tsum_prod]
      change (∑' j, ∑' l, f (j, l)) = _
      simp_rw [fun j => (hcol j).tsum_eq]
      exact hs.tsum_eq
    rw [← ht]
    exact (hfn.prod.congr (fun l => (hv l).symm)).hasSum
  have hneg (j : ℕ) : -((j : ℤ) + 1) = Int.negSucc j := by omega
  have hh := HasSum.of_nat_of_neg_add_one (f := stepLaw q γ) (stepLaw_nat_summable hq).hasSum
    (by simpa only [hneg, v] using hvsum)
  simpa using hh

set_option maxHeartbeats 500000 in
/-- Exact cancellation for the upper transform. The residual is the mass of
walk steps whose resulting perimeter is negative. -/
theorem hUp_compensator_hasSum {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {m : ℕ} (hm : 0 < m) :
    HasSum (fun k : ℕ => stepLaw q γ ((k : ℤ) - m) * (hUp k / hUp m - 1))
      (∑' j : ℕ, stepLaw q γ (Int.negSucc (m + j))) := by
  have hwm : 0 < hUp m := by
    rw [P61.hUp_eq_two_mul_hDown]
    exact mul_pos (mul_pos zero_lt_two (by exact_mod_cast hm)) (N12.hDown_pos _)
  let f : ℤ → ℝ := fun k => stepLaw q γ (k - m)
  have hf : HasSum f 1 := (Equiv.subRight (m : ℤ)).hasSum_iff.mpr (stepLaw_hasSum_one hq)
  have hfn : Summable (fun k : ℕ => f (k : ℤ)) :=
    hf.summable.comp_injective (fun _ _ h => by exact_mod_cast h)
  have hmixed := (hUp_stepLaw_hasSum hq hm).div_const (hUp m)
  rw [div_self hwm.ne'] at hmixed
  have he (j : ℕ) : f (-((j : ℤ) + 1)) = stepLaw q γ (Int.negSucc (m + j)) := by
    unfold f
    congr 1
    omega
  have hneg : Summable (fun j : ℕ => f (-((j : ℤ) + 1))) :=
    hf.summable.comp_injective (fun _ _ h => by omega)
  have ht := HasSum.of_nat_of_neg_add_one (f := f) hfn.hasSum hneg.hasSum
  have hsum : (∑' j : ℕ, stepLaw q γ (Int.negSucc (m + j))) = 1 - ∑' k : ℕ, f k := by
    simp_rw [← he]
    linarith [hf.unique ht]
  rw [hsum]
  convert hmixed.sub hfn.hasSum using 1
  ext k
  unfold f
  ring

end GrowthFragmentationMartingales.P66
