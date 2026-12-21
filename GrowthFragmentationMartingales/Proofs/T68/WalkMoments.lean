/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.DiskEvaluation
public import GrowthFragmentationMartingales.Proofs.T68.DiskKernel
public import GrowthFragmentationMartingales.Proofs.T68.Series

public section

open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.T68

noncomputable def kernel (l j : ℕ) : ℝ :=
  hDown l * (1 / ((l : ℝ) + 1) - 1 / ((l : ℝ) + j + 1))

private noncomputable def beta (j : ℕ) : ℝ := 2 / ((2 * (j : ℝ) + 1) * hDown j)

theorem kernel_eq (l j : ℕ) :
    kernel l j = hDown l * ((j : ℝ) / (((l : ℝ) + 1) * ((l : ℝ) + j + 1))) := by
  unfold kernel
  field_simp
  ring

private theorem kernel_nonneg (l j : ℕ) : 0 ≤ kernel l j := by
  apply mul_nonneg (N12.hDown_pos _).le
  apply sub_nonneg.mpr
  apply one_div_le_one_div_of_le (by positivity)
  linarith [Nat.cast_nonneg (α := ℝ) j]

private theorem weighted_kernel (l j : ℕ) :
    ((l : ℝ) + 1) * kernel l j = (j : ℝ) * (hDown l / ((l : ℝ) + j + 1)) := by
  unfold kernel
  field_simp
  ring

private theorem stepLaw_nonneg_all (q : ℕ → ℝ≥0) {γ : ℝ} (hγ : 0 < γ) (k : ℤ) :
    0 ≤ stepLaw q γ k := by
  unfold stepLaw
  split <;> positivity

private theorem offspringProb_zero_mobile {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) :
    offspringProb (P61.mobileOffspring q γ hq) 0 = 4 * γ := by
  have hγ := hq.2.2.1
  simp [offspringProb, P61.mobileMass, hγ.le]

private theorem positive_eq_beta {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (j : ℕ) :
    let μ := P61.mobileOffspring q γ hq
    stepLaw q γ j = (((j : ℝ) + 1) * offspringProb μ (j + 1) / 2) * beta j := by
  intro μ
  have hγ := hq.2.2.1
  have ha := Nat.choose_succ_right_eq (2 * j + 1) j
  have hb := Nat.choose_mul_succ_eq (2 * j) j
  have hj : 2 * j + 1 - j = j + 1 := by omega
  rw [hj] at ha hb
  have hchoose : (Nat.choose (2 * j + 1) (j + 1) : ℝ) * ((j : ℝ) + 1) =
      (Nat.choose (2 * j) j : ℝ) * (2 * (j : ℝ) + 1) := by
    exact_mod_cast ha.trans hb.symm
  have hz : (0 : ℝ) ≤ 1 / (4 * γ) := by positivity
  have hcoef : offspringProb μ (j + 1) = (Nat.choose (2 * j + 1) (j + 1) : ℝ) *
      (q (j + 1) : ℝ) * (1 / (4 * γ)) ^ j := by
    simp only [μ, offspringProb, P61.mobileOffspring_apply, P61.mobileMass,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hz]
  rw [hcoef, beta]
  unfold stepLaw
  simp only [Int.natCast_nonneg, ite_true, Int.toNat_natCast, zpow_neg, zpow_natCast]
  rw [div_mul_eq_mul_div, mul_assoc]
  have hD : ((j : ℝ) + 1) * (Nat.choose (2 * j + 1) (j + 1) : ℝ) =
      (2 * (j : ℝ) + 1) * (Nat.choose (2 * j) j : ℝ) := by linarith
  unfold hDown
  have hbin : (0 : ℝ) < Nat.choose (2 * j) j := by exact_mod_cast Nat.choose_pos (by omega)
  field_simp [hγ.ne', hbin.ne']
  have hh : γ ^ j * γ⁻¹ ^ j * (1 / 4 : ℝ) ^ j * 4 ^ j = 1 := by
    rw [← mul_pow, ← mul_pow, ← mul_pow]
    have he : γ * γ⁻¹ * (1 / 4 : ℝ) * 4 = 1 := by field_simp
    rw [he, one_pow]
  linear_combination
    -(q (j + 1) : ℝ) * hD -
      (q (j + 1) : ℝ) * ((j : ℝ) + 1) * (Nat.choose (2 * j + 1) (j + 1) : ℝ) * hh

/-- The nonnegative kernel expansion of the negative half of the step law. -/
theorem negative_eq_kernel {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (l : ℕ) :
    let μ := P61.mobileOffspring q γ hq
    stepLaw q γ (Int.negSucc l) =
      ∑' j : ℕ, (((j : ℝ) + 1) * offspringProb μ (j + 1) / 2) * kernel l j := by
  intro μ
  let C (j : ℕ) := ((j : ℝ) + 1) * offspringProb μ (j + 1)
  have hc : HasSum C 1 := mean_succ μ (P61.mobileOffspring_critical hq)
  have hC (j : ℕ) : 0 ≤ C j := by unfold C offspringProb; positivity
  have hn (j : ℕ) : 0 ≤ C j / ((l : ℝ) + j + 1) := div_nonneg (hC j) (by positivity)
  have hl (j : ℕ) : C j / ((l : ℝ) + j + 1) ≤ C j :=
    div_le_self (hC j) (by linarith [Nat.cast_nonneg (α := ℝ) l, Nat.cast_nonneg (α := ℝ) j])
  have hs : Summable (fun j : ℕ => C j / ((l : ℝ) + j + 1)) :=
    Summable.of_nonneg_of_le hn hl hc.summable
  have he (j : ℕ) : (C j / 2) * kernel l j = (hDown l / 2) *
      (C j * (1 / ((l : ℝ) + 1)) - C j / ((l : ℝ) + j + 1)) := by
    unfold kernel
    ring
  change _ = ∑' j : ℕ, (C j / 2) * kernel l j
  simp_rw [he, tsum_mul_left]
  rw [Summable.tsum_sub (hc.summable.mul_right _) hs, tsum_mul_right, hc.tsum_eq, one_mul]
  have hγ := hq.2.2.1
  have hidx : (-1 - Int.negSucc l).toNat = l := by omega
  have hexp : -(Int.negSucc l) = ((l + 1 : ℕ) : ℤ) := by omega
  have hneg : ¬ (0 : ℤ) ≤ Int.negSucc l := by omega
  simp only [stepLaw, ite_eq_right hneg, hidx, hexp, zpow_natCast, pow_succ]
  cases l with
  | zero =>
    simp only [Nat.cast_zero, zero_add]
    have hh (j : ℕ) : C j / ((j : ℝ) + 1) = offspringProb μ (j + 1) := by
      unfold C
      exact mul_div_cancel_left₀ _ (show (j : ℝ) + 1 ≠ 0 by positivity)
    simp_rw [hh]
    rw [positive_prob_sum, offspringProb_zero_mobile hq]
    norm_num [partWfull, hDown]
    ring
  | succ l =>
    rw [partWfull_eq_forestLeafMass hq (Nat.succ_pos l), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
      P61.boundary_coefficient, ← integral_leafGF_pow hq]
    have H := integral_leafGF_pow_succ hq l
    dsimp only at H
    rw [offspringProb_zero_mobile hq] at H
    let R := (∫⁻ t : ℝ in Set.Icc 0 1, leafGF μ (ENNReal.ofReal t) ^ (l + 1)).toReal
    change 2 * (hDown (l + 1) * γ ^ (-(l + 1 : ℤ)) * R) * (γ ^ (l + 1) * γ) = _
    have H' : (4 * γ) * R =
        1 / (((l + 1 : ℕ) : ℝ) + 1) - ∑' j : ℕ, C j / (((l + 1 : ℕ) : ℝ) + j + 1) := by
      change (4 * γ) * R = 1 / ((l : ℝ) + 2) - ∑' j : ℕ, C j / ((l : ℝ) + j + 2) at H
      have hden (j : ℕ) : (((l + 1 : ℕ) : ℝ) + j + 1) = (l : ℝ) + j + 2 := by
        push_cast
        ring
      have hden0 : (((l + 1 : ℕ) : ℝ) + 1) = (l : ℝ) + 2 := by push_cast; ring
      simpa only [hden, hden0] using H
    rw [← H', zpow_neg, ← Nat.cast_one (R := ℤ), ← Nat.cast_add, zpow_natCast]
    field_simp [hγ.ne', (pow_pos hγ (l + 1)).ne']
    ring

private theorem tsum_kernel (j : ℕ) :
    HasSum (fun l : ℕ => kernel l j) (2 - beta j) := by
  have he (l : ℕ) : kernel l j =
      hDown l / ((l : ℝ) + 1) - hDown l / ((l : ℝ) + (j + 1)) := by
    unfold kernel
    ring
  simp_rw [he]
  have h := (summable_diskKernel 0).hasSum.sub (summable_diskKernel j).hasSum
  rw [tsum_diskKernel 0, tsum_diskKernel j] at h
  simpa [beta, hDown] using h

private theorem tsum_weighted_kernel (j : ℕ) :
    HasSum (fun l : ℕ => ((l : ℝ) + 1) * kernel l j) ((j : ℝ) * beta j) := by
  simp_rw [weighted_kernel]
  have h := (summable_diskKernel j).hasSum.mul_left (j : ℝ)
  rw [tsum_diskKernel] at h
  simpa only [beta, ← add_assoc] using h

private theorem negative_hasSum_of_kernel {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (w B : ℕ → ℝ) (hw : ∀ l, 0 ≤ w l)
    (hB : ∀ j, HasSum (fun l : ℕ => w l * kernel l j) (B j))
    (hS : Summable (fun j : ℕ =>
      (((j : ℝ) + 1) * offspringProb (P61.mobileOffspring q γ hq) (j + 1) / 2) * B j)) :
    HasSum (fun l : ℕ => w l * stepLaw q γ (Int.negSucc l))
      (∑' j : ℕ, (((j : ℝ) + 1) * offspringProb (P61.mobileOffspring q γ hq) (j + 1) / 2) * B j) := by
  let a (j : ℕ) := ((j : ℝ) + 1) * offspringProb (P61.mobileOffspring q γ hq) (j + 1) / 2
  let f (z : ℕ × ℕ) := a z.1 * (w z.2 * kernel z.2 z.1)
  have he (j : ℕ) : HasSum (fun l => f (j, l)) (a j * B j) := (hB j).mul_left _
  have hf : Summable f := by
    apply (summable_prod_of_nonneg (fun z =>
      mul_nonneg (by dsimp [a, offspringProb]; positivity) (mul_nonneg (hw _) (kernel_nonneg _ _)))).mpr
    refine ⟨fun j => (he j).summable, ?_⟩
    change Summable (fun j => ∑' l, f (j, l))
    simp_rw [fun j => (he j).tsum_eq]
    exact hS
  have hh (l : ℕ) : w l * stepLaw q γ (Int.negSucc l) = ∑' j : ℕ, f (j, l) := by
    rw [negative_eq_kernel hq, ← tsum_mul_left]
    exact tsum_congr fun j => by dsimp [f, a]; ring
  simp_rw [hh]
  have hg : Summable (Function.uncurry (fun l j => f (j, l))) := hf.prod_symm
  apply hg.prod.hasSum_iff.mpr
  rw [← hg.tsum_prod]
  change (∑' x : ℕ × ℕ, f (x.2, x.1)) = _
  exact ((Equiv.prodComm ℕ ℕ).tsum_eq f).trans
    (hf.tsum_prod.trans (tsum_congr fun j => (he j).tsum_eq))

/-- The frozen step masses sum to one and have a finite, centered first moment
in the dilute range. -/
theorem stepLaw_normalized_centered {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (hθ : 1 < θ) :
    (∀ k : ℤ, 0 ≤ stepLaw q γ k) ∧ HasSum (stepLaw q γ) 1 ∧
      HasSum (fun k : ℤ => (k : ℝ) * stepLaw q γ k) 0 ∧
      Summable (fun k : ℤ => |(k : ℝ)| * stepLaw q γ k) := by
  let μ := P61.mobileOffspring q γ hq
  let a (j : ℕ) := ((j : ℝ) + 1) * offspringProb μ (j + 1) / 2
  have ha : HasSum a (1 / 2) :=
    (mean_succ μ (P61.mobileOffspring_critical hq)).div_const _
  have hp (j : ℕ) : a j * beta j = stepLaw q γ j := (positive_eq_beta hq j).symm
  have hv := stepLaw_nonneg_all q hq.2.2.1
  have hp0 : Summable (fun j : ℕ => stepLaw q γ j) := by
    have hle (j : ℕ) : stepLaw q γ j ≤ (2 * (j : ℝ) + 1) * stepLaw q γ j := by
      nlinarith [Nat.cast_nonneg (α := ℝ) j, hv (j : ℤ)]
    exact Summable.of_nonneg_of_le (fun j : ℕ => hv (j : ℤ)) hle (summable_aqTerms hq hθ)
  have hp1 : Summable (fun j : ℕ => (j : ℝ) * stepLaw q γ j) := by
    apply Summable.of_nonneg_of_le (fun j => mul_nonneg (Nat.cast_nonneg j) (hv j)) _
      (summable_aqTerms hq hθ)
    intro j
    nlinarith [Nat.cast_nonneg (α := ℝ) j, hv j]
  have ho : HasSum (fun j => 2 * a j - stepLaw q γ j) (1 - ∑' j : ℕ, stepLaw q γ j) := by
    convert (ha.mul_left 2).sub hp0.hasSum using 1
    norm_num
  have hm0 (j : ℕ) : a j * (2 - beta j) = 2 * a j - stepLaw q γ j := by
    rw [mul_sub, hp, mul_comm (a j)]
  have hm1 (j : ℕ) : a j * ((j : ℝ) * beta j) = (j : ℝ) * stepLaw q γ j := by
    rw [mul_left_comm, hp]
  have hsum0 : Summable (fun j => a j * (2 - beta j)) := ho.summable.congr (fun j => (hm0 j).symm)
  have hsum1 : Summable (fun j => a j * ((j : ℝ) * beta j)) := hp1.congr (fun j => (hm1 j).symm)
  have hn := negative_hasSum_of_kernel hq (fun _ => 1) (fun j => 2 - beta j)
    (fun _ => zero_le_one) (fun j => by simpa only [one_mul] using tsum_kernel j) hsum0
  change HasSum (fun l => 1 * stepLaw q γ (Int.negSucc l)) (∑' j, a j * (2 - beta j)) at hn
  simp only [one_mul, hm0, ho.tsum_eq] at hn
  have hn1 := negative_hasSum_of_kernel hq (fun l => (l : ℝ) + 1) (fun j => (j : ℝ) * beta j)
    (fun _ => by positivity) tsum_weighted_kernel hsum1
  change HasSum (fun l : ℕ => ((l : ℝ) + 1) * stepLaw q γ (Int.negSucc l))
    (∑' j, a j * ((j : ℝ) * beta j)) at hn1
  simp only [hm1] at hn1
  have he (j : ℕ) : (-(j + 1 : ℤ)) = Int.negSucc j := by omega
  have hs : HasSum (stepLaw q γ) ((∑' j : ℕ, stepLaw q γ j) +
      (1 - ∑' j : ℕ, stepLaw q γ j)) :=
    .of_nat_of_neg_add_one hp0.hasSum (by simpa only [he] using hn)
  have hj (j : ℕ) : ((Int.negSucc j : ℤ) : ℝ) = -((j : ℝ) + 1) := by
    rw [← he, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one]
  refine ⟨hv, by simpa using hs, ?_, ?_⟩
  · have H := HasSum.of_nat_of_neg_add_one (f := fun k : ℤ => (k : ℝ) * stepLaw q γ k)
      (by simpa only [Int.cast_natCast] using hp1.hasSum)
      (by simpa only [he, hj, neg_mul] using hn1.neg)
    simpa using H
  · apply Summable.of_nat_of_neg_add_one
    · convert hp1 using 1
      funext j
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg j)]
    · convert hn1.summable using 1
      funext j
      rw [he, hj, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) + 1)]

end GrowthFragmentationMartingales.T68
