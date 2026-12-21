/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.LargestConvolution

@[expose] public section

open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P66

/-- The nonnegative atoms of the common step law are summable throughout
the weight class. -/
theorem stepLaw_nat_summable {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) :
    Summable fun j : ℕ => stepLaw q γ j := by
  obtain ⟨C, hC, h⟩ := stepLaw_pos_bound hq
  have hr : -θ - 1 < -1 := by linarith [hq.2.2.2.1]
  apply ((Real.summable_nat_rpow.mpr hr).mul_left C).of_norm_bounded_eventually_nat
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with j hj
  simpa only [Real.norm_of_nonneg (stepLaw_nat_nonneg q hq.2.2.1 j)] using h j hj

private theorem kernel_le_one (l j : ℕ) : T68.kernel l j ≤ 1 :=
  (kernel_le l j).trans (by simpa [hDown] using hDown_antitone (Nat.zero_le l))

private theorem sum_kernel_column {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (l : ℕ) :
    Summable (fun j => columnCoefficient q γ hq j * T68.kernel l j) := by
  have ha : HasSum (columnCoefficient q γ hq) (1 / 2) :=
    (T68.mean_succ _ (P61.mobileOffspring_critical hq)).div_const _
  have ha0 (j : ℕ) : 0 ≤ columnCoefficient q γ hq j := by unfold columnCoefficient T68.offspringProb; positivity
  exact Summable.of_nonneg_of_le (fun j => mul_nonneg (ha0 j) (kernel_nonneg l j))
    (fun j => mul_le_of_le_one_right (ha0 j) (kernel_le_one l j)) ha.summable

/-- The disk recurrence in terms of the two halves of the step distribution.
It makes no first-moment assumption on the walk. -/
theorem stepLaw_disk_recurrence {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (n : ℕ) :
    (∑' j : ℕ, stepLaw q γ j * stepLaw q γ (Int.negSucc (n + 1 + j))) +
      (1 / 2) * (∑ l ∈ Finset.range (n + 1), stepLaw q γ (Int.negSucc l) *
        stepLaw q γ (Int.negSucc (n - l))) =
      stepLaw q γ (Int.negSucc (n + 1)) := by
  let a := columnCoefficient q γ hq
  let b := binomialFactor
  let v (k : ℕ) := stepLaw q γ (Int.negSucc k)
  let p (z : ℕ × ℕ) := a z.1 * b z.1 * (a z.2 * T68.kernel (n + 1 + z.1) z.2)
  let t (l : ℕ) (z : ℕ × ℕ) := (a z.1 * T68.kernel l z.1) * (a z.2 * T68.kernel (n - l) z.2)
  let u (z : ℕ × ℕ) := a z.1 * T68.kernel (n + 1) z.1 * a z.2
  have ha : HasSum a (1 / 2) := (T68.mean_succ _ (P61.mobileOffspring_critical hq)).div_const _
  have ha0 (j : ℕ) : 0 ≤ a j := by dsimp [a, columnCoefficient, T68.offspringProb]; positivity
  have hpos (j : ℕ) : a j * b j = stepLaw q γ j := (stepLaw_pos_eq_column hq j).symm
  have hpos0 (j : ℕ) := stepLaw_nat_nonneg q hq.2.2.1 j
  have hp : Summable p := by
    refine Summable.of_nonneg_of_le ?_ ?_ (summable_mul_of_summable_norm
      (stepLaw_nat_summable hq).norm ha.summable.norm)
    · intro z
      unfold p
      rw [hpos]
      exact mul_nonneg (hpos0 _) (mul_nonneg (ha0 _) (kernel_nonneg _ _))
    · intro z
      unfold p
      rw [hpos]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (ha0 _) (kernel_le_one _ _)) (hpos0 _)
  have ht (l : ℕ) : Summable (t l) :=
    summable_mul_of_summable_norm (sum_kernel_column hq l).norm (sum_kernel_column hq (n - l)).norm
  have hu : Summable u :=
    summable_mul_of_summable_norm (sum_kernel_column hq (n + 1)).norm ha.summable.norm
  have hp_eval :
      (∑' z, p z) = ∑' j : ℕ, stepLaw q γ j * v (n + 1 + j) := by
    rw [hp.tsum_prod]
    apply tsum_congr
    intro j
    simp only [p, hpos, tsum_mul_left, v, T68.negative_eq_kernel hq]
    rfl
  have hv (l : ℕ) : v l = ∑' j, columnCoefficient q γ hq j * T68.kernel l j :=
    T68.negative_eq_kernel hq l
  have ht_eval (l : ℕ) : (∑' z, t l z) = v l * v (n - l) := by
    rw [← tsum_mul_tsum_of_summable_norm (sum_kernel_column hq l).norm
      (sum_kernel_column hq (n - l)).norm, ← hv, ← hv]
  have hu_eval : (∑' z, u z) = v (n + 1) * (1 / 2) := by
    rw [← tsum_mul_tsum_of_summable_norm (sum_kernel_column hq (n + 1)).norm ha.summable.norm,
      ha.tsum_eq, ← hv]
  have hsym (z : ℕ × ℕ) :
      p z + p (z.2, z.1) + (∑ l ∈ Finset.range (n + 1), t l z) =
        2 * (u z + u (z.2, z.1)) := by
    have hh := congrArg (fun x : ℝ => (a z.1 * a z.2) * x) (largest_column_identity n z.1 z.2)
    simp only [p, t, u, b, mul_add, Finset.mul_sum] at *
    convert hh using 1
    · congr 1
      · ring
      · exact Finset.sum_congr rfl fun l _ => by ring
    · ring
  have hswap (g : ℕ × ℕ → ℝ) :
      (∑' z : ℕ × ℕ, g z.swap) = ∑' z, g z := (Equiv.prodComm ℕ ℕ).tsum_eq g
  have hsum := congrArg (fun f : ℕ × ℕ → ℝ => ∑' z, f z) (funext hsym)
  change (∑' z, (p z + p z.swap + ∑ l ∈ Finset.range (n + 1), t l z)) =
    ∑' z, 2 * (u z + u z.swap) at hsum
  rw [Summable.tsum_add (hp.add hp.prod_symm) (summable_sum (fun l (_ : l ∈ Finset.range (n + 1)) => ht l)),
    Summable.tsum_add hp hp.prod_symm, Summable.tsum_finsetSum (fun l _ => ht l),
    tsum_mul_left, Summable.tsum_add hu hu.prod_symm, hswap p, hswap u, hp_eval, hu_eval] at hsum
  simp_rw [ht_eval] at hsum
  change _ + (1 / 2) * (∑ l ∈ Finset.range (n + 1), v l * v (n - l)) = v (n + 1)
  linarith

private theorem splitFactor_add_reflect {n k : ℕ} (hk : k ≤ n) :
    splitFactor .largest (n + 1) k + splitFactor .largest (n + 1) (n - k) = 1 := by
  unfold splitFactor
  split_ifs <;> (try omega) <;> norm_num

private theorem sum_largest_symmetric (n : ℕ) (f : ℕ → ℝ)
    (hf : ∀ k ≤ n, f (n - k) = f k) :
    (∑ k ∈ Finset.range (n + 1), splitFactor .largest (n + 1) k * f k) =
      (1 / 2) * ∑ k ∈ Finset.range (n + 1), f k := by
  let S := ∑ k ∈ Finset.range (n + 1), splitFactor .largest (n + 1) k * f k
  have he : S = ∑ k ∈ Finset.range (n + 1), splitFactor .largest (n + 1) (n - k) * f k := by
    unfold S
    calc
      _ = ∑ k ∈ Finset.range (n + 1),
          splitFactor .largest (n + 1) (n + 1 - 1 - k) * f (n + 1 - 1 - k) :=
        (Finset.sum_range_reflect _ _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Nat.add_sub_cancel, hf k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  have hh : S + S = ∑ k ∈ Finset.range (n + 1), f k := by
    conv_lhs => lhs; rw [he]
    unfold S
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [← add_mul, add_comm, splitFactor_add_reflect (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), one_mul]
  change S = _
  linarith

/-- The undiscounted largest-cycle row sums to its entrance weight. -/
theorem largest_stepLaw_hasSum {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {m : ℕ} (hm : 0 < m) :
    HasSum (fun k : ℕ => splitFactor .largest m k * stepLaw q γ ((k : ℤ) - m) *
      tiltedPartition q γ k) (tiltedPartition q γ m) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let m := n + 1
  let W := tiltedPartition q γ
  let V (l : ℕ) := stepLaw q γ (Int.negSucc l)
  let a (k : ℕ) := splitFactor .largest m k * stepLaw q γ ((k : ℤ) - m) * W k
  let b (j : ℕ) := stepLaw q γ j * W (m + j)
  have he (l : ℕ) : V l = (2 * γ) * W l := by
    have hi : Int.negSucc l = -(l : ℤ) - 1 := by omega
    rw [show V l = stepLaw q γ (Int.negSucc l) from rfl, hi, stepLaw_neg_succ]
    rfl
  have hγ : 0 < 2 * γ := mul_pos zero_lt_two hq.2.2.1
  have ha (j : ℕ) : a (j + m) = b j := by
    have hidx : ((j + m : ℕ) : ℤ) - m = j := by omega
    have hcut : m ≤ 2 * (j + m) := by omega
    unfold a b
    rw [hidx, splitFactor, ite_eq_left hcut, one_mul, Nat.add_comm]
  have hb : Summable b := by
    have hw (j : ℕ) : W (m + j) ≤ W m := by
      exact partWfull_mul_pow_antitoneOn hq hm (hm.trans_le (Nat.le_add_right m j)) (Nat.le_add_right m j)
    exact Summable.of_nonneg_of_le (fun j => mul_nonneg (stepLaw_nat_nonneg q hq.2.2.1 j)
      (tiltedPartition_pos hq _).le) (fun j => mul_le_mul_of_nonneg_left (hw j)
      (stepLaw_nat_nonneg q hq.2.2.1 j)) ((stepLaw_nat_summable hq).mul_right (W m))
  have hs : Summable a := (summable_nat_add_iff m).mp (hb.congr (fun j => (ha j).symm))
  have hfin : (2 * γ) * (∑ k ∈ Finset.range m, a k) =
      (1 / 2) * ∑ k ∈ Finset.range m, V k * V (n - k) := by
    rw [Finset.mul_sum, ← sum_largest_symmetric n (fun k => V k * V (n - k))
      (fun k hk => by rw [show n - (n - k) = k by omega, mul_comm])]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ n := by have := Finset.mem_range.mp hk; dsimp [m] at this; omega
    have hidx : (k : ℤ) - m = Int.negSucc (n - k) := by dsimp [m]; omega
    unfold a
    rw [hidx, he k]
    change (2 * γ) * (splitFactor .largest m k * V (n - k) * W k) =
      splitFactor .largest (n + 1) k * (2 * γ * W k * V (n - k))
    ring
  have htail : (2 * γ) * (∑' j, b j) = ∑' j : ℕ, stepLaw q γ j * V (m + j) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    rw [he]
    unfold b
    ring
  have htotal : (∑' k, a k) = W m := by
    apply mul_left_cancel₀ hγ.ne'
    rw [← hs.sum_add_tsum_nat_add m]
    simp_rw [ha]
    rw [mul_add, hfin, htail, add_comm, ← he]
    exact stepLaw_disk_recurrence hq n
  change HasSum a (W m)
  exact htotal ▸ hs.hasSum

theorem perimeterAtom_largest_tsum {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (m : ℕ) :
    (∑' k : ℕ, perimeterAtom .largest q γ m k) = 1 := by
  by_cases hm : m = 0
  · subst m
    simp [perimeterAtom]
  have hh := largest_stepLaw_hasSum hq (Nat.pos_of_ne_zero hm)
  have hwm := tiltedPartition_pos hq m
  have he (k : ℕ) : perimeterAtom .largest q γ m k =
      ENNReal.ofReal ((splitFactor .largest m k * stepLaw q γ ((k : ℤ) - m) *
        tiltedPartition q γ k) / tiltedPartition q γ m) := by
    rw [perimeterAtom, ite_eq_right hm, perimeterWeight, perimeterWeight, mul_div_assoc]
  have hf (k : ℕ) : 0 ≤ splitFactor .largest m k := by unfold splitFactor; split_ifs <;> norm_num
  have hg (k : ℤ) : 0 ≤ stepLaw q γ k := by
    have := hq.2.2.1
    unfold stepLaw
    split <;> positivity
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k =>
    div_nonneg (mul_nonneg (mul_nonneg (hf _) (hg _)) (tiltedPartition_pos hq k).le)
      hwm.le) (hh.summable.div_const _), (hh.div_const _).tsum_eq, div_self hwm.ne',
    ENNReal.ofReal_one]

/-- Every translated perimeter row is normalized, for all three rules. -/
theorem shiftedPerimeterAtom_tsum {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : PerimeterRule) (n : ℕ+) :
    (∑' k : ℕ+, shiftedPerimeterAtom rule q γ n k) = 1 := by
  by_cases hr : rule = .largest
  · subst rule
    rw [← Equiv.pnatEquivNat.symm.tsum_eq]
    exact perimeterAtom_largest_tsum hq ((n : ℕ) - 1)
  · exact shiftedPerimeterAtom_doob_tsum hq hr n

/-- The normalized transition kernel on translated perimeter states. -/
noncomputable def perimeterKernel {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : PerimeterRule) (n : ℕ+) : PMF ℕ+ :=
  ⟨shiftedPerimeterAtom rule q γ n,
    ENNReal.summable.hasSum_iff.mpr (shiftedPerimeterAtom_tsum hq rule n)⟩

theorem perimeterKernel_apply {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : PerimeterRule) (n k : ℕ+) :
    perimeterKernel hq rule n k = shiftedPerimeterAtom rule q γ n k := rfl

theorem a3_perimeterKernel {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (rule : PerimeterRule) :
    SelfSimilarMarkovChains.A3 (perimeterKernel hq rule) (shiftedScale θ) :=
  a3_of_shiftedPerimeterAtom hq rule (perimeterKernel_apply hq rule)

theorem accessible_perimeterKernel {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {rule : PerimeterRule} (hr : rule ≠ .infinite) :
    SelfSimilarMarkovChains.Accessible (perimeterKernel hq rule) 1 :=
  accessible_of_shiftedPerimeterAtom hq hr (perimeterKernel_apply hq rule)

end GrowthFragmentationMartingales.P66
