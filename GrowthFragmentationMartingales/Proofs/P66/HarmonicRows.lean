/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.HarmonicConvolution
public import GrowthFragmentationMartingales.Proofs.P66.PerimeterAtoms

@[expose] public section

open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P66

noncomputable def columnCoefficient (q : ℕ → ℝ≥0) (γ : ℝ) {c θ : ℝ}
    (hq : IsWeightClass q c γ θ) (j : ℕ) : ℝ :=
  ((j : ℝ) + 1) * T68.offspringProb (P61.mobileOffspring q γ hq) (j + 1) / 2

noncomputable def binomialFactor (j : ℕ) : ℝ :=
  2 / ((2 * (j : ℝ) + 1) * hDown j)

theorem stepLaw_pos_eq_column {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (j : ℕ) :
    stepLaw q γ j = columnCoefficient q γ hq j * binomialFactor j := by
  unfold columnCoefficient binomialFactor T68.offspringProb
  rw [P61.mobileOffspring_apply, P61.mobileMass_toReal_succ q hq.2.2.1]
  simp only [stepLaw, Int.natCast_nonneg, ite_true, Int.toNat_natCast, zpow_neg, zpow_natCast]
  rw [← T68.hDown_succ j]
  have h := N12.hDown_pos (j + 1)
  have hj : 0 < (j : ℝ) + 1 := by positivity
  field_simp [h.ne', hj.ne']

theorem kernel_nonneg (l j : ℕ) : 0 ≤ T68.kernel l j := by
  rw [T68.kernel_eq]
  exact mul_nonneg (N12.hDown_pos _).le (div_nonneg (by positivity) (by positivity))

theorem kernel_le (l j : ℕ) : T68.kernel l j ≤ hDown l := by
  rw [T68.kernel_eq]
  apply mul_le_of_le_one_right (N12.hDown_pos _).le
  apply (div_le_one (by positivity)).mpr
  calc
    (j : ℝ) ≤ (l : ℝ) + j + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l]
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) l])

private theorem hUp_kernel_convolution (n j : ℕ) :
    (∑ l ∈ Finset.range (n + 1), T68.kernel l j * hUp (n - l)) =
      2 * hUp (n + 1) - binomialFactor j * hUp (n + 1 + j) := by
  have he (l : ℕ) (hl : l ∈ Finset.range (n + 1)) :
      T68.kernel l j * hUp (n - l) =
        (2 * ((n : ℝ) + 1)) * (T68.kernel l j * hDown (n - l)) -
          2 * (((l : ℝ) + 1) * T68.kernel l j * hDown (n - l)) := by
    have hl' : l ≤ n := by have := Finset.mem_range.mp hl; omega
    rw [P61.hUp_eq_two_mul_hDown, Nat.cast_sub hl']
    ring
  rw [Finset.sum_congr rfl he, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hDown_kernel_convolution, hDown_kernel_weighted_convolution,
    P61.hUp_eq_two_mul_hDown (n + 1), P61.hUp_eq_two_mul_hDown (n + 1 + j)]
  simp only [binomialFactor, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
  ring_nf

/-- A column identity for the negative part of the walk yields the full
harmonic equation after summing the offspring mixture. -/
private theorem hasSum_of_harmonic_columns {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (n : ℕ)
    (hcol : ∀ j : ℕ, (∑ l ∈ Finset.range (n + 1), T68.kernel l j * w (n - l)) =
      2 * w (n + 1) - binomialFactor j * w (n + 1 + j)) :
    HasSum (fun k : ℕ => stepLaw q γ ((k : ℤ) - (n + 1)) * w k) (w (n + 1)) := by
  let a := columnCoefficient q γ hq
  let μ := P61.mobileOffspring q γ hq
  have ha : HasSum a (1 / 2) := (T68.mean_succ μ (P61.mobileOffspring_critical hq)).div_const _
  have ha0 (j : ℕ) : 0 ≤ a j := by unfold a columnCoefficient T68.offspringProb; positivity
  have hβ (j : ℕ) : 0 ≤ binomialFactor j :=
    div_nonneg (by norm_num) (mul_nonneg (by positivity) (N12.hDown_pos j).le)
  let p (j : ℕ) := a j * (binomialFactor j * w (n + 1 + j))
  have hp : Summable p := by
    apply Summable.of_nonneg_of_le (fun j => mul_nonneg (ha0 j) (mul_nonneg (hβ j) (hw _))) _
      (ha.summable.mul_right (2 * w (n + 1)))
    intro j
    apply mul_le_mul_of_nonneg_left _ (ha0 j)
    have h := Finset.sum_nonneg (s := Finset.range (n + 1))
      (fun l _ => mul_nonneg (kernel_nonneg l j) (hw (n - l)))
    rw [hcol] at h
    linarith
  let v (k : ℕ) := stepLaw q γ ((k : ℤ) - (n + 1)) * w k
  have hp_eq (j : ℕ) : v (j + (n + 1)) = p j := by
    have hidx : ((j + (n + 1) : ℕ) : ℤ) - (n + 1) = j := by omega
    unfold v p
    rw [hidx, stepLaw_pos_eq_column hq, Nat.add_comm j]
    ring
  have hv : Summable v := (summable_nat_add_iff (n + 1)).mp (hp.congr fun j => (hp_eq j).symm)
  have hfinite :
      (∑ k ∈ Finset.range (n + 1), v k) =
        (∑' j : ℕ, a j * (∑ l ∈ Finset.range (n + 1), T68.kernel l j * w (n - l))) := by
    have hrow (l : ℕ) :
        Summable (fun j => a j * T68.kernel l j * w (n - l)) := by
      apply Summable.of_nonneg_of_le
        (fun j => mul_nonneg (mul_nonneg (ha0 j) (kernel_nonneg l j)) (hw _)) _
        ((ha.summable.mul_right (hDown l)).mul_right (w (n - l)))
      intro j
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (kernel_le l j) (ha0 j)) (hw _)
    calc
      _ = ∑ l ∈ Finset.range (n + 1), v (n - l) := by
        simpa only [Nat.add_sub_cancel] using (Finset.sum_range_reflect v (n + 1)).symm
      _ = ∑ l ∈ Finset.range (n + 1), ∑' j, a j * T68.kernel l j * w (n - l) := by
        apply Finset.sum_congr rfl
        intro l hl
        have hl' : l ≤ n := by have := Finset.mem_range.mp hl; omega
        have hi : ((n - l : ℕ) : ℤ) - (n + 1) = Int.negSucc l := by omega
        unfold v
        rw [hi, T68.negative_eq_kernel hq l, tsum_mul_right]
        rfl
      _ = ∑' j, ∑ l ∈ Finset.range (n + 1), a j * T68.kernel l j * w (n - l) :=
        (Summable.tsum_finsetSum (fun l _ => hrow l)).symm
      _ = _ := by
        apply tsum_congr
        intro j
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        ring
  have htotal : (∑' k, v k) = w (n + 1) := by
    rw [← hv.sum_add_tsum_nat_add (n + 1), hfinite]
    simp_rw [hcol, hp_eq, mul_sub]
    change (∑' j, (a j * (2 * w (n + 1)) - p j)) + (∑' j, p j) = _
    rw [Summable.tsum_sub (ha.summable.mul_right _) hp, tsum_mul_right, ha.tsum_eq]
    ring
  exact htotal ▸ hv.hasSum

/-- Exact harmonic equation for the pointed perimeter, including the
transition to the absorbing state. -/
theorem hDown_stepLaw_hasSum {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {m : ℕ} (hm : 0 < m) :
    HasSum (fun k : ℕ => stepLaw q γ ((k : ℤ) - m) * hDown k) (hDown m) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  apply hasSum_of_harmonic_columns hq hDown (fun k => (N12.hDown_pos k).le)
  intro j
  rw [hDown_kernel_convolution, show n + 1 + j = n + j + 1 by omega, binomialFactor]
  ring

/-- Exact harmonic equation for the infinite perimeter. -/
theorem hUp_stepLaw_hasSum {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {m : ℕ} (hm : 0 < m) :
    HasSum (fun k : ℕ => stepLaw q γ ((k : ℤ) - m) * hUp k) (hUp m) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact hasSum_of_harmonic_columns hq hUp (fun k => by rw [P61.hUp_eq_two_mul_hDown]; positivity [N12.hDown_pos k]) n
    (hUp_kernel_convolution n)

/-- The two Doob-transform rows are probability masses at every perimeter. -/
theorem perimeterAtom_doob_tsum {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {rule : PerimeterRule} (hr : rule ≠ .largest) (m : ℕ) :
    (∑' k : ℕ, perimeterAtom rule q γ m k) = 1 := by
  by_cases hm : m = 0
  · subst m
    simp [perimeterAtom]
  have hm' : 0 < m := Nat.pos_of_ne_zero hm
  let w := perimeterWeight rule q γ
  have hw (k : ℕ) : 0 ≤ w k := by
    cases rule with
    | largest => exact (hr rfl).elim
    | pointed => exact (N12.hDown_pos k).le
    | infinite => unfold w perimeterWeight hUp; exact Finset.sum_nonneg fun l _ => (N12.hDown_pos l).le
  have hwm : 0 < w m := by
    cases rule with
    | largest => exact (hr rfl).elim
    | pointed => exact N12.hDown_pos m
    | infinite =>
      change 0 < hUp m
      rw [P61.hUp_eq_two_mul_hDown]
      exact mul_pos (mul_pos zero_lt_two (by exact_mod_cast hm')) (N12.hDown_pos m)
  have hh : HasSum (fun k : ℕ => stepLaw q γ ((k : ℤ) - m) * w k) (w m) := by
    cases rule with
    | largest => exact (hr rfl).elim
    | pointed => exact hDown_stepLaw_hasSum hq hm'
    | infinite => exact hUp_stepLaw_hasSum hq hm'
  have hs : ∀ k : ℤ, 0 ≤ stepLaw q γ k := by
    intro k
    have := hq.2.2.1
    unfold stepLaw
    split <;> positivity
  have hf (k : ℕ) : splitFactor rule m k = 1 := by cases rule <;> simp_all [splitFactor]
  have he (k : ℕ) : perimeterAtom rule q γ m k =
      ENNReal.ofReal ((stepLaw q γ ((k : ℤ) - m) * w k) / w m) := by
    rw [perimeterAtom, ite_eq_right hm, hf, one_mul, mul_div_assoc]
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k =>
    div_nonneg (mul_nonneg (hs _) (hw k)) hwm.le) (hh.summable.div_const _), (hh.div_const _).tsum_eq,
    div_self hwm.ne', ENNReal.ofReal_one]

/-- Row normalization is preserved by adding one to the perimeter. -/
theorem shiftedPerimeterAtom_doob_tsum {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {rule : PerimeterRule} (hr : rule ≠ .largest) (n : ℕ+) :
    (∑' k : ℕ+, shiftedPerimeterAtom rule q γ n k) = 1 := by
  rw [← Equiv.pnatEquivNat.symm.tsum_eq]
  exact perimeterAtom_doob_tsum hq hr ((n : ℕ) - 1)

/-- The normalized Doob-transform kernel on the translated perimeter states. -/
noncomputable def perimeterDoobKernel {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (rule : PerimeterRule) (hr : rule ≠ .largest) (n : ℕ+) : PMF ℕ+ :=
  ⟨shiftedPerimeterAtom rule q γ n,
    ENNReal.summable.hasSum_iff.mpr (shiftedPerimeterAtom_doob_tsum hq hr n)⟩

theorem perimeterDoobKernel_apply {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {rule : PerimeterRule} (hr : rule ≠ .largest) (n k : ℕ+) :
    perimeterDoobKernel hq rule hr n k = shiftedPerimeterAtom rule q γ n k := rfl

theorem a3_perimeterDoobKernel {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {rule : PerimeterRule} (hr : rule ≠ .largest) :
    SelfSimilarMarkovChains.A3 (perimeterDoobKernel hq rule hr) (shiftedScale θ) :=
  a3_of_shiftedPerimeterAtom hq rule (perimeterDoobKernel_apply hq hr)

theorem accessible_perimeterDoobKernel_pointed {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) :
    SelfSimilarMarkovChains.Accessible (perimeterDoobKernel hq .pointed (by decide)) 1 :=
  accessible_of_shiftedPerimeterAtom hq (by decide) (perimeterDoobKernel_apply hq (by decide))

end GrowthFragmentationMartingales.P66
