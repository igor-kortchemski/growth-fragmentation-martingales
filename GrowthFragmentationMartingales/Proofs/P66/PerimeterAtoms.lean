/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.PartitionDifferences
public import GrowthFragmentationMartingales.Proofs.P66.UpwardTail
public import GrowthFragmentationMartingales.Proofs.Weights.Nondegenerate

@[expose] public section

open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P66

/-- The three distinguished-cycle rules of Proposition 6.6. -/
inductive PerimeterRule
  | infinite
  | largest
  | pointed
  deriving DecidableEq

/-- The weight which multiplies the common walk law for a distinguished cycle. -/
noncomputable def perimeterWeight (rule : PerimeterRule) (q : ℕ → ℝ≥0) (γ : ℝ) (m : ℕ) : ℝ :=
  match rule with
  | .infinite => hUp m
  | .largest => tiltedPartition q γ m
  | .pointed => hDown m

/-- The locally largest rule retains the larger child and counts an equal split
once. The common negative-step mass counts both orientations. -/
noncomputable def splitFactor (rule : PerimeterRule) (m k : ℕ) : ℝ :=
  match rule with
  | .largest => if m ≤ 2 * k then 1 else if m = 2 * k + 1 then 1 / 2 else 0
  | _ => 1

/-- Candidate transition masses on half-perimeters, with an absorbing row at zero. -/
noncomputable def perimeterAtom (rule : PerimeterRule) (q : ℕ → ℝ≥0) (γ : ℝ) (m k : ℕ) : ℝ≥0∞ :=
  if m = 0 then if k = 0 then 1 else 0
  else ENNReal.ofReal (splitFactor rule m k * stepLaw q γ ((k : ℤ) - m) *
    (perimeterWeight rule q γ k / perimeterWeight rule q γ m))

/-- The same candidate transition masses on the translated positive states. -/
noncomputable def shiftedPerimeterAtom (rule : PerimeterRule) (q : ℕ → ℝ≥0) (γ : ℝ)
    (n k : ℕ+) : ℝ≥0∞ :=
  perimeterAtom rule q γ ((n : ℕ) - 1) ((k : ℕ) - 1)

theorem tiltedPartition_pos {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (m : ℕ) : 0 < tiltedPartition q γ m := by
  by_cases hm : m = 0
  · simp [hm, tiltedPartition, partWfull]
  · have hm' := Nat.pos_of_ne_zero hm
    exact mul_pos (ENNReal.toReal_pos (N12.partWpos hq hm').ne' (N12.partWfinite hq hm').ne)
      (pow_pos hq.2.2.1 m)

private theorem perimeterWeight_up_bound {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : PerimeterRule) :
    ∃ C : ℝ, 0 < C ∧ ∀ m k : ℕ, 0 < m → m ≤ k →
      perimeterWeight rule q γ k / perimeterWeight rule q γ m ≤
        C * ((k : ℝ) / m) ^ (1 / 2 : ℝ) := by
  cases rule with
  | infinite =>
    obtain ⟨C, hC, h⟩ := hUp_ratio_bound
    exact ⟨C, hC, fun m k hm hmk => h k m (hm.trans_le hmk) hm⟩
  | largest =>
    refine ⟨1, zero_lt_one, fun m k hm hmk => ?_⟩
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hmk' : (m : ℝ) ≤ k := by exact_mod_cast hmk
    rw [one_mul]
    exact ((div_le_one (tiltedPartition_pos hq m)).mpr
      (partWfull_mul_pow_antitoneOn hq hm (hm.trans_le hmk) hmk)).trans
      (Real.one_le_rpow ((one_le_div hm').mpr hmk') (by norm_num))
  | pointed =>
    refine ⟨1, zero_lt_one, fun m k hm hmk => ?_⟩
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hmk' : (m : ℝ) ≤ k := by exact_mod_cast hmk
    rw [one_mul]
    exact ((div_le_one (N12.hDown_pos m)).mpr (hDown_antitone hmk)).trans
      (Real.one_le_rpow ((one_le_div hm').mpr hmk') (by norm_num))

/-- All three formulas satisfy the upward-atom bound needed for the
exponential test in (A3). -/
theorem shiftedPerimeterAtom_up_bound {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : PerimeterRule) :
    ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ+, 2 * (n : ℕ) < (k : ℕ) →
      shiftedPerimeterAtom rule q γ n k ≤ ENNReal.ofReal
        (C * ((k : ℝ) / n) ^ (1 / 2 : ℝ) * stepLaw q γ (((k : ℕ) - (n : ℕ) : ℕ) : ℤ)) := by
  obtain ⟨C, hC, hw⟩ := perimeterWeight_up_bound hq rule
  refine ⟨C * (2 : ℝ) ^ (1 / 2 : ℝ), by positivity, ?_⟩
  intro n k hk
  let m := (n : ℕ) - 1
  let j := (k : ℕ) - 1
  by_cases hm : m = 0
  · have hj : j ≠ 0 := by dsimp [j]; have := n.pos; omega
    simp [shiftedPerimeterAtom, perimeterAtom, ← show m = (n : ℕ) - 1 from rfl, hm,
      ← show j = (k : ℕ) - 1 from rfl, hj]
  have hm' : 0 < m := Nat.pos_of_ne_zero hm
  have hn := n.pos
  have hmk : m ≤ j := by dsimp [m, j]; omega
  have hf : splitFactor rule m j = 1 := by cases rule <;> simp [splitFactor, show m ≤ 2 * j by omega]
  have hjk : (j : ℤ) - m = (((k : ℕ) - (n : ℕ) : ℕ) : ℤ) := by
    dsimp [j, m]
    omega
  have hratio : ((j : ℝ) / m) ≤ 2 * ((k : ℝ) / n) := by
    have hmR : 0 < (m : ℝ) := by exact_mod_cast hm'
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hjkR : (j : ℝ) ≤ k := by exact_mod_cast Nat.sub_le (k : ℕ) 1
    have hmnR : (n : ℝ) ≤ 2 * (m : ℝ) := by
      exact_mod_cast (show (n : ℕ) ≤ 2 * m by dsimp [m] at *; omega)
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hmR hnR).mpr
    calc
      _ ≤ (k : ℝ) * n := mul_le_mul_of_nonneg_right hjkR hnR.le
      _ ≤ _ := by
        simpa only [mul_assoc, mul_comm, mul_left_comm] using
          mul_le_mul_of_nonneg_left hmnR (show 0 ≤ (k : ℝ) by positivity)
  change perimeterAtom rule q γ m j ≤ _
  rw [perimeterAtom, ite_eq_right hm, hf, one_mul, hjk]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm (stepLaw q γ _)]
  apply mul_le_mul_of_nonneg_right _ (stepLaw_nat_nonneg q hq.2.2.1 _)
  refine (hw m j hm' hmk).trans ?_
  rw [mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hratio (by norm_num)) hC.le

/-- A Markov row realization of the three candidate formulas satisfies (A3)
at the clock of the translated chain. -/
theorem a3_of_shiftedPerimeterAtom {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : PerimeterRule) {p : ℕ+ → PMF ℕ+}
    (hp : ∀ n k, p n k = shiftedPerimeterAtom rule q γ n k) :
    SelfSimilarMarkovChains.A3 p (shiftedScale θ) := by
  obtain ⟨C, hC, h⟩ := shiftedPerimeterAtom_up_bound hq rule
  apply a3_of_upward_atom_bound hq (fun n => shiftedScale_le_rpow
    (show 0 ≤ θ by have := hq.2.2.2.1; linarith) n.pos) hC.le
  intro n k hk
  rw [hp]
  exact h n k hk

/-- The two absorbed chains have a positive transition to the preceding
perimeter, including the final step to zero. -/
theorem shiftedPerimeterAtom_down_one_pos {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {rule : PerimeterRule} (hr : rule ≠ .infinite)
    {n k : ℕ+} (hk : (k : ℕ) + 1 = (n : ℕ)) :
    0 < shiftedPerimeterAtom rule q γ n k := by
  let m := (n : ℕ) - 1
  let j := (k : ℕ) - 1
  have hn := n.pos
  have hkpos := k.pos
  have hm : 0 < m := by dsimp [m]; omega
  have hj : j + 1 = m := by dsimp [j, m]; omega
  have hstep : stepLaw q γ ((j : ℤ) - m) = 2 * γ := by
    rw [show (j : ℤ) - m = -1 by omega]
    simpa [partWfull] using stepLaw_neg_succ q γ 0
  have hw (l : ℕ) : 0 < perimeterWeight rule q γ l := by
    cases rule with
    | infinite => exact (hr rfl).elim
    | largest => exact tiltedPartition_pos hq l
    | pointed => exact N12.hDown_pos l
  have hf : 0 < splitFactor rule m j := by
    cases rule with
    | infinite => simp [splitFactor]
    | pointed => simp [splitFactor]
    | largest =>
      by_cases hjz : j = 0
      · simp [splitFactor, hjz, ← hj]
      · simp [splitFactor, show m ≤ 2 * j by omega]
  change 0 < perimeterAtom rule q γ m j
  rw [perimeterAtom, ite_eq_right hm.ne', ENNReal.ofReal_pos, hstep]
  exact mul_pos (mul_pos hf (mul_pos zero_lt_two hq.2.2.1)) (div_pos (hw j) (hw m))

/-- The absorbing state is accessible in any Markov realization of the
largest or pointed formula. -/
theorem accessible_of_shiftedPerimeterAtom {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {rule : PerimeterRule} (hr : rule ≠ .infinite)
    {p : ℕ+ → PMF ℕ+} (hp : ∀ n k, p n k = shiftedPerimeterAtom rule q γ n k) :
    SelfSimilarMarkovChains.Accessible p 1 := by
  intro n
  let x (i : ℕ) : ℕ+ := ⟨max ((n : ℕ) - i) 1, zero_lt_one.trans_le (le_max_right _ _)⟩
  have hn := n.pos
  refine ⟨(n : ℕ) - 1, x, PNat.eq ?_, ?_, ?_⟩
  · change max ((n : ℕ) - 0) 1 = (n : ℕ)
    rw [Nat.sub_zero, max_eq_left hn]
  · change max ((n : ℕ) - ((n : ℕ) - 1)) 1 ≤ 1
    omega
  · intro i hi
    rw [hp]
    apply (shiftedPerimeterAtom_down_one_pos hq hr ?_).ne'
    change max ((n : ℕ) - (i + 1)) 1 + 1 = max ((n : ℕ) - i) 1
    omega

end GrowthFragmentationMartingales.P66
