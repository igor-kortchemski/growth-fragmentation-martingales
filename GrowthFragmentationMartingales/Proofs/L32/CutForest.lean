/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.CutObservations

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N6

/-- The restarted population rooted at a single cell, with fresh driver
array supplied for that cell's whole continuation. -/
@[expose] noncomputable def freshCutRoot (α : ℝ) (n : ℕ) (z : ℝ)
    (Q : DrivingArray) : PopulationPath :=
  cutRootFuture α n z (Q []) (fun j u => Q (u ++ [j]))

theorem measurable_freshCutRoot {A : Type*} [MeasurableSpace A] {z : A → ℝ}
    {Q : A → DrivingArray} (hz : Measurable z) (hQ : Measurable Q) (α : ℝ) (n : ℕ) :
    Measurable (fun a => freshCutRoot α n (z a) (Q a)) :=
  measurable_cutRootFuture hz (hQ.eval (a := []))
    (fun j => Measurable.of_eval fun u => hQ.eval (a := u ++ [j])) α n

/-- The full past paired with the next generation cutoff of the forest of
independent continuations. All old rows are expressed in prefix ranks. -/
theorem branchingPopulationFrom_cutRows {α x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    (t : ℝ≥0) (Y : DrivingArray) (R : Ulam → DrivingArray)
    (hf : jumpPowerSum (motherPath α x (Y [])) q ⊤ ≠ ⊤) (n : ℕ) :
    let d := Y []
    let f := motherPath α x d
    let g := cutPrefix (α := α) hx t d
    ((fun s : Iic t => enrichedPop α x (fun u => (Y u).1.1) (fun u => (Y u).2) s),
      truncateGenerations (n + 1) (branchingPopulationFrom α x
        (fun D u => (D u).1.1) (fun D u => (D u).2) (fun D u => (D u).1.1) (fun D u => (D u).2)
        t (Y, R))) =
      joinCutRows (negJumpTime g) (fun v => f v) (freshCutRoot α n (f t) (R []))
        (fun j =>
          let i := cutPrefixRank (α := α) hx t d j
          branchingCutRow α (cutRowSize g j) t (negJumpTime g j).toNNReal n
            ((fun u => Y (u ++ [i])), fun u => R (u ++ [i]))) := by
  classical
  let d := Y []
  let f := motherPath α x d
  let g := cutPrefix (α := α) hx t d
  apply Prod.ext
  · funext s
    exact (enrichedPop_eq_assemblePopulation α x Y s).trans
      (assemblePopulation_past_cutRows hx hq t d hf (fun j u => Y (u ++ [j])) n s)
  · funext s
    dsimp only
    rw [truncateGenerations_apply, branchingPopulationFrom_firstGeneration, Measure.restrict_add,
      Measure.restrict_sum _ (measurableSet_le measurable_snd measurable_const)]
    have hroot :
        (if 0 < f t then enrichedPop α (f t) (fun u => (R [] u).1.1) (fun u => (R [] u).2) s
          else 0).restrict {p | p.2 ≤ n + 1} = freshCutRoot α n (f t) (R []) s := by
      by_cases hlive : 0 < f t
      · rw [ite_eq_left hlive, freshCutRoot, cutRootFuture, ite_eq_left hlive,
          truncateGenerations_apply, enrichedPop_eq_assemblePopulation]
        rfl
      · rw [ite_eq_right hlive, freshCutRoot, cutRootFuture, ite_eq_right hlive,
          Measure.restrict_zero]
        rfl
    simp only [birthTime, initialSize, cell, zero_add]
    change _ = freshCutRoot α n (f t) (R []) s + _
    refine congrArg₂ (· + ·) hroot ?_
    let F (b : ℝ≥0∞) (z : ℝ) (j : ℕ) := (branchingCutRow α z t b.toNNReal n
      (fun u => Y (u ++ [j]), fun u => R (u ++ [j]))).2 s
    calc
      _ = Measure.sum (fun j => if negJumpTime f j ≤ (t : ℝ≥0∞) then
          F (negJumpTime f j) (negJumpSize f j) j else 0) := by
        apply Measure.sum_congr
        intro j
        change ((if negJumpTime f j ≤ (t : ℝ≥0∞) then _ else 0) : Measure (ℝ × ℕ)).restrict _ = _
        by_cases hj : negJumpTime f j ≤ (t : ℝ≥0∞)
        · rw [ite_eq_left hj, ite_eq_left hj, restrict_shiftGen]
          rfl
        · rw [ite_eq_right hj, ite_eq_right hj, Measure.restrict_zero]
      _ = _ := ?_
    rw [sum_cutPrefix hx hq t d hf F]
    apply Measure.sum_congr
    intro j
    by_cases hj : negJumpTime g j ≤ (t : ℝ≥0∞)
    · rw [ite_eq_left hj, ite_eq_left hj]
      dsimp only
      rw [cutRowSize_eq (ne_top_of_le_ne_top ENNReal.coe_ne_top hj)]
    · rw [ite_eq_right hj, ite_eq_right hj]

end GrowthFragmentationMartingales.N6
