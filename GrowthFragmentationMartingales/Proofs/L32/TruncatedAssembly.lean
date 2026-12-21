/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.GenerationLimit
public import GrowthFragmentationMartingales.Proofs.L32.PopulationAssembly
public import GrowthFragmentationMartingales.Proofs.L32.BranchingDecomposition

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N6

/-- A generation shift takes truncation through `n` to truncation through
`n + m`. -/
theorem restrict_shiftGen (n m : ℕ) (M : Measure (ℝ × ℕ)) :
    (M.map (shiftGen m)).restrict {p | p.2 ≤ n + m} =
      (M.restrict {p | p.2 ≤ n}).map (shiftGen m) := by
  ext S hS
  have hm := measurable_shiftGen m
  have htarget : MeasurableSet {p : ℝ × ℕ | p.2 ≤ n + m} :=
    measurableSet_le measurable_snd measurable_const
  rw [Measure.restrict_apply hS, Measure.map_apply hm (hS.inter htarget),
    Measure.map_apply hm hS, Measure.restrict_apply (hm hS)]
  congr 1
  ext p
  simp [shiftGen]

/-- At the next cutoff, each daughter contributes through the previous cutoff
in her own generation numbering. -/
theorem truncateGenerations_succ_assemblePopulation (n : ℕ) (α : ℝ)
    (b : ℕ → ℝ≥0∞) (z : ℕ → ℝ) (D : ℕ → DrivingArray) (r : Path) (s : ℝ≥0) :
    truncateGenerations (n + 1) (fun u => assemblePopulation α b z D (r u) u) s =
      rootAtom (r s) +
        Measure.sum fun j : ℕ =>
          open Classical in
          if b j ≤ (s : ℝ≥0∞) then
            (truncateGenerations n (enrichedPop α (z j) (fun u => (D j u).1.1) (fun u => (D j u).2))
              (s - (b j).toNNReal)).map (shiftGen 1)
          else 0 := by
  classical
  have hn : MeasurableSet {p : ℝ × ℕ | p.2 ≤ n + 1} :=
    measurableSet_le measurable_snd measurable_const
  rw [truncateGenerations_apply, assemblePopulation, Measure.restrict_add, Measure.restrict_sum _ hn]
  have hr : (rootAtom (r s)).restrict {p | p.2 ≤ n + 1} = rootAtom (r s) := by
    rw [rootAtom]
    split_ifs
    · simp [restrict_dirac' hn]
    · exact Measure.restrict_zero _
  rw [hr]
  congr 1
  apply Measure.sum_congr
  intro j
  rw [daughterContribution]
  split_ifs
  · rw [restrict_shiftGen, truncateGenerations_apply]
  · exact Measure.restrict_zero _

end GrowthFragmentationMartingales.N6
