/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.PopulationLaw
public import GrowthFragmentationMartingales.Proofs.L32.FirstGeneration

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N6

private theorem map_shiftGen_add (m n : ℕ) (M : Measure (ℝ × ℕ)) :
    (M.map (shiftGen m)).map (shiftGen n) = M.map (shiftGen (m + n)) := by
  rw [Measure.map_map (measurable_shiftGen n) (measurable_shiftGen m)]
  congr 1
  funext p
  simp [shiftGen, Nat.add_assoc]

/-- The restarted forest with the original carriers and the fresh driving
carriers supplied independently. A restriction to an original subtree then
leaves the fresh copies at their own root addresses. -/
@[expose] noncomputable def branchingPopulationFrom {Ω Ω' : Type*} (α x : ℝ)
    (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞)
    (ξ' : Ω' → Ulam → Path) (ζ' : Ω' → Ulam → ℝ≥0∞)
    (t : ℝ≥0) (p : Ω × (Ulam → Ω')) (s : ℝ≥0) : Measure (ℝ × ℕ) :=
  Measure.sum fun v : Ulam =>
    open Classical in
    if 0 < cellAt α x (ξ p.1) (ζ p.1) v t then
      (enrichedPop α (cellAt α x (ξ p.1) (ζ p.1) v t)
        (ξ' (p.2 v)) (ζ' (p.2 v)) s).map (shiftGen v.length)
    else 0

theorem branchingPopulation_eq_branchingPopulationFrom {Ω : Type*} (α x : ℝ)
    (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞) (t : ℝ≥0) :
    branchingPopulation α x ξ ζ t = branchingPopulationFrom α x ξ ζ ξ ζ t := rfl

/-- The restarted forest splits into the root continuation and the restarted
forests below daughters already born at the cut. In each daughter subtree the
cut is measured in its own age and the generations are shifted by one. -/
theorem branchingPopulationFrom_firstGeneration {Ω Ω' : Type*} (α x : ℝ)
    (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞)
    (ξ' : Ω' → Ulam → Path) (ζ' : Ω' → Ulam → ℝ≥0∞) (t : ℝ≥0) (p : Ω × (Ulam → Ω'))
    (s : ℝ≥0) :
    let f := cellProcess α x (ξ p.1 []) (ζ p.1 [])
    branchingPopulationFrom α x ξ ζ ξ' ζ' t p s =
      (open Classical in
        if 0 < f t then enrichedPop α (f t) (ξ' (p.2 [])) (ζ' (p.2 [])) s else 0) +
      Measure.sum fun j : ℕ =>
        let b := birthTime α x (ξ p.1) (ζ p.1) [j]
        let z := initialSize α x (ξ p.1) (ζ p.1) [j]
        open Classical in
        if b ≤ (t : ℝ≥0∞) then
          (branchingPopulationFrom α z (fun w u => ξ w (u ++ [j])) (fun w u => ζ w (u ++ [j])) ξ' ζ'
            (t - b.toNNReal) (p.1, fun u => p.2 (u ++ [j])) s).map (shiftGen 1)
        else 0 := by
  classical
  dsimp only
  rw [branchingPopulationFrom, sum_daughters]
  have hf : cellAt α x (ξ p.1) (ζ p.1) [] t = cellProcess α x (ξ p.1 []) (ζ p.1 []) t := by
    simp [cellAt, birthTime, cell]
  have hzero : shiftGen 0 = id := by funext p; simp [shiftGen]
  simp only [hf, List.length_nil, hzero, Measure.map_id]
  congr 1
  apply Measure.sum_congr
  intro j
  let b := birthTime α x (ξ p.1) (ζ p.1) [j]
  by_cases hb : b ≤ (t : ℝ≥0∞)
  · rw [ite_eq_left hb, branchingPopulationFrom, Measure.map_sum]
    · ext S hS
      rw [Measure.sum_apply _ hS, Measure.sum_apply _ hS]
      apply tsum_congr
      intro u
      have hbfin : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hb
      have hbt : b.toNNReal ≤ t := by
        rwa [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hbfin]
      have ht' : (birthTime α x (ξ p.1) (ζ p.1) [j]).toNNReal + (t - b.toNNReal) = t :=
        add_tsub_cancel_of_le hbt
      have he := cellAt_subtree α x (ξ p.1) (ζ p.1) [j] u hbfin (t - b.toNNReal)
      rw [ht'] at he
      simp only [he, List.length_append, List.length_singleton]
      split_ifs
      · rw [map_shiftGen_add]
      · simp
    · exact (measurable_shiftGen 1).aemeasurable
  · rw [ite_eq_right hb]
    apply Measure.sum_eq_zero.mpr
    intro u
    have hu : ¬ birthTime α x (ξ p.1) (ζ p.1) (u ++ [j]) ≤ (t : ℝ≥0∞) := by
      rw [birthTime_subtree]
      exact fun he => hb (le_self_add.trans he)
    simp [cellAt, hu]

end GrowthFragmentationMartingales.N6
