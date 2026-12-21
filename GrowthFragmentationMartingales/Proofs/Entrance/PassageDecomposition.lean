/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.MarkedRestart

public section

open Filter Set
open scoped ENNReal NNReal
open PlanarMapsGrowthFragmentations.TailAtomless (futurePath)

namespace GrowthFragmentationMartingales.N17

/-- At or above the terminal height of a cycle, first passage is the cycle end
plus the first passage of the residual level by the restarted path. -/
theorem upperPassage_eq_add_future {y : Path} (hy : IsCadlag y)
    {a r : ℝ} (hfin : upperPassage a y < ⊤)
    (hr : y (upperPassage a y).toNNReal ≤ r) :
    let T := (upperPassage a y).toNNReal
    upperPassage r y = (T : ℝ≥0∞) + upperPassage (r - y T) (futurePath y T) := by
  dsimp only
  let T := (upperPassage a y).toNNReal
  have hT : (T : ℝ≥0∞) = upperPassage a y := ENNReal.coe_toNNReal hfin.ne
  have hpre : (T : ℝ≥0∞) ≤ upperPassage r y :=
    hT.trans_le (cycle_end_le_upperPassage hy hfin hr)
  change upperPassage r y = (T : ℝ≥0∞) + upperPassage (r - y T) (futurePath y T)
  conv_rhs => rw [upperPassage, ENNReal.add_iInf₂]
  apply le_antisymm
  · apply le_iInf₂
    intro s hs
    rw [← ENNReal.coe_add]
    apply upperPassage_le_of_lt
    change r - y T < y (T + s) - y T at hs
    linarith
  · unfold upperPassage
    apply le_iInf₂
    intro s hs
    have hTs : T ≤ s := ENNReal.coe_le_coe.mp (hpre.trans (upperPassage_le_of_lt hs))
    have hss : T + (s - T) = s := add_tsub_cancel_of_le hTs
    have hcross : r - y T < futurePath y T (s - T) := by
      change r - y T < y (T + (s - T)) - y T
      rw [hss]
      linarith
    refine iInf_le_of_le (s - T) (iInf_le_of_le hcross ?_)
    rw [← ENNReal.coe_add, hss]


/-- The overshoot at or above the terminal height equals the residual overshoot.
Equality at the terminal height is included, with residual level zero. -/
theorem overshoot_eq_future {y : Path} (hy : IsCadlag y) {a r : ℝ}
    (hfin : upperPassage a y < ⊤) (hrfin : upperPassage r y < ⊤)
    (hr : y (upperPassage a y).toNNReal ≤ r) :
    let T := (upperPassage a y).toNNReal
    let q := r - y T
    y (upperPassage r y).toNNReal - r =
      futurePath y T (upperPassage q (futurePath y T)).toNNReal - q := by
  dsimp only
  let T := (upperPassage a y).toNNReal
  let s := upperPassage (r - y T) (futurePath y T)
  have he : upperPassage r y = (T : ℝ≥0∞) + s := upperPassage_eq_add_future hy hfin hr
  have hs : s ≠ ⊤ := by
    intro ht
    rw [he, ht, add_top] at hrfin
    exact (lt_irrefl _) hrfin
  change y (upperPassage r y).toNNReal - r = futurePath y T s.toNNReal - (r - y T)
  rw [he, ENNReal.toNNReal_add ENNReal.coe_ne_top hs, ENNReal.toNNReal_coe]
  unfold futurePath
  ring

end GrowthFragmentationMartingales.N17
