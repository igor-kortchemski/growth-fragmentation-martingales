/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.PassageDecomposition

public section

open scoped ENNReal NNReal
open PlanarMapsGrowthFragmentations.TailAtomless (futurePath)

namespace GrowthFragmentationMartingales.N17

/-- Raising the barrier delays first passage. -/
theorem upperPassage_mono (y : Path) : Monotone (fun a => upperPassage a y) := by
  intro a b hab
  unfold upperPassage
  exact le_iInf₂ fun t ht => iInf_le_of_le t (iInf_le _ (hab.trans_lt ht))

/-- The extra driver time to cross a layer of width `d` is bounded by the
restarted driver's passage of `d`. An overshoot may cross the whole layer. -/
theorem upperPassage_layer_le {y : Path} (hy : IsCadlag y)
    {a b d : ℝ} (hd : b - a ≤ d) (hfin : upperPassage a y < ⊤) :
    upperPassage b y ≤ upperPassage a y + upperPassage d
      (futurePath y (upperPassage a y).toNNReal) := by
  by_cases hh : y (upperPassage a y).toNNReal ≤ b
  · rw [upperPassage_eq_add_future hy hfin hh, ENNReal.coe_toNNReal hfin.ne]
    gcongr
    exact upperPassage_mono _ ((sub_le_sub_left (level_le_at_upperPassage hy hfin) b).trans hd)
  · exact (upperPassage_le_cycle_end hfin (lt_of_not_ge hh)).trans le_self_add

end GrowthFragmentationMartingales.N17
