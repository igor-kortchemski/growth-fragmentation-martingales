/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.RestartTree
public import GrowthFragmentationMartingales.Proofs.T68.RestartLaw

public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68R

variable (A : EdgePeelingAlgorithm) {m : BMap} (n : ℕ)


/-- At each unmarked slot, read the nested test from the ordinary
restart tree prescribed for that slot. -/
noncomputable def ordinarySideTests (j : Fin (A.explore m n).holes.length)
    (side : ∀ i : Fin (A.explore m n).holes.length, i ≠ j → OrdinaryRestartTree ((A.explore m n).holes[i].length / 2))
    (B : Set BMap) (i : ℕ) : Set BMap :=
  if hi : i < (A.explore m n).holes.length then
    if hj : (⟨i, hi⟩ : Fin (A.explore m n).holes.length) ≠ j then (side ⟨i, hi⟩ hj).event else B
  else univ

theorem measurableSet_ordinarySideTests (j : Fin (A.explore m n).holes.length)
    (side : ∀ i : Fin (A.explore m n).holes.length, i ≠ j → OrdinaryRestartTree ((A.explore m n).holes[i].length / 2))
    {B : Set BMap} (hB : MeasurableSet B) (i : ℕ) :
    MeasurableSet (ordinarySideTests A n j side B i) := by
  unfold ordinarySideTests
  split
  · split
    · exact OrdinaryRestartTree.measurableSet_event _
    · exact hB
  · exact MeasurableSet.univ

/-- At the marked split for an infinite map, all ordinary side
subtrees factor from the test on the infinite continuation. -/
theorem measure_infinite_restart_side_trees
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    [Finite m.Dart] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hp : m.perimeter = 2 * ℓ) (j : Fin (A.explore m n).holes.length)
    (U : ℕ → Measure BMap) (hU : ∀ k ≥ 1, IsInfiniteBoltzmann q k (U k))
    (side : ∀ i : Fin (A.explore m n).holes.length, i ≠ j → OrdinaryRestartTree ((A.explore m n).holes[i].length / 2))
    {B : Set BMap} (hB : MeasurableSet B) :
    U ℓ (IndexedFillingEvent (m := m) A n j (ordinarySideTests A n j side B)) =
      U ℓ {u | (A.explore m n).Same (A.explore u n)} *
        ENNReal.ofReal (fUp q γ ((A.explore m n).holes[j].length / 2) /
          ∑ i : Fin (A.explore m n).holes.length, fUp q γ ((A.explore m n).holes[i].length / 2)) *
        ∏ i : Fin (A.explore m n).holes.length, if hi : i ≠ j then (side i hi).mass q
          else U ((A.explore m n).holes[j].length / 2) B := by
  rw [infiniteBoltzmann_explore_fillings A n j _ hq ℓ hp U hU hℓ
    (measurableSet_ordinarySideTests A n j side hB)]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i = j
  · subst i
    simp [ordinarySideTests, j.isLt]
  · simpa [ordinarySideTests, i.isLt, hi] using (side i hi).measure_event hq

/-- At the marked split for a pointed map, all ordinary side
subtrees factor from an invariant test on the pointed continuation. -/
theorem measure_pointed_restart_side_trees
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    [Finite m.Dart] {ℓ : ℕ} (hp : m.perimeter = 2 * ℓ) (j : Fin (A.explore m n).holes.length)
    (side : ∀ i : Fin (A.explore m n).holes.length, i ≠ j → OrdinaryRestartTree ((A.explore m n).holes[i].length / 2))
    {B : Set PMap} (hB : PMap.IsIsoInvariant B) :
    pointedBoltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u.map n) ∧
        PointedInHole A n j B u ∧
        HolesFilledIn (A.explore u.map n) (ordinarySideTests A n j side univ) {j.val}} =
      pointedBoltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u.map n) ∧
        u.pt ∉ internalVertexSet (A.explore u.map n)} *
        ENNReal.ofReal (fDown q γ ((A.explore m n).holes[j].length / 2) /
          ∑ i : Fin (A.explore m n).holes.length, fDown q γ ((A.explore m n).holes[i].length / 2)) *
        pointedBoltzmannLaw q ((A.explore m n).holes[j].length / 2) B *
        ∏ i : Fin (A.explore m n).holes.length, if hi : i ≠ j then (side i hi).mass q else 1 := by
  rw [pointedBoltzmannLaw_explore_fillings hq A n ℓ hp _
    (measurableSet_ordinarySideTests A n j side MeasurableSet.univ) B hB j]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i = j
  · subst i
    simp
  · simpa [ordinarySideTests, i.isLt, hi] using (side i hi).measure_event hq

end GrowthFragmentationMartingales.T68R
