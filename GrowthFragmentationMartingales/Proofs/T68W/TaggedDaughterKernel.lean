/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.TaggedDaughterTransition
public import GrowthFragmentationMartingales.Proofs.P66.InfiniteStepBound
public import GrowthFragmentationMartingales.Proofs.P66.PointedStepBound

public section

open MeasureTheory Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

open T68 P66

/-- The transition bound inside the marked pre-peel cylinder, with the
index counted from the birth of the infinite daughter. -/
theorem measure_infinite_daughter_prefix_cylinder_le
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) {ℓ : ℕ} (hℓ : 0 < ℓ) {μ : Measure BMap}
    (hμ : IsInfiniteBoltzmann q ℓ μ) (a : InfiniteWatchIndex A ℓ) {u : BMap}
    (hu : u ∈ a.cylinder) (hgood : InfiniteWatchGood A ℓ u)
    {birth i y : ℕ}
    (hcount : (infiniteFrontierMark A hgood.approx hgood.frontier a.1).peels a.1 =
      (infiniteFrontierMark A hgood.approx hgood.frontier a.1).peels birth + i)
    (hhit : ∃ d ∈ (infiniteFrontierMark A hgood.approx hgood.frontier a.1).hole a.1,
      A.next u (A.explore u a.1) = some d) :
    let k := (infiniteFrontierMark A hgood.approx hgood.frontier a.1).peels birth + i
    μ (a.goodCylinder ∩ {v | A.perimInf v (k+1) = y}) ≤
      μ a.goodCylinder * perimeterAtom .infinite q γ (A.perimInf u k) y :=
  infinite_cylinder_step_le hq A hℓ hμ a _ y u hu ⟨hgood,hcount,hhit⟩

/-- The exact positive transition mass in the pointed pre-peel cylinder,
at the given own-peel index since the pointed daughter's birth. -/
theorem measure_pointed_daughter_prefix_cylinder_pos_eq
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive) {ℓ : ℕ}
    (a : PointedWatchIndex A ℓ) {u : PMap} [Finite u.map.Dart] (hu : u ∈ a.cylinder)
    (T : FrontierMark A u.map (fun d => u.pt ∈ fillingVertices d) a.1)
    {birth i y : ℕ} (hy : 0 < y)
    (hcount : T.peels a.1 = T.peels birth + i)
    (hhit : ∃ d ∈ T.hole a.1, A.next u.map (A.explore u.map a.1) = some d) :
    let k := T.peels birth + i
    pointedBoltzmannLaw q ℓ (a.finiteCylinder ∩ {v | A.perimPointed v (k+1) = y}) =
      pointedBoltzmannLaw q ℓ a.finiteCylinder *
        perimeterAtom .pointed q γ (A.perimPointed u k) y := by
  obtain ⟨d,hd,hn⟩ := hhit
  obtain ⟨r,hr,hseq,hfirst⟩ := T.distSeq_at le_rfl
  change A.distSeq u.map (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt)
    (T.peels a.1) = (r,some (T.hole a.1)) at hseq
  rw [hcount] at hseq
  exact pointed_cylinder_step_eq hq A hA a u hu
    ⟨r,T.hole a.1,d,T.mem _ le_rfl,T.marked _ le_rfl,hseq,hr,hn,hd,hfirst⟩ hy

end GrowthFragmentationMartingales.T68W
