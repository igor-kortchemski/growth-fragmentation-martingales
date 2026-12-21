/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.P63.GlueReconstruct
public import GrowthFragmentationMartingales.Proofs.P63.FiniteEvents
public import GrowthFragmentationMartingales.Proofs.P63.FrontierLinks
public import GrowthFragmentationMartingales.Proofs.P63.FiniteNormalization
public import GrowthFragmentationMartingales.Proofs.P63.PointedConditional
public import GrowthFragmentationMartingales.Proofs.P63.InfiniteNoHoles
public import GrowthFragmentationMartingales.Proofs.P63.SizeAsymptotic

public import GrowthFragmentationMartingales.Proofs.P63.InfiniteFixedFillings
public import GrowthFragmentationMartingales.Proofs.P63.InfiniteMixedFillings
public import GrowthFragmentationMartingales.Proofs.P63.InfiniteIndexed

/-!
# Proposition 6.3 (`prop:peelinggenerallaw`)

1. Prove the gluing bijection for the finite exploration fibre. For
   `e := A.explore m₀ n`, `L i := e.holes[i].length / 2` and
   `S := {m | e.Same (A.explore m n)}`, construct an equivalence with type
   `{x : allMapClasses ℓ // Quotient.out x.val ∈ S} ≃
     ((i : Fin e.holes.length) → allMapClasses (L i))`.
   The finite forward construction is in `P63.Frontier`, `P63.CutDarts`,
   `P63.CutPlanar`, and `P63.CutFilling`. Reachable frontiers consist of
   closed walks in the stored order with distinct darts and disjoint
   interiors. `P63.cutClass` cuts out a finite filling with the specified
   boundary order, and `P63.eq_cutClass` gives its uniqueness.
   `P63.weight_cutClasses` gives the product weight of the tuple.

   The inverse dart construction uses the same darts in two ways. For the
   face permutation they are the explored sides and the filling inner darts.
   For edge reversal they are the already glued sides and all filling darts,
   where each filling exterior dart labels the corresponding exposed side.
   `P63.GlueData.gluedMap` is connected and even-faced. The filling embeddings
   recover their prescribed maps. `P63.gluedCutIso` proves that gluing the
   original cut-outs recovers the ambient map. `P63.replay_image` proves the
   history transport through `A.next_eq`; `P63.GlueData.gluedBMap_realizes`
   applies it to the constructed rotation once its Euler identity holds.

   The induction in `P63.frontier_chain_of_reachable` checks the cyclic
   corner relation after each discovery or pairing. The glued vertex
   first return on filling darts is conjugate to the separate filling
   rotations. This gives `P63.GlueData.glued_vertex_count` and, with the
   corresponding face and edge counts, `P63.GlueData.glued_finitePlanar`.
   `P63.GlueData.gluedMatchIso` reconstructs any finite completion from its
   filling classes. Together with replay it yields `P63.fillingEquiv` and
   the product identity `P63.fillingEquiv_weight`.

2. The finite identity in `eq:peellaw1` is `P63.boltzmannLaw_explore`.
   Applying the same equivalence to tuples whose coordinates belong to
   the given events gives `P63.boltzmannLaw_explore_fillings_weight`.
   Normalizing the restricted sums gives `P63.boltzmannLaw_explore_fillings`,
   the unpointed conditional filling formula.
3. The cardinality formula `P63.fillingEquiv_vertex_count` and
   `P61.pointedTotal` give `P63.pointedBoltzmannLaw_explore`.
   `P63.GlueData.matchExteriorEquiv` identifies the vertices outside
   the internal set with the disjoint union of the filling vertices.
   `P63.GlueData.pointedFilling_iff_matchVertex` preserves the marked
   filling under this correspondence. Summing and normalizing gives
   `P63.pointedBoltzmannLaw_explore_fillings`.

4. The refinement `P63.sizedFillingEquiv` and the size strata
   `P63.fillingSizeStrataEquiv` give `P63.boltzmannSized_explore_convolution`.
   `P63.convolutionIndexEquiv` partitions the terms by their first largest
   coordinate. The uniform ratio bound and dominated convergence over the
   other sizes yield `P63.normalized_convolution_tendsto`.
   The explored-state event is local by `P63.exploreEvent_ball_invariant`.
   Passing through the countable ball partition gives
   `P63.infiniteBoltzmann_explore`, the identity in `eq:peellaw2`.

5. `P63.fixedFillingEvent_ball_invariant` proves locality when finite side
   fillings are prescribed. `P63.infiniteBoltzmann_fixedFillingEvent`
   computes their joint mass, and
   `P63.infiniteBoltzmann_markedFixedFillingEvent` adds the condition that
   the remaining hole is infinite. `P63.explore_cutGeometry` and
   `P63.CutGeometry.filling` construct the cut-out for completions with finite
   approximants, a full-measure set under the local laws.
   `P63.cutBall_agreeUpTo` transports its balls through ambient agreement.
   `P63.infiniteBoltzmann_mixedFillingEvent_cylinder` gives the joint law
   with fixed finite side fillings and a cylinder in the marked filling.
   `P63.infiniteBoltzmann_markedFilling_map` identifies the pushforward of
   the restricted measure as the fixed event's mass times the marked law.
   `P63.ae_sideSector_cover` exhausts the exploration event up to a null set.
   The sum over the countable disjoint classes of finite side fillings gives
   `P63.infiniteBoltzmann_explore_fillings` for all measurable filling tests.
-/

public section

namespace GrowthFragmentationMartingales

/-- Proposition 6.3 (`prop:peelinggenerallaw`). -/
theorem proposition6_3_proof : Proposition6_3 := by
  intro q c γ θ hq A ℓ n m hm hℓ hp
  let _ := hm
  exact ⟨P63.boltzmannLaw_explore A n ℓ q hp, P63.pointedBoltzmannLaw_explore hq A n ℓ hp,
    P63.boltzmannLaw_explore_fillings hq A n ℓ hp,
    P63.pointedBoltzmannLaw_explore_fillings hq A n ℓ hp, fun U hU =>
      ⟨P63.infiniteBoltzmann_explore hq A n ℓ hp (hU ℓ hℓ), fun B hB j =>
        P63.infiniteBoltzmann_explore_fillings A n j B hq ℓ hp U hU hℓ hB⟩⟩

end GrowthFragmentationMartingales
