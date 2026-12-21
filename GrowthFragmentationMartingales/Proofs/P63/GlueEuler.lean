/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.GlueVertexCounts
public import GrowthFragmentationMartingales.Proofs.P63.GlueReconstruct
public import PercolationLooptrees.Proofs.Shared.Cap

@[expose] public section

open Set Function BGW.RandomMaps PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles PercolationLooptrees PercolationLooptrees.Proofs.SubmapPlanar
open scoped Classical

namespace GrowthFragmentationMartingales.P63

variable {m : BMap} {e : WithHoles m.toRootedMap} [Finite m.Dart]

namespace GlueData

variable (U : GlueData e) (h : Frontier e) [∀ i, Finite (U.filling i).Dart]

omit [Finite m.Dart] in
private theorem inner_face_count (i : Fin e.holes.length) :
    Nat.card (OrbitClass (U.innerFace i)) + 1 = Nat.card (U.filling i).Face := by
  let V := U.filling i
  let s : Set V.Dart := {d | V.leftFace d ≠ V.externalFace}
  have hs : ∀ d, V.face d ∈ s ↔ d ∈ s := by
    intro d
    change V.leftFace (V.face d) ≠ V.externalFace ↔ V.leftFace d ≠ V.externalFace
    rw [PeelingD2.leftFace_face]
  have hmeet : meetSet V.face s = ({V.externalFace} : Set V.Face)ᶜ := by
    ext f
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact hd
    · intro hf
      have he : V.leftFace f.out = f := Quotient.out_eq f
      exact ⟨f.out, by change V.leftFace f.out ≠ V.externalFace; rw [he]; exact hf, he⟩
  have HC := card_orbitClass_frPerm V.face s
  rw [frPerm_eq_subtypePerm _ _ hs, hmeet] at HC
  change Nat.card (OrbitClass (U.innerFace i)) = _ at HC
  rw [HC]
  change ({V.externalFace}ᶜ : Set V.Face).ncard + 1 = Nat.card V.Face
  let : Finite V.Face := inferInstanceAs (Finite (Quotient _))
  simpa only [ncard_singleton] using ncard_compl_add_ncard ({V.externalFace} : Set V.Face)

/-- Gluing keeps every exposed face and every nonexternal filling face. -/
theorem glued_face_count :
    Nat.card (U.gluedMap h).Face =
      Nat.card (OrbitClass (exposedFace (e := e))) +
        ∑ i, Nat.card (OrbitClass (U.innerFace i)) := by
  change Nat.card (OrbitClass (U.gluedMap h).face) = _
  rw [U.gluedMap_face h]
  change Nat.card (OrbitClass (Equiv.Perm.sumCongr (exposedFace (e := e))
    (Equiv.sigmaCongrRight U.innerFace))) = _
  rw [PercolationLooptrees.Proofs.Cap.card_orbit_sumCongr, card_orbit_sigma]

/-- Gluing keeps already paired exposed edges and all edges of each filling. -/
theorem glued_edge_count_twice :
    2 * Nat.card (U.gluedMap h).Edge =
      Nat.card {d : m.Dart // IsGlued e d} + 2 * ∑ i, Nat.card (U.filling i).Edge := by
  rw [← card_dart (U.gluedMap h)]
  change Nat.card U.Dart = _
  rw [← Nat.card_congr (U.dartEquiv h), Nat.card_sum, Nat.card_sigma, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact card_dart (U.filling i).toRootedMap

private theorem vertex_add_face_count
    (hl : ∀ c ∈ e.holes, Cycle.Chain (FrontierLink e) c) :
    Nat.card (U.gluedMap h).Vertex + Nat.card (U.gluedMap h).Face =
      internalVertices e + Nat.card (OrbitClass (exposedFace (e := e))) +
        e.holes.length + ∑ i, Nat.card (U.filling i).Edge := by
  have hlocal (i : Fin e.holes.length) :=
    (Counting.finitePlanar_of_isPlanar (U.filling i).planar).2
  have hsum : (∑ i, Nat.card (U.filling i).Vertex) +
      (∑ i, Nat.card (OrbitClass (U.innerFace i))) =
        (∑ i, Nat.card (U.filling i).Edge) + e.holes.length := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ i, (Nat.card (U.filling i).Edge + 1) := by
        apply Finset.sum_congr rfl
        intro i _
        have hf := U.inner_face_count i
        have hg := hlocal i
        omega
      _ = _ := by simp [Finset.sum_add_distrib]
  rw [U.glued_vertex_count h hl, U.glued_face_count h]
  omega

/-- The Euler identity is independent of the choices of fillings. For the
reference cut-outs it holds by the rooted-map round trip. -/
theorem glued_finitePlanar_of_chain
    (hl : ∀ c ∈ e.holes, Cycle.Chain (FrontierLink e) c) :
    (U.gluedMap h).IsFinitePlanar := by
  refine ⟨inferInstance, ?_⟩
  have hve := U.vertex_add_face_count h hl
  have hE := U.glued_edge_count_twice h
  have hre := (cutGlueData h).vertex_add_face_count h hl
  have hrE := (cutGlueData h).glued_edge_count_twice h
  have hrEuler := (gluedCut_finitePlanar h).2
  omega

/-- Any tuple of finite planar fillings can be glued into a finite
reachable exploration, with no change of genus. -/
theorem glued_finitePlanar (he : EdgeReachable e) : (U.gluedMap h).IsFinitePlanar :=
  U.glued_finitePlanar_of_chain h (frontier_chain_of_reachable he)

end GlueData

end GrowthFragmentationMartingales.P63
