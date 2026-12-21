/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.FiniteEquiv

@[expose] public section

open Set Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles PlanarMapsGrowthFragmentations.Counting
open PercolationLooptrees.Proofs.SubmapPlanar
open scoped Classical

namespace GrowthFragmentationMartingales.P63

/-- At each vertex some dart is inner or is on the listed boundary. -/
theorem exists_filling_dart (u : BMap) (v : u.Vertex) :
    ∃ d : u.Dart, (u.leftFace d ≠ u.externalFace ∨ d ∈ u.boundary) ∧ u.origin d = v := by
  let d := Quotient.out v
  have hd : u.origin d = v := Quotient.out_eq v
  by_cases hb : d ∈ u.boundary
  · exact ⟨d, Or.inr hb, hd⟩
  · refine ⟨u.vertex d, Or.inl ?_, (K5Potential.origin_vertex d).trans hd⟩
    rw [K5Potential.leftFace_vertex]
    exact (boundary_mem (perimeter_pos u) _).not.mp hb

/-- Every vertex outside the internal set lies in one of the fillings. -/
theorem not_internalVertexSet_iff {m : BMap} [Finite m.Dart] {e : WithHoles m.toRootedMap}
    (h : Frontier e) (x : m.Vertex) :
    x ∉ internalVertexSet e ↔ ∃ c ∈ e.holes, x ∈ fillingVertices c := by
  constructor
  · intro hn
    by_contra H
    apply hn
    intro d hd
    have H' (a : m.Dart) (ha : m.origin a = x) : m.leftFace a ∈ e.faces := by
      rcases face_covered h.valid (m.leftFace a) with hs | ⟨c, hc, hi⟩
      · exact hs
      · exact (H ⟨c, hc, a, ha, Or.inr hi⟩).elim
    refine ⟨H' d hd, fun c hc => ⟨fun hm => H ⟨c, hc, d, hd, Or.inl hm⟩, ?_⟩⟩
    intro he
    have hside : m.edge d ∈ e.sides := by
      change m.leftFace (m.edge d) ∈ e.faces
      rw [← K5Potential.leftFace_vertex]
      exact H' (m.vertex d) ((K5Potential.origin_vertex d).trans hd)
    have hmem := h.opposite_mem hc he hside
    exact H ⟨c, hc, d, hd, Or.inl (by simpa only [m.edge_edge] using hmem)⟩
  · rintro ⟨c, hc, d, hd, hmem⟩ hin
    obtain ⟨hf, hh⟩ := hin d hd
    exact hmem.elim (hh c hc).1 (fun hi => disjoint_left.mp (h.inside_disjoint_faces hc) hf hi)

namespace GlueData

variable {m v : BMap} {e : WithHoles m.toRootedMap} {e' : WithHoles v.toRootedMap}
variable (U : GlueData e) [Finite m.Dart] [Finite v.Dart] [∀ i, Finite (U.filling i).Dart]
variable {f : m.Dart → v.Dart} (hf : IsIso f e e') (h' : Frontier e')
variable (g : ∀ i, (U.filling i).Dart → v.Dart)
variable (hg : ∀ i, IsFillingVia (e.holes[i].map (across f)) (U.filling i).toRootedMap (g i))
variable (h : Frontier e) (hl : ∀ c ∈ e.holes, Cycle.Chain (FrontierLink e) c)

omit [Finite v.Dart] in
include hg in
theorem evalMatch_fillingEmbed_of_filling_dart (i : Fin e.holes.length) (d : (U.filling i).Dart)
    (hd : (U.filling i).leftFace d ≠ (U.filling i).externalFace ∨ d ∈ (U.filling i).boundary) :
    U.evalMatch (f := f) g (U.fillingEmbed h i d) = g i d := by
  by_cases hi : (U.filling i).leftFace d = (U.filling i).externalFace
  · obtain ⟨j, hj⟩ := (U.outerEquiv i).surjective ⟨d, hi⟩
    have he : (U.outerEquiv i j).val = d := congrArg Subtype.val hj
    have houter := U.evalMatch_outer g hg h i j
    rw [he] at houter
    rw [houter, (hg i).2.2.2.2 d hd]
    · exact v.edge_edge _
    · apply Or.inr
      exact (boundary_mem (perimeter_pos (U.filling i)) _).mpr
        (by simpa only [(U.filling i).edge_edge] using hi)
  · exact U.evalMatch_inner g h i d hi

include hf h' hg in
/-- A filling vertex is mapped into the ambient completion using the
isomorphism reconstructed from its prescribed fillings. -/
noncomputable def matchVertex (a : Σ i, (U.filling i).Vertex) : v.Vertex :=
  (U.gluedMatchIso hf h' g hg h).vertices (U.fillingOrbitEquiv h hl a).val

include hf h' hg in
theorem matchVertex_injective : Injective (U.matchVertex hf h' g hg h hl) :=
  (U.gluedMatchIso hf h' g hg h).vertices.injective.comp
    (Subtype.val_injective.comp (U.fillingOrbitEquiv h hl).injective)

include hf h' hg in
theorem matchVertex_origin (i : Fin e.holes.length) (d : (U.filling i).Dart)
    (hd : (U.filling i).leftFace d ≠ (U.filling i).externalFace ∨ d ∈ (U.filling i).boundary) :
    U.matchVertex hf h' g hg h hl ⟨i, (U.filling i).origin d⟩ = v.origin (g i d) := by
  let F := U.gluedMatchIso hf h' g hg h
  calc
    _ = F.vertices ((U.gluedMap h).origin (U.fillingEmbed h i d)) :=
      congrArg F.vertices (U.fillingOrbitEquiv_origin h hl i d)
    _ = v.origin (F.darts (U.fillingEmbed h i d)) := F.vertices_origin _
    _ = _ := congrArg v.origin (U.evalMatch_fillingEmbed_of_filling_dart g hg h i d hd)

include hf h' hg in
theorem mem_fillingVertices_iff_matchVertex (i : Fin e.holes.length) (x : v.Vertex) :
    x ∈ fillingVertices (e.holes[i].map (across f)) ↔
      ∃ a : (U.filling i).Vertex, U.matchVertex hf h' g hg h hl ⟨i, a⟩ = x := by
  constructor
  · rintro ⟨d, rfl, hd⟩
    rcases hd with hd | hd
    · rw [← (hg i).1] at hd
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
      exact ⟨(U.filling i).origin a, U.matchVertex_origin hf h' g hg h hl i a (Or.inr ha)⟩
    · obtain ⟨a, ha, rfl⟩ := (hg i).2.1.surjOn hd
      exact ⟨(U.filling i).origin a, U.matchVertex_origin hf h' g hg h hl i a (Or.inl ha)⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨d, hd, rfl⟩ := exists_filling_dart (U.filling i) a
    rw [U.matchVertex_origin hf h' g hg h hl i d hd]
    refine ⟨g i d, rfl, ?_⟩
    rcases hd with hd | hd
    · exact Or.inr ((hg i).2.1.mapsTo hd)
    · rw [← (hg i).1]
      exact Or.inl (List.mem_map.mpr ⟨d, hd, rfl⟩)

include hf h' hg in
/-- The noninternal vertices of the completion correspond to the disjoint
union of the ordered filling vertices. -/
@[no_expose] noncomputable def matchExteriorEquiv :
    (Σ i, (U.filling i).Vertex) ≃ {x : v.Vertex // x ∉ internalVertexSet e'} := by
  let J := holeIndex ⟨f, hf⟩
  let F := U.matchVertex hf h' g hg h hl
  have hm (i : Fin e.holes.length) (x : v.Vertex) :
      x ∈ fillingVertices e'.holes[J i] ↔ ∃ a, F ⟨i, a⟩ = x := by
    have he : e'.holes[J i] = e.holes[i].map (across f) := holeIndex_get hf i
    rw [he]
    exact U.mem_fillingVertices_iff_matchVertex hf h' g hg h hl i x
  have H (a : Σ i, (U.filling i).Vertex) : F a ∉ internalVertexSet e' :=
    (not_internalVertexSet_iff h' _).mpr ⟨_, List.getElem_mem (J a.1).isLt, (hm _ _).mpr ⟨_, rfl⟩⟩
  refine Equiv.ofBijective (fun a => ⟨F a, H a⟩)
    ⟨fun _ _ he => U.matchVertex_injective hf h' g hg h hl (congrArg Subtype.val he), ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨c, hc, hcv⟩ := (not_internalVertexSet_iff h' x).mp hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨i, hi⟩ := J.surjective ⟨j, hj⟩
  have he : e'.holes[J i] = e'.holes[j] :=
    congrArg (fun k : Fin e'.holes.length => e'.holes[k]) hi
  obtain ⟨a, ha⟩ := (hm i x).mp (he.symm ▸ hcv)
  exact ⟨⟨i, a⟩, Subtype.ext ha⟩

include hf h' hg in
theorem matchExteriorEquiv_val (a : Σ i, (U.filling i).Vertex) :
    (U.matchExteriorEquiv hf h' g hg h hl a).val = U.matchVertex hf h' g hg h hl a := by
  unfold matchExteriorEquiv
  rfl

include hf h' hg in
/-- Prescribing a pointed filling class is equivalent to prescribing its
marked preimage under the vertex correspondence. -/
theorem pointedFilling_iff_matchVertex (i : Fin e.holes.length) (x : v.Vertex)
    (B : Set PMap) (hB : PMap.IsIsoInvariant B) :
    (∃ p ∈ B, IsPointedFilling (e.holes[i].map (across f)) p.map.toRootedMap p.pt x) ↔
      ∃ a : (U.filling i).Vertex, (⟨U.filling i, a⟩ : PMap) ∈ B ∧
        U.matchVertex hf h' g hg h hl ⟨i, a⟩ = x := by
  constructor
  · rintro ⟨p, hp, k, hk, d, hd, hdx, hkx⟩
    have hc : e.holes[i].map (across f) ≠ [] :=
      fun hn => h.valid.nonempty _ (List.getElem_mem i.isLt) (List.map_eq_nil_iff.mp hn)
    obtain ⟨F, hF⟩ := fillingVia_mapIso hc hk (hg i)
    have ht : (U.filling i).leftFace (F.darts d) ≠ (U.filling i).externalFace ∨
        F.darts d ∈ (U.filling i).boundary := by
      refine hd.imp ((F.external_iff d).not.mp) ?_
      intro hb
      rw [← RootStep.map_boundary F]
      exact List.mem_map.mpr ⟨d, hb, rfl⟩
    let a := (U.filling i).origin (F.darts d)
    have hi : p.Iso ⟨U.filling i, a⟩ := by
      refine ⟨F.darts, F.root, fun b => ⟨F.edge b, F.vertex b⟩, ?_⟩
      intro b hb
      change (U.filling i).origin (F.darts b) = a
      rw [← F.vertices_origin, hb, ← hdx, F.vertices_origin]
    exact ⟨a, (hB _ _ hi).mp hp,
      (U.matchVertex_origin hf h' g hg h hl i (F.darts d) ht).trans
        ((congrArg v.origin (hF d hd)).symm.trans hkx)⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨d, hd, rfl⟩ := exists_filling_dart (U.filling i) a
    exact ⟨⟨U.filling i, _⟩, ha, g i, hg i, d, hd, rfl,
      (U.matchVertex_origin hf h' g hg h hl i d hd).symm⟩

end GlueData

/-- The marked vertex lies in the specified hole with a filling in the
given pointed event. -/
def PointedInHole (A : EdgePeelingAlgorithm) (n i : ℕ) (B : Set PMap) (p : PMap) : Prop :=
  ∀ c, (A.explore p.map n).holes[i]? = some c →
    p.pt ∈ fillingVertices c ∧ ∃ p' ∈ B, IsPointedFilling c p'.map.toRootedMap p'.pt p.pt


variable (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart] (n : ℕ)
variable {u : BMap} [Finite u.Dart] {y : FillingTuple (m := m) A n}

/-- The pointed fibre is the disjoint union of the filling vertex types,
and the equivalence reads the marked filling in the original hole order. -/
theorem exists_pointed_fibre (hy : Fits A n u y) :
    ∃ V : (Σ i : Fin (A.explore m n).holes.length, (Quotient.out (y i).val).Vertex) ≃
        {x : u.Vertex // x ∉ internalVertexSet (A.explore u n)},
      ∀ (i : Fin (A.explore m n).holes.length) (B : Set PMap) (_ : PMap.IsIsoInvariant B) (x : u.Vertex),
        PointedInHole A n i B ⟨u, x⟩ ↔
          ∃ a : (Quotient.out (y i).val).Vertex, (⟨Quotient.out (y i).val, a⟩ : PMap) ∈ B ∧
            (V ⟨i, a⟩).val = x := by
  let e := A.explore m n
  let e' := A.explore u n
  let U := dataOfTuple A n y
  let hr := explore_reachable A m n
  let h := frontier_of_reachable (perimeter_pos m) hr
  let hl := frontier_chain_of_reachable hr
  let h' := frontier_of_reachable (perimeter_pos u) (explore_reachable A u n)
  obtain ⟨f, hf, hfill⟩ := hy
  choose g hg using hfill
  let V := U.matchExteriorEquiv hf h' g hg h hl
  refine ⟨V, fun i B hB x => ?_⟩
  let J := holeIndex ⟨f, hf⟩
  have he : e'.holes[J i] = e.holes[i].map (across f) := holeIndex_get hf i
  have hcy : e'.holes[i.val]? = some (e.holes[i].map (across f)) := by
    change e'.holes[(J i).val]? = _
    exact (List.getElem?_eq_getElem (J i).isLt).trans (congrArg some he)
  have hp := U.pointedFilling_iff_matchVertex hf h' g hg h hl i x B hB
  have hm := U.mem_fillingVertices_iff_matchVertex hf h' g hg h hl i x
  constructor
  · intro hx
    obtain ⟨a, ha, heq⟩ := hp.mp (hx _ hcy).2
    exact ⟨a, ha, (U.matchExteriorEquiv_val hf h' g hg h hl _).trans heq⟩
  · rintro ⟨a, ha, heq⟩ c hc
    have H : c = e.holes[i].map (across f) := Option.some.inj (hc.symm.trans hcy)
    subst c
    have hv := (U.matchExteriorEquiv_val hf h' g hg h hl ⟨i, a⟩).symm.trans heq
    exact ⟨hm.mpr ⟨a, hv⟩, hp.mpr ⟨a, ha, hv⟩⟩

/-- Selecting a hole and a pointed filling event restricts the vertex
equivalence to the selected coordinate. -/
noncomputable def pointedFillingFibreEquiv (hy : Fits A n u y)
    (j : Fin (A.explore m n).holes.length) (B : Set PMap) (hB : PMap.IsIsoInvariant B) :
    {a : (Quotient.out (y j).val).Vertex // ⟨Quotient.out (y j).val, a⟩ ∈ B} ≃
      {x : u.Vertex // PointedInHole A n j B ⟨u, x⟩} := by
  let V := (exists_pointed_fibre A n hy).choose
  have hV := (exists_pointed_fibre A n hy).choose_spec
  let F (a : {a : (Quotient.out (y j).val).Vertex // ⟨Quotient.out (y j).val, a⟩ ∈ B}) :
      {x : u.Vertex // PointedInHole A n j B ⟨u, x⟩} :=
    ⟨(V ⟨j, a.val⟩).val, (hV j B hB _).mpr ⟨a.val, a.property, rfl⟩⟩
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro a b hab
    have hv : V ⟨j, a.val⟩ = V ⟨j, b.val⟩ := Subtype.ext (congrArg (fun x : {x : u.Vertex // PointedInHole A n j B ⟨u, x⟩} => x.val) hab)
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp (V.injective hv)).2)
  · intro x
    obtain ⟨a, ha, he⟩ := (hV j B hB _).mp x.property
    exact ⟨⟨a, ha⟩, Subtype.ext he⟩

end GrowthFragmentationMartingales.P63
