/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.GlueEuler

@[expose] public section

open Set Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles PlanarMapsGrowthFragmentations.Counting
open scoped Classical

namespace GrowthFragmentationMartingales.P63

variable {m v : BMap} {e : WithHoles m.toRootedMap} {e' : WithHoles v.toRootedMap}

/-- Transport a hole index along an isomorphism of explored states. -/
def holeIndex (h : e.Same e') : Fin e.holes.length ≃ Fin e'.holes.length :=
  finCongr (same_hole_count h)

theorem holeIndex_get {f : m.Dart → v.Dart} (hf : IsIso f e e') (i : Fin e.holes.length) :
    e'.holes[holeIndex ⟨f, hf⟩ i] = e.holes[i].map (across f) := by
  let j := holeIndex ⟨f, hf⟩ i
  have he := List.getElem_of_eq hf.holes j.isLt
  rw [List.getElem_map] at he
  exact he

namespace GlueData

variable (U : GlueData e) [Finite m.Dart] [Finite v.Dart]
variable [∀ i, Finite (U.filling i).Dart]
variable {f : m.Dart → v.Dart} (hf : IsIso f e e') (h' : Frontier e')
variable (g : ∀ i, (U.filling i).Dart → v.Dart)
variable (hg : ∀ i, IsFillingVia (e.holes[i].map (across f)) (U.filling i).toRootedMap (g i))

/-- The dart evaluation in any ambient map with a matching explored part
and the prescribed fillings. -/
def evalMatch : U.Dart → v.Dart
  | .inl a => f a.val
  | .inr ⟨i, a⟩ => g i a.val

omit [Finite m.Dart] [∀ i, Finite (U.filling i).Dart] in
include hf h' hg in
theorem evalMatch_bijective : Bijective (U.evalMatch (f := f) g) := by
  let J := holeIndex ⟨f, hf⟩
  have hins (i : Fin e.holes.length) (a : U.Inner i) :
      v.leftFace (g i a.val) ∈ v.inside e'.holes[J i] := by
    rw [holeIndex_get hf]
    exact (hg i).2.1.mapsTo a.property
  constructor
  · intro a b he
    rcases a with a | ⟨i, a⟩ <;> rcases b with b | ⟨j, b⟩
    · exact congrArg Sum.inl (Subtype.ext (hf.bijOn.injOn a.property b.property he))
    · change f a.val = g j b.val at he
      exact (disjoint_left.mp (h'.inside_disjoint_faces (List.getElem_mem (J j).isLt))
        (hf.bijOn.mapsTo a.property) (by rw [he]; exact hins j b)).elim
    · change g i a.val = f b.val at he
      exact (disjoint_left.mp (h'.inside_disjoint_faces (List.getElem_mem (J i).isLt))
        (hf.bijOn.mapsTo b.property) (by rw [← he]; exact hins i a)).elim
    · have hEq : g i a.val = g j b.val := he
      have hij : i = j := by
        by_contra hn
        apply disjoint_left.mp (h'.pairwise_inside (fun he => hn (J.injective he))) (hins i a)
        rw [hEq]
        exact hins j b
      subst j
      have hab : a = b := Subtype.ext ((hg i).2.1.injOn a.property b.property hEq)
      subst b
      rfl
  · intro d
    rcases face_covered h'.valid (v.leftFace d) with hd | ⟨c, hc, hinside⟩
    · obtain ⟨a, ha, he⟩ := hf.bijOn.surjOn (show d ∈ e'.sides from hd)
      exact ⟨.inl ⟨a, ha⟩, he⟩
    · obtain ⟨i, hi, hci⟩ := List.getElem_of_mem hc
      obtain ⟨j, hj⟩ := J.surjective ⟨i, hi⟩
      have he : c = e.holes[j].map (across f) := by
        rw [← holeIndex_get hf]
        exact (congrArg (fun k : Fin e'.holes.length => e'.holes[k]) hj).trans hci
          |>.symm
      rw [he] at hinside
      obtain ⟨a, ha, he⟩ := (hg j).2.1.surjOn hinside
      exact ⟨.inr ⟨j, ⟨a, ha⟩⟩, he⟩

omit [Finite v.Dart] in
include hg in
theorem evalMatch_outer (h : Frontier e) (i : Fin e.holes.length)
    (j : Fin e.holes[i].length) :
    U.evalMatch (f := f) g (U.fillingEmbed h i (U.outerEquiv i j).val) =
      v.edge (g i ((U.filling i).edge (U.outerEquiv i j).val)) := by
  change U.evalMatch (f := f) g (U.dartEquiv h (.inr ⟨i, (U.outerEquiv i j).val⟩)) = _
  rw [U.dartEquiv_outer]
  have houter : (U.outerEquiv i j).val =
      (U.filling i).edge (contour (U.filling i).toRootedMap j.val) := rfl
  rw [houter, (U.filling i).edge_edge]
  have hb : (U.filling i).boundary.map (g i) = e.holes[i].map (across f) := (hg i).1
  have hlt : j.val < ((U.filling i).boundary.map (g i)).length := by
    rw [hb]
    simpa only [List.length_map] using j.isLt
  have hj := List.getElem_of_eq hb hlt
  rw [List.getElem_map, List.getElem_map, getElem_boundary] at hj
  change f ((holeSlotEquiv h ⟨i, j⟩).val.val) = _
  rw [holeSlotEquiv_val h, hj]
  change f (m.edge (holeDart e ⟨i, j⟩)) =
    v.edge (v.edge (f (m.edge (holeDart e ⟨i, j⟩))))
  rw [v.edge_edge]

omit [Finite v.Dart] in
theorem evalMatch_inner (h : Frontier e) (i : Fin e.holes.length)
    (a : (U.filling i).Dart) (ha : (U.filling i).leftFace a ≠ (U.filling i).externalFace) :
    U.evalMatch (f := f) g (U.fillingEmbed h i a) = g i a := by
  change U.evalMatch (f := f) g (U.dartEquiv h (.inr ⟨i, a⟩)) = _
  rw [U.dartEquiv_inner h i ⟨a, ha⟩]
  rfl

omit [Finite v.Dart] in
include hf hg in
theorem evalMatch_edge (h : Frontier e) (d : U.Dart) :
    U.evalMatch (f := f) g (U.edge h d) = v.edge (U.evalMatch (f := f) g d) := by
  obtain ⟨a, rfl⟩ := (U.dartEquiv h).surjective d
  rcases a with a | ⟨i, a⟩
  · rw [U.dartEquiv_glued, U.edge_glued h a]
    exact hf.edge _ a.property.1 (fun c hc hm =>
      a.property.2.2 (List.mem_flatten.mpr ⟨c, hc, hm⟩))
  · let V := U.filling i
    change U.evalMatch (f := f) g (U.edge h (U.fillingEmbed h i a)) = _
    rw [← U.fillingEmbed_edge h i]
    change U.evalMatch (f := f) g (U.fillingEmbed h i (V.edge a)) =
      v.edge (U.evalMatch (f := f) g (U.fillingEmbed h i a))
    have hout (b : V.Dart) (hb : V.leftFace b = V.externalFace) :
        U.evalMatch (f := f) g (U.fillingEmbed h i b) = v.edge (g i (V.edge b)) := by
      obtain ⟨j, hj⟩ := (U.outerEquiv i).surjective ⟨b, hb⟩
      have hj' : (U.outerEquiv i j).val = b := congrArg Subtype.val hj
      rw [← hj']
      exact U.evalMatch_outer g hg h i j
    by_cases ha : V.leftFace a = V.externalFace <;>
      by_cases hb : V.leftFace (V.edge a) = V.externalFace
    · rw [hout _ ha, hout _ hb, V.edge_edge, v.edge_edge]
      have hp := perimeter_pos V
      exact ((hg i).2.2.2.2 _ (Or.inr ((boundary_mem hp _).mpr hb))
        (Or.inr ((boundary_mem hp _).mpr (by rwa [V.edge_edge])))).symm
    · rw [hout _ ha, U.evalMatch_inner g h i _ hb, v.edge_edge]
    · rw [U.evalMatch_inner g h i _ ha, hout _ hb, V.edge_edge]
    · rw [U.evalMatch_inner g h i _ ha, U.evalMatch_inner g h i _ hb]
      exact (hg i).2.2.2.2 _ (Or.inl ha) (Or.inl hb)

omit [Finite m.Dart] [Finite v.Dart] [∀ i, Finite (U.filling i).Dart] in
include hf hg in
theorem evalMatch_face (d : U.Dart) :
    U.evalMatch (f := f) g (U.face d) = v.face (U.evalMatch (f := f) g d) := by
  rcases d with d | ⟨i, a⟩
  · rw [U.face_exposed]
    exact hf.face _ d.property
  · rw [U.face_filling]
    exact (hg i).2.2.2.1 _ a.property

include hf h' hg in
/-- A completion with the given explored state and fillings is isomorphic
to the glued rotation. -/
noncomputable def gluedMatchIso (h : Frontier e) : MapIso (U.gluedMap h) v.toRootedMap where
  darts := Equiv.ofBijective (U.evalMatch (f := f) g) (U.evalMatch_bijective hf h' g hg)
  edge := U.evalMatch_edge hf g hg h
  root := by
    change U.evalMatch (f := f) g (U.edge h (.inl ⟨m.edge m.root, h.valid.external⟩)) = v.root
    rw [U.evalMatch_edge hf g hg]
    change v.edge (f (m.edge m.root)) = _
    rw [hf.root, v.edge_edge]
  vertex d := by
    change U.evalMatch (f := f) g (U.face (U.edge h d)) = v.vertex (U.evalMatch (f := f) g d)
    rw [U.evalMatch_face hf g hg, U.evalMatch_edge hf g hg, ← vertex_eq_face_edge]

end GlueData

end GrowthFragmentationMartingales.P63
