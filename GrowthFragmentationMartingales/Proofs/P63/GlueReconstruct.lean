/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.GlueFill

@[expose] public section

open Set Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.P63

variable {m : BMap} {e : WithHoles m.toRootedMap} [Finite m.Dart] (h : Frontier e)

/-- The tuple obtained by cutting the ambient map along the explored frontier. -/
noncomputable abbrev cutGlueData : GlueData e where
  filling i := cutBMap h (List.getElem_mem i.isLt)
  perimeter i := cutRootedMap_perimeter h (List.getElem_mem i.isLt)

instance cutGlueData_finite (i : Fin e.holes.length) : Finite ((cutGlueData h).filling i).Dart :=
  inferInstanceAs (Finite (cutDartSet m.toRootedMap e.holes[i]))

def evalCutDart : (cutGlueData h).Dart → m.Dart
  | .inl a => a.val
  | .inr ⟨_, a⟩ => a.val.val

theorem evalCutDart_bijective : Bijective (evalCutDart h) := by
  let c (i : Fin e.holes.length) := e.holes[i]
  have hins (i : Fin e.holes.length) (a : (cutGlueData h).Inner i) :
      m.leftFace a.val.val ∈ m.inside (c i) :=
    not_not.mp ((cutRootedMap_external_iff h (List.getElem_mem i.isLt) a.val).not.mp a.property)
  constructor
  · intro a b he
    rcases a with a | ⟨i, a⟩ <;> rcases b with b | ⟨j, b⟩
    · exact congrArg Sum.inl (Subtype.ext he)
    · change a.val = b.val.val at he
      exact (disjoint_left.mp (h.inside_disjoint_faces (List.getElem_mem j.isLt))
        a.property (by change m.leftFace a.val ∈ m.inside (c j); rw [he]; exact hins j b)).elim
    · change a.val.val = b.val at he
      exact (disjoint_left.mp (h.inside_disjoint_faces (List.getElem_mem i.isLt))
        b.property (by change m.leftFace b.val ∈ m.inside (c i); rw [← he]; exact hins i a)).elim
    · have hEq : a.val.val = b.val.val := he
      have hij : i = j := by
        by_contra hn
        exact disjoint_left.mp (h.pairwise_inside hn) (hins i a) (hEq.symm ▸ hins j b)
      subst j
      have hab : a = b := Subtype.ext (Subtype.ext hEq)
      cases hab
      rfl
  · intro a
    rcases face_covered h.valid (m.leftFace a) with ha | ⟨c, hc, ha⟩
    · exact ⟨.inl ⟨a, ha⟩, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      let i' : Fin e.holes.length := ⟨i, hi⟩
      let a' : cutDartSet m.toRootedMap e.holes[i] := ⟨a, Or.inl ha⟩
      exact ⟨.inr ⟨i', ⟨a', (cutRootedMap_external_iff h hc a').not.mpr (not_not_intro ha)⟩⟩, rfl⟩

private theorem evalCut_filling (i : Fin e.holes.length) (a : ((cutGlueData h).filling i).Dart) :
    evalCutDart h ((cutGlueData h).fillingEmbed h i a) = a.val := by
  let U := cutGlueData h
  by_cases ha : (U.filling i).leftFace a = (U.filling i).externalFace
  · obtain ⟨j, hj⟩ := (U.outerEquiv i).surjective ⟨a, ha⟩
    have ha' : (U.outerEquiv i j).val = a := congrArg Subtype.val hj
    rw [← ha']
    change evalCutDart h (U.dartEquiv h (.inr ⟨i, (U.outerEquiv i j).val⟩)) = _
    rw [U.dartEquiv_outer]
    change (holeSlotEquiv h ⟨i, j⟩).val.val = _
    rw [holeSlotEquiv_val]
    exact congrArg Subtype.val (cutRootedMap_contour h (List.getElem_mem i.isLt) j.val j.isLt).symm
  · change evalCutDart h (U.dartEquiv h (.inr ⟨i, a⟩)) = a.val
    rw [U.dartEquiv_inner h i ⟨a, ha⟩]
    rfl

theorem evalCut_edge (d : (cutGlueData h).Dart) :
    evalCutDart h ((cutGlueData h).edge h d) = m.edge (evalCutDart h d) := by
  let U := cutGlueData h
  obtain ⟨a, rfl⟩ := (U.dartEquiv h).surjective d
  rcases a with a | ⟨i, a⟩
  · rw [U.dartEquiv_glued, U.edge_glued h a]
    rfl
  · rw [U.edge_filling]
    change evalCutDart h (U.fillingEmbed h i ((U.filling i).edge a)) =
      m.edge (evalCutDart h (U.fillingEmbed h i a))
    rw [evalCut_filling, evalCut_filling]
    rfl

theorem evalCut_face (d : (cutGlueData h).Dart) :
    evalCutDart h ((cutGlueData h).face d) = m.face (evalCutDart h d) := by
  let U := cutGlueData h
  rcases d with d | ⟨i, d⟩
  · rw [U.face_exposed]
    rfl
  · rw [U.face_filling]
    have hi := not_not.mp ((cutRootedMap_external_iff h (List.getElem_mem i.isLt) d.val).not.mp d.property)
    change ((U.filling i).face d.val).val = m.face d.val.val
    change ((cutRootedMap h (List.getElem_mem i.isLt)).face d.val).val = _
    rw [cutRootedMap_face, cutFace_inner h _ _ hi]

/-- Gluing the cut-out fillings back into the reference state recovers the
original rooted map. -/
noncomputable def gluedCutIso : Counting.MapIso ((cutGlueData h).gluedMap h) m.toRootedMap where
  darts := Equiv.ofBijective (evalCutDart h) (evalCutDart_bijective h)
  edge := evalCut_edge h
  root := by
    change evalCutDart h ((cutGlueData h).edge h (.inl ⟨m.edge m.root, h.valid.external⟩)) = m.root
    rw [evalCut_edge]
    exact m.edge_edge m.root
  vertex d := by
    change evalCutDart h ((cutGlueData h).face ((cutGlueData h).edge h d)) =
      m.vertex (evalCutDart h d)
    rw [evalCut_face, evalCut_edge]
    exact congrArg m.vertex (m.edge_edge (evalCutDart h d))

/-- The round trip is planar, since its dart isomorphism recovers the
original finite planar map. -/
theorem gluedCut_finitePlanar : ((cutGlueData h).gluedMap h).IsFinitePlanar :=
  (gluedCutIso h).finitePlanar.mpr (Counting.finitePlanar_of_isPlanar m.planar)

end GrowthFragmentationMartingales.P63
