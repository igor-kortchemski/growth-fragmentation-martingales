/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.CutFilling

@[expose] public section

open Function Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.P63

variable {m : BMap} {e : WithHoles m.toRootedMap}

/-- One position in the ordered list of hole boundaries. -/
abbrev HoleSlot (e : WithHoles m.toRootedMap) :=
  Σ i : Fin e.holes.length, Fin e.holes[i].length

/-- The selected dart of the frontier, facing the hole. -/
def holeDart (e : WithHoles m.toRootedMap) (p : HoleSlot e) : m.Dart :=
  e.holes[p.1][p.2]

theorem holeDart_mem (p : HoleSlot e) : holeDart e p ∈ e.holes.flatten :=
  List.mem_flatten.mpr ⟨_, List.getElem_mem p.1.isLt, List.getElem_mem p.2.isLt⟩

theorem holeDart_surj {d : m.Dart} (hd : d ∈ e.holes.flatten) :
    ∃ p : HoleSlot e, holeDart e p = d := by
  obtain ⟨c, hc, hdc⟩ := List.mem_flatten.mp hd
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hdc
  exact ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, he⟩

theorem holeDart_injective (h : Frontier e) : Injective (holeDart e) := by
  intro ⟨i, k⟩ ⟨j, l⟩ he
  have he' : e.holes[i][k] = e.holes[j][l] := he
  have hp := List.pairwise_iff_getElem.mp h.holes_disjoint
  have hij : i = j := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact List.disjoint_left.mp (hp i.val j.val i.isLt j.isLt hlt)
        (List.getElem_mem k.isLt) (he'.symm ▸ List.getElem_mem l.isLt)
    · exact List.disjoint_left.mp (hp j.val i.val j.isLt i.isLt hgt)
        (List.getElem_mem l.isLt) (he' ▸ List.getElem_mem k.isLt)
  subst j
  have hkl := List.nodup_iff_injective_getElem.mp
    ((List.nodup_flatten.mp h.nodup).1 _ (List.getElem_mem i.isLt)) he'
  cases hkl
  rfl

theorem isGlued_iff [Finite m.Dart] (h : Frontier e) {d : m.Dart} (hd : d ∈ e.sides) :
    IsGlued e d ↔ m.edge d ∉ e.holes.flatten := by
  refine ⟨fun h => h.2.2, fun he => ⟨hd, ?_, he⟩⟩
  intro hf
  obtain ⟨c, hc, hdc⟩ := List.mem_flatten.mp hf
  exact he (List.mem_flatten.mpr ⟨c, hc, h.opposite_mem hc hdc hd⟩)

theorem isGlued_edge [Finite m.Dart] (h : Frontier e) (d : m.Dart) :
    IsGlued e (m.edge d) ↔ IsGlued e d := by
  have hd {a : m.Dart} (ha : IsGlued e a) : IsGlued e (m.edge a) := by
    refine ⟨h.valid.edge_mem_of_no_hole ha.1 ?_, ha.2.2, ?_⟩
    · exact fun c hc he => ha.2.2 (List.mem_flatten.mpr ⟨c, hc, he⟩)
    · simpa only [m.edge_edge] using ha.2.1
  exact ⟨fun ha => by simpa only [m.edge_edge] using hd ha, hd⟩

/-- A position in a hole boundary corresponds to the exposed dart of that side. -/
noncomputable def holeSlotEquiv [Finite m.Dart] (h : Frontier e) :
    HoleSlot e ≃ {a : e.sides // ¬ IsGlued e a.val} := by
  let F (p : HoleSlot e) : {a : e.sides // ¬ IsGlued e a.val} :=
    ⟨⟨m.edge (holeDart e p),
      h.valid.right_side _ (List.getElem_mem p.1.isLt) _ (List.getElem_mem p.2.isLt)⟩,
      fun hg => by
        apply hg.2.2
        rw [m.edge_edge]
        exact holeDart_mem p⟩
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro p r hpr
    exact holeDart_injective h (m.edge.injective (congrArg (fun a => a.val.val) hpr))
  · intro a
    have hu := not_not.mp ((isGlued_iff h a.val.property).not.mp a.property)
    obtain ⟨p, hp⟩ := holeDart_surj hu
    exact ⟨p, Subtype.ext (Subtype.ext ((congrArg m.edge hp).trans (m.edge_edge _)))⟩

theorem holeSlotEquiv_val [Finite m.Dart] (h : Frontier e) (p : HoleSlot e) :
    (holeSlotEquiv h p).val.val = m.edge (holeDart e p) := rfl

/-- Each filling has the perimeter of its prescribed hole. -/
structure GlueData (e : WithHoles m.toRootedMap) where
  filling : Fin e.holes.length → BMap
  perimeter : ∀ i, (filling i).perimeter = e.holes[i].length

namespace GlueData

variable (U : GlueData e)

/-- The filling's darts with a nonexternal face on the left. -/
abbrev Inner (i : Fin e.holes.length) :=
  {d : (U.filling i).Dart // (U.filling i).leftFace d ≠ (U.filling i).externalFace}

/-- The filling's exterior darts. -/
abbrev Outer (i : Fin e.holes.length) :=
  {d : (U.filling i).Dart // (U.filling i).leftFace d = (U.filling i).externalFace}

/-- The total dart type of the glued rotation system, organized by faces. -/
abbrev Dart :=
  e.sides ⊕ Σ i, U.Inner i

/-- The same darts organized by edges. The exterior darts of each filling
stand for the exposed sides of its boundary. -/
abbrev EdgeDart :=
  {d : m.Dart // IsGlued e d} ⊕ Σ i, (U.filling i).Dart

/-- The exterior darts are indexed in boundary order, with orientation reversed. -/
noncomputable def outerEquiv (i : Fin e.holes.length) : Fin e.holes[i].length ≃ U.Outer i := by
  let M := U.filling i
  have hfin : {d : M.Dart | M.leftFace d = M.externalFace}.Finite :=
    (M.face_finite (M.edge M.root)).subset fun d hd => (Quotient.exact hd).symm
  have hp : 0 < M.perimeter := (Set.ncard_pos hfin).mpr ⟨M.edge M.root, rfl⟩
  let F (j : Fin e.holes[i].length) : U.Outer i :=
    ⟨M.edge (contour M.toRootedMap j.val), external_edge_contour hp j.val⟩
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro j k hjk
    have hj : j.val < M.perimeter := (U.perimeter i).symm ▸ j.isLt
    have hk : k.val < M.perimeter := (U.perimeter i).symm ▸ k.isLt
    exact Fin.ext (by
      have hh := (contour_eq_iff hp).mp (M.edge.injective (congrArg Subtype.val hjk))
      rwa [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk] at hh)
  · intro d
    obtain ⟨k, hk⟩ := (external_iff_contour hp).mp d.property
    have hk' : k % M.perimeter < e.holes[i].length := U.perimeter i ▸ Nat.mod_lt _ hp
    exact ⟨⟨k % M.perimeter, hk'⟩, Subtype.ext ((congrArg M.edge (contour_mod hp k)).trans hk.symm)⟩

/-- The incidence identification between the edge and face descriptions
of the glued darts. -/
noncomputable def dartEquiv [Finite m.Dart] (h : Frontier e) : U.EdgeDart ≃ U.Dart := by
  let splitFill (i : Fin e.holes.length) :
      (U.filling i).Dart ≃ Fin e.holes[i].length ⊕ U.Inner i :=
    (Equiv.sumCompl (fun d : (U.filling i).Dart => (U.filling i).leftFace d = (U.filling i).externalFace)).symm.trans
      (Equiv.sumCongr (U.outerEquiv i).symm (Equiv.refl _))
  let splitFillings := (Equiv.sigmaCongrRight splitFill).trans (Equiv.sigmaSumDistrib _ _)
  let splitExposed : {d : m.Dart // IsGlued e d} ⊕ HoleSlot e ≃ e.sides :=
    (Equiv.sumCongr
      (⟨fun d => ⟨⟨d.val, d.property.1⟩, d.property⟩, fun d => ⟨d.val.val, d.property⟩,
        fun _ => rfl, fun _ => rfl⟩)
      (holeSlotEquiv h)).trans (Equiv.sumCompl (fun a : e.sides => IsGlued e a.val))
  exact (Equiv.sumCongr (Equiv.refl _) splitFillings).trans
    ((Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr splitExposed (Equiv.refl _)))

theorem dartEquiv_glued [Finite m.Dart] (h : Frontier e) (d : {d : m.Dart // IsGlued e d}) :
    U.dartEquiv h (.inl d) = .inl ⟨d.val, d.property.1⟩ := rfl

theorem dartEquiv_inner [Finite m.Dart] (h : Frontier e) (i : Fin e.holes.length) (d : U.Inner i) :
    U.dartEquiv h (.inr ⟨i, d.val⟩) = .inr ⟨i, d⟩ := by
  simp [dartEquiv, Equiv.sumCompl, d.property]

theorem dartEquiv_outer [Finite m.Dart] (h : Frontier e) (i : Fin e.holes.length)
    (j : Fin e.holes[i].length) :
    U.dartEquiv h (.inr ⟨i, (U.outerEquiv i j).val⟩) = .inl (holeSlotEquiv h ⟨i, j⟩).val := by
  simp [dartEquiv, Equiv.sumCompl, (U.outerEquiv i j).property]

/-- The face permutation on the exposed part. -/
noncomputable def exposedFace : Equiv.Perm e.sides :=
  m.face.subtypePerm (fun d => by
    change m.leftFace (m.face d) ∈ e.faces ↔ m.leftFace d ∈ e.faces
    rw [PeelingD2.leftFace_face])

/-- The restriction of a filling's face permutation to its inner faces. -/
noncomputable def innerFace (i : Fin e.holes.length) : Equiv.Perm (U.Inner i) :=
  (U.filling i).face.subtypePerm fun _ => by rw [PeelingD2.leftFace_face]

/-- Every face of the glued rotation comes from the explored part or from
an inner face of a filling. -/
noncomputable def face : Equiv.Perm U.Dart :=
  Equiv.Perm.sumCongr (exposedFace (e := e)) (Equiv.sigmaCongrRight U.innerFace)

/-- The edge matching is the ambient matching on glued sides and the
filling matching on all remaining sides. -/
noncomputable def edge [Finite m.Dart] (h : Frontier e) : Equiv.Perm U.Dart :=
  (U.dartEquiv h).permCongr (Equiv.Perm.sumCongr
    (m.edge.subtypePerm (isGlued_edge h)) (Equiv.sigmaCongrRight fun i => (U.filling i).edge))

theorem edge_glued [Finite m.Dart] (h : Frontier e) (d : {d : m.Dart // IsGlued e d}) :
    U.edge h (.inl ⟨d.val, d.property.1⟩) =
      .inl ⟨m.edge d.val, ((isGlued_edge h d.val).mpr d.property).1⟩ := by
  rw [← U.dartEquiv_glued h d, edge, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

theorem edge_filling [Finite m.Dart] (h : Frontier e) (i : Fin e.holes.length)
    (d : (U.filling i).Dart) :
    U.edge h (U.dartEquiv h (.inr ⟨i, d⟩)) =
      U.dartEquiv h (.inr ⟨i, (U.filling i).edge d⟩) := by
  rw [edge, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

theorem edge_edge [Finite m.Dart] (h : Frontier e) (d : U.Dart) :
    U.edge h (U.edge h d) = d := by
  obtain ⟨a, rfl⟩ := (U.dartEquiv h).surjective d
  cases a with
  | inl a =>
    rw [dartEquiv_glued, U.edge_glued h a, U.edge_glued h
      ⟨m.edge a.val, (isGlued_edge h a.val).mpr a.property⟩]
    exact congrArg Sum.inl (Subtype.ext (m.edge_edge a.val))
  | inr a =>
    obtain ⟨i, a⟩ := a
    rw [edge_filling, edge_filling, (U.filling i).edge_edge]

theorem edge_ne [Finite m.Dart] (h : Frontier e) (d : U.Dart) : U.edge h d ≠ d := by
  obtain ⟨a, rfl⟩ := (U.dartEquiv h).surjective d
  intro he
  cases a with
  | inl a =>
    rw [dartEquiv_glued, U.edge_glued h a] at he
    exact m.edge_ne a.val (congrArg Subtype.val (Sum.inl.inj he))
  | inr a =>
    obtain ⟨i, a⟩ := a
    rw [edge_filling] at he
    have hm := Sum.inr.inj ((U.dartEquiv h).injective he)
    exact (U.filling i).edge_ne a (eq_of_heq (Sigma.mk.inj_iff.mp hm).2)

theorem face_exposed (d : e.sides) :
    U.face (.inl d) = .inl ⟨m.face d.val, face_mem_sides.mpr d.property⟩ := rfl

theorem face_filling (i : Fin e.holes.length) (d : U.Inner i) :
    U.face (.inr ⟨i, d⟩) =
      .inr ⟨i, ⟨(U.filling i).face d.val, by
        simpa only [PeelingD2.leftFace_face] using d.property⟩⟩ := rfl

/-- Turn around a vertex by following the matched edge and then the face. -/
noncomputable def vertex [Finite m.Dart] (h : Frontier e) : Equiv.Perm U.Dart :=
  (U.edge h).trans U.face

/-- The external side of the glued root is the original external side. -/
noncomputable def root [Finite m.Dart] (h : Frontier e) : U.Dart :=
  U.edge h (.inl ⟨m.edge m.root, h.valid.external⟩)

theorem edge_root [Finite m.Dart] (h : Frontier e) :
    U.edge h (U.root h) = .inl ⟨m.edge m.root, h.valid.external⟩ :=
  U.edge_edge h _

/-- The two glued permutations generate a connected rotation system. -/
theorem connected [Finite m.Dart] (h : Frontier e) (d : U.Dart) :
    ∃ p ∈ Subgroup.closure {U.edge h, U.vertex h}, p (U.root h) = d := by
  let G := Subgroup.closure {U.edge h, U.vertex h}
  let R (d : U.Dart) := ∃ p ∈ G, p (U.root h) = d
  have hedge : U.edge h ∈ G := Subgroup.subset_closure (mem_insert _ _)
  have hver : U.vertex h ∈ G := Subgroup.subset_closure (mem_insert_of_mem _ rfl)
  have hface : U.face ∈ G := by
    have he : U.vertex h * U.edge h = U.face := by
      apply Equiv.ext
      intro a
      change U.face (U.edge h (U.edge h a)) = _
      rw [U.edge_edge]
    rw [← he]
    exact G.mul_mem hver hedge
  have mul {p : Equiv.Perm U.Dart} (hp : p ∈ G) {a : U.Dart} (ha : R a) : R (p a) := by
    obtain ⟨g, hg, rfl⟩ := ha
    exact ⟨p * g, G.mul_mem hp hg, rfl⟩
  have hexp (a : m.Dart) (ha : a ∈ e.sides) : R (.inl ⟨a, ha⟩) := by
    have H := h.connected a ha
    induction H with
    | refl =>
      rw [← U.edge_root h]
      exact mul hedge ⟨1, G.one_mem, rfl⟩
    | @tail a b _ hab ih =>
      rcases hab with rfl | ⟨rfl, hp⟩
      · have hh := mul hface (ih (face_mem_sides.mp ha))
        rwa [face_exposed] at hh
      · have hh := mul hedge (ih hp.1)
        rwa [U.edge_glued h ⟨a, hp⟩] at hh
  have houter (i : Fin e.holes.length) (a : U.Outer i) :
      R (U.dartEquiv h (.inr ⟨i, a.val⟩)) := by
    obtain ⟨j, rfl⟩ := (U.outerEquiv i).surjective a
    rw [dartEquiv_outer]
    exact hexp _ (holeSlotEquiv h ⟨i, j⟩).val.property
  have hfill (i : Fin e.holes.length) (a : (U.filling i).Dart) :
      R (U.dartEquiv h (.inr ⟨i, a⟩)) := by
    apply dart_induction (P := fun a => R (U.dartEquiv h (.inr ⟨i, a⟩)))
      (houter i ⟨(U.filling i).edge (U.filling i).root, rfl⟩) _ _ a
    · intro b hb
      rw [← U.edge_filling h]
      exact mul hedge hb
    · intro b hb
      by_cases he : (U.filling i).leftFace b = (U.filling i).externalFace
      · exact houter i ⟨_, (PeelingD2.leftFace_face b).trans he⟩
      · have hh : R (.inr ⟨i, (⟨b, he⟩ : U.Inner i)⟩) := by
          exact (U.dartEquiv_inner h i ⟨b, he⟩) ▸ hb
        have hne : (U.filling i).leftFace ((U.filling i).face b) ≠ (U.filling i).externalFace :=
          fun he' => he ((PeelingD2.leftFace_face b).symm.trans he')
        rw [U.dartEquiv_inner h i ⟨_, hne⟩]
        exact mul hface hh
  rcases d with d | ⟨i, a⟩
  · exact hexp _ d.property
  · rw [← U.dartEquiv_inner h i a]
    exact hfill i a.val

/-- The rooted map obtained by gluing the prescribed fillings to the
explored sides. -/
noncomputable abbrev gluedMap [Finite m.Dart] (h : Frontier e)
    [∀ i, Finite (U.filling i).Dart] : RootedMap where
  Dart := U.Dart
  edge := U.edge h
  vertex := U.vertex h
  root := U.root h
  edge_edge := U.edge_edge h
  edge_ne := U.edge_ne h
  connected := U.connected h
  locallyFinite _ := Set.toFinite _

theorem gluedMap_face [Finite m.Dart] (h : Frontier e) [∀ i, Finite (U.filling i).Dart] :
    (U.gluedMap h).face = U.face := by
  apply Equiv.ext
  intro d
  exact congrArg U.face (U.edge_edge h d)

end GlueData

end GrowthFragmentationMartingales.P63
