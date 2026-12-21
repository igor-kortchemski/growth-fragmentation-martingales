/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.GlueMap

@[expose] public section

open Function Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.P63

/-- An injective dart embedding preserving edges and inner face rotations
realizes a filling along the image of its boundary. -/
theorem isFilling_of_embedding {T V : RootedMap} [Finite T.Dart] {g : V.Dart → T.Dart}
    (hp : 0 < V.perimeter) (hg : Injective g) {c : List T.Dart}
    (hc : V.boundary.map g = c) (he : ∀ d, g (V.edge d) = T.edge (g d))
    (hf : ∀ d, V.leftFace d ≠ V.externalFace → g (V.face d) = T.face (g d)) :
    IsFillingVia c V g := by
  let I (d : V.Dart) : Prop := V.leftFace d ≠ V.externalFace
  let J (d : T.Dart) : Prop := ∃ x, I x ∧ g x = d
  let K (d : T.Dart) : Prop := T.leftFace d ∈ T.inside c
  have hb (d : V.Dart) : g d ∈ c ↔ V.leftFace (V.edge d) = V.externalFace := by
    rw [← hc, ← boundary_mem hp d]
    exact ⟨fun h => by
      obtain ⟨x, hx, hxd⟩ := List.mem_map.mp h
      rwa [hg hxd] at hx, List.mem_map_of_mem⟩
  have hJ_face (d : T.Dart) (hd : J d) : J (T.face d) := by
    obtain ⟨x, hx, rfl⟩ := hd
    exact ⟨V.face x, by simpa only [I, PeelingD2.leftFace_face] using hx, hf x hx⟩
  have hJ_cycle {d a : T.Dart} (hd : J d) (hda : T.leftFace d = T.leftFace a) : J a := by
    obtain ⟨n, rfl⟩ := (show T.face.SameCycle d a from Quotient.exact hda).exists_nat_pow_eq
    clear hda
    induction n with
    | zero => exact hd
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hJ_face _ ih
  have hJ_edge {d : T.Dart} (hd : J d) (hc' : d ∉ c) : J (T.edge d) := by
    obtain ⟨x, _, rfl⟩ := hd
    exact ⟨V.edge x, fun h => hc' ((hb x).mpr h), he x⟩
  have hKJ (d : T.Dart) (hd : K d) : J d := by
    obtain ⟨a, hca, hne, hreach⟩ := hd
    have hstart : J a := by
      rw [← hc] at hca
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hca
      refine ⟨x, fun hx => hne ?_, rfl⟩
      rw [← he]
      exact (hb _).mpr (by rwa [V.edge_edge])
    have hfaces (F : T.Face) :
        Relation.ReflTransGen
          (fun F G => ∃ a, T.leftFace a = F ∧ T.leftFace (T.edge a) = G ∧
            a ∉ c ∧ T.edge a ∉ c) (T.leftFace a) F →
          ∀ b, T.leftFace b = F → J b := by
      intro h
      induction h with
      | refl => exact fun b hb => hJ_cycle hstart hb.symm
      | tail _ hstep ih =>
        obtain ⟨a, ha, hb', hca, _⟩ := hstep
        exact fun b hbb => hJ_cycle (hJ_edge (ih a ha) hca) (hb'.trans hbb.symm)
    exact hfaces _ hreach d rfl
  have hK_cross {d : T.Dart} (hd : K d) (h₁ : d ∉ c) (h₂ : T.edge d ∉ c) :
      K (T.edge d) := by
    obtain ⟨a, ha, ha', h⟩ := hd
    exact ⟨a, ha, ha', h.tail ⟨d, rfl, rfl, h₁, h₂⟩⟩
  have hP_edge (d : V.Dart) (hd : I d → K (g d)) : I (V.edge d) → K (g (V.edge d)) := by
    intro hed
    by_cases h : I d
    · rw [he]
      exact hK_cross (hd h) (fun h => hed ((hb _).mp h)) (by
        rw [← he]
        exact fun h' => h (by simpa only [V.edge_edge] using (hb _).mp h'))
    · have hcontour : g (V.edge d) ∈ c := (hb _).mpr (by
        rw [V.edge_edge]
        exact not_ne_iff.mp h)
      have hop : T.edge (g (V.edge d)) ∉ c := by
        rw [← he, V.edge_edge]
        exact fun h' => hed ((hb _).mp h')
      exact ⟨_, hcontour, hop, .refl⟩
  have hP_face (d : V.Dart) (hd : I d → K (g d)) : I (V.face d) → K (g (V.face d)) := by
    intro h
    have hn : I d := by simpa only [I, PeelingD2.leftFace_face] using h
    rw [hf d hn]
    change T.leftFace (T.face (g d)) ∈ T.inside c
    rw [PeelingD2.leftFace_face]
    exact hd hn
  have hP : ∀ d, I d → K (g d) :=
    dart_induction (P := fun d => I d → K (g d)) (a := V.edge V.root)
      (fun h => (h rfl).elim) hP_edge hP_face
  exact ⟨hc, ⟨hP, hg.injOn, hKJ⟩, hg.injOn, hf, fun d _ _ => he d⟩

namespace GlueData

variable {m : BMap} {e : WithHoles m.toRootedMap} (U : GlueData e)
variable [Finite m.Dart] [∀ i, Finite (U.filling i).Dart]
variable (h : Frontier e) (i : Fin e.holes.length)

/-- The dart embedding of a filling into the glued rotation system. -/
noncomputable def fillingEmbed (d : (U.filling i).Dart) : (U.gluedMap h).Dart :=
  U.dartEquiv h (.inr ⟨i, d⟩)

theorem fillingEmbed_injective : Injective (U.fillingEmbed h i) := by
  intro a b he
  exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj ((U.dartEquiv h).injective he))).2

theorem fillingEmbed_edge (d : (U.filling i).Dart) :
    U.fillingEmbed h i ((U.filling i).edge d) = (U.gluedMap h).edge (U.fillingEmbed h i d) :=
  (U.edge_filling h i d).symm

theorem fillingEmbed_face (d : (U.filling i).Dart) (hd : (U.filling i).leftFace d ≠ (U.filling i).externalFace) :
    U.fillingEmbed h i ((U.filling i).face d) = (U.gluedMap h).face (U.fillingEmbed h i d) := by
  change U.dartEquiv h (.inr ⟨i, (U.filling i).face d⟩) =
    (U.gluedMap h).face (U.dartEquiv h (.inr ⟨i, d⟩))
  rw [U.gluedMap_face h, U.dartEquiv_inner h i ⟨d, hd⟩, U.face_filling,
    U.dartEquiv_inner h i ⟨(U.filling i).face d, by
      simpa only [PeelingD2.leftFace_face] using hd⟩]

theorem fillingEmbed_boundary :
    (U.filling i).boundary.map (U.fillingEmbed h i) =
      e.holes[i].map (across (T := m.toRootedMap) (T' := U.gluedMap h) (U.embed h)) := by
  apply List.ext_getElem
  · rw [List.length_map, List.length_map, length_boundary, U.perimeter]
  · intro j hl hr
    rw [List.getElem_map, List.getElem_map, getElem_boundary]
    let k : Fin e.holes[i].length := ⟨j, by simpa only [List.length_map] using hr⟩
    have houter : (U.outerEquiv i k).val =
        (U.filling i).edge (contour (U.filling i).toRootedMap j) := rfl
    have he := U.dartEquiv_outer h i k
    change U.fillingEmbed h i (U.outerEquiv i k).val = _ at he
    rw [houter, fillingEmbed_edge] at he
    apply (U.gluedMap h).edge.injective
    rw [he]
    change Sum.inl (holeSlotEquiv h ⟨i, k⟩).val =
      (U.gluedMap h).edge ((U.gluedMap h).edge
        (U.embed h (m.edge (holeDart e ⟨i, k⟩))))
    rw [(U.gluedMap h).edge_edge]
    exact (U.embed_of_mem h (holeSlotEquiv h ⟨i, k⟩).val.property).symm

/-- The prescribed filling is recovered along the corresponding cycle of
the glued exploration state. -/
theorem fillingEmbed_isFilling :
    IsFilling (e.holes[i].map (across (T := m.toRootedMap) (T' := U.gluedMap h) (U.embed h)))
      (U.filling i).toRootedMap := by
  have hi : 0 < (U.filling i).perimeter := by
    rw [U.perimeter]
    exact List.length_pos_iff.mpr (h.valid.nonempty _ (List.getElem_mem i.isLt))
  exact ⟨_, isFilling_of_embedding hi (U.fillingEmbed_injective h i)
    (U.fillingEmbed_boundary h i) (U.fillingEmbed_edge h i) (U.fillingEmbed_face h i)⟩

/-- If the glued rotation has genus zero, it realizes the reference
exploration and has the prescribed filling at each position. -/
theorem gluedBMap_realizes {A : EdgePeelingAlgorithm} {n : ℕ}
    (he : e = A.explore m n) (hp : (U.gluedMap h).IsFinitePlanar) :
    e.Same (A.explore (U.gluedBMap h hp) n) ∧
      (A.explore (U.gluedBMap h hp) n).holes[i.val]? =
        some (e.holes[i].map (across (T := m.toRootedMap) (T' := U.gluedMap h) (U.embed h))) ∧
      IsFilling (e.holes[i].map (across (T := m.toRootedMap) (T' := U.gluedMap h) (U.embed h)))
        (U.filling i).toRootedMap := by
  have hr := U.gluedBMap_replays (perimeter_pos m) he h hp n le_rfl
  have hh := congrArg (fun t : WithHoles m.toRootedMap =>
    imageState (m := m) (u := U.gluedBMap h hp) (U.embed h) t) he.symm
  rw [hr.trans hh]
  refine ⟨⟨U.embed h, (U.sideEmbedding h hp).image_iso subset_rfl le_rfl h⟩, ?_,
    U.fillingEmbed_isFilling h i⟩
  change (e.holes.map _)[i.val]? = _
  rw [List.getElem?_map, List.getElem?_eq_getElem i.isLt, Option.map_some]
  rfl

end GlueData

end GrowthFragmentationMartingales.P63
