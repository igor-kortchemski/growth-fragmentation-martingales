/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.Replay

@[expose] public section

open Function Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.P63

variable {m : BMap} {e : WithHoles m.toRootedMap}

private theorem minimalPeriod_of_embedding {α β : Type*} {g : α → β}
    (hi : Injective g) {x : α → α} {y : β → β} (h : Semiconj g x y) (a : α) :
    minimalPeriod x a = minimalPeriod y (g a) := by
  have hp (n : ℕ) : IsPeriodicPt x n a ↔ IsPeriodicPt y n (g a) := by
    change x^[n] a = a ↔ y^[n] (g a) = g a
    rw [← h.iterate_right n a, hi.eq_iff]
  exact Nat.dvd_antisymm ((hp _).mpr (isPeriodicPt_minimalPeriod y (g a))).minimalPeriod_dvd
    ((hp _).mp (isPeriodicPt_minimalPeriod x a)).minimalPeriod_dvd

namespace GlueData

variable (U : GlueData e)

private theorem face_exposed_semiconj :
    Semiconj (Sum.inl : e.sides → U.Dart) (exposedFace (e := e)) U.face :=
  fun _ => rfl

private theorem face_filling_semiconj (i : Fin e.holes.length) :
    Semiconj (fun d : U.Inner i => (Sum.inr ⟨i, d⟩ : U.Dart)) (U.innerFace i) U.face :=
  fun _ => rfl

private theorem filling_tag_inj (i : Fin e.holes.length) :
    Injective (fun d : U.Inner i => (Sum.inr ⟨i, d⟩ : U.Dart)) :=
  fun _ _ he => eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj he)).2

/-- All faces of the glued system have even degree. -/
theorem gluedMap_even_degree [Finite m.Dart] (h : Frontier e) [∀ i, Finite (U.filling i).Dart]
    (d : (U.gluedMap h).Dart) : Even (minimalPeriod (U.gluedMap h).face d) := by
  rw [U.gluedMap_face h]
  rcases d with d | ⟨i, d⟩
  · rw [← minimalPeriod_of_embedding Sum.inl_injective U.face_exposed_semiconj d]
    rw [minimalPeriod_of_embedding Subtype.val_injective
      (show Semiconj Subtype.val (exposedFace (e := e)) m.face from fun _ => rfl)]
    exact m.even_degree d.val
  · rw [← minimalPeriod_of_embedding (U.filling_tag_inj i) (U.face_filling_semiconj i) d]
    rw [minimalPeriod_of_embedding Subtype.val_injective
      (show Semiconj Subtype.val (U.innerFace i) (U.filling i).face from fun _ => rfl)]
    exact (U.filling i).even_degree d.val

/-- The glued rotation system, when the Euler identity has been established. -/
noncomputable abbrev gluedBMap [Finite m.Dart] (h : Frontier e) [∀ i, Finite (U.filling i).Dart]
    (hp : (U.gluedMap h).IsFinitePlanar) : BMap where
  toRootedMap := U.gluedMap h
  planar r := ⟨_, hp, Counting.agreeUpTo_self _ r⟩
  face_finite _ := Set.toFinite _
  even_degree := U.gluedMap_even_degree h

/-- Embed the exposed sides in the glued system. The function is total so it
can be passed to the frozen isomorphism and algorithm interfaces. -/
noncomputable def embed [Finite m.Dart] (h : Frontier e) (d : m.Dart) : U.Dart :=
  if hd : d ∈ e.sides then .inl ⟨d, hd⟩ else U.root h

theorem embed_of_mem [Finite m.Dart] (h : Frontier e) {d : m.Dart} (hd : d ∈ e.sides) :
    U.embed h d = .inl ⟨d, hd⟩ :=
  dite_eq_left hd

/-- The exposed sides embed in the glued system with their face order and
existing edge identifications. -/
theorem sideEmbedding [Finite m.Dart] (h : Frontier e) [∀ i, Finite (U.filling i).Dart]
    (hp : (U.gluedMap h).IsFinitePlanar) :
    SideEmbedding (u := U.gluedBMap h hp) e (U.embed h) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha b hb he
    rw [U.embed_of_mem h ha, U.embed_of_mem h hb] at he
    exact congrArg Subtype.val (Sum.inl.inj he)
  · rw [U.embed_of_mem h h.valid.external]
    exact (U.edge_root h).symm
  · intro a ha
    rw [U.embed_of_mem h ha, U.embed_of_mem h (face_mem_sides.mpr ha)]
    rw [show (U.gluedBMap h hp).face = U.face from U.gluedMap_face h]
    exact (U.face_exposed ⟨a, ha⟩).symm
  · intro a ha
    rw [U.embed_of_mem h ha.1, U.embed_of_mem h ((isGlued_edge h a).mpr ha).1]
    exact (U.edge_glued h ⟨a, ha⟩).symm

/-- The exposed root face of a planar completion has the original perimeter. -/
theorem gluedBMap_perimeter [Finite m.Dart] (h : Frontier e) [∀ i, Finite (U.filling i).Dart]
    (hp : (U.gluedMap h).IsFinitePlanar) :
    (U.gluedBMap h hp).perimeter = m.perimeter := by
  have hr := U.sideEmbedding h hp
  have he := hr.image_start h.valid.external
  have hs : (WithHoles.start m.toRootedMap).faces ⊆ e.faces := by
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact h.valid.external
  have hb : BijOn (U.embed h) (WithHoles.start m.toRootedMap).sides
      (WithHoles.start (U.gluedBMap h hp).toRootedMap).sides := by
    rw [← he, hr.image_sides hs]
    exact (hr.inj.mono (show (WithHoles.start m.toRootedMap).sides ⊆ e.sides from
      fun _ hx => hs hx)).bijOn_image
  exact hb.ncard_eq.symm

/-- A planar completion made by gluing replays the reference exploration. -/
theorem gluedBMap_replays [Finite m.Dart] [∀ i, Finite (U.filling i).Dart]
    {A : EdgePeelingAlgorithm} {n : ℕ} (hm : 0 < m.perimeter)
    (he : e = A.explore m n) (h : Frontier e) (hp : (U.gluedMap h).IsFinitePlanar) :
    ∀ k ≤ n, A.explore (U.gluedBMap h hp) k = imageState (U.embed h) (A.explore m k) := by
  subst e
  exact replay_image A hm (U.sideEmbedding h hp)

end GlueData

end GrowthFragmentationMartingales.P63
