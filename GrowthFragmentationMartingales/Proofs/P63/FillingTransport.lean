/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.GlueMatch
public import PlanarMapsGrowthFragmentations.Counting.RootStepTransport

@[expose] public section

open Set Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.Counting
open WithHoles

namespace GrowthFragmentationMartingales.P63

/-- Turn the project's propositional rooted isomorphism into a dart isomorphism. -/
theorem nonempty_mapIso {m u : BMap} (h : m.Iso u) :
    Nonempty (MapIso m.toRootedMap u.toRootedMap) := by
  obtain ⟨f, hr, hf⟩ := h
  exact ⟨⟨f, hr, fun d => (hf d).1, fun d => (hf d).2⟩⟩

theorem bMap_iso {m u : BMap} (f : MapIso m.toRootedMap u.toRootedMap) : m.Iso u :=
  ⟨f.darts, f.root, fun d => ⟨f.edge d, f.vertex d⟩⟩

/-- Reverse a rooted dart isomorphism. -/
def reverseMapIso {T U : RootedMap} (f : MapIso T U) : MapIso U T where
  darts := f.darts.symm
  root := f.darts.symm_apply_eq.mpr f.root.symm
  edge d := f.darts.symm_apply_eq.mpr (by rw [f.edge, Equiv.apply_symm_apply])
  vertex d := f.darts.symm_apply_eq.mpr (by rw [f.vertex, Equiv.apply_symm_apply])

/-- Compose two rooted dart isomorphisms. -/
def compMapIso {T U V : RootedMap} (f : MapIso T U) (g : MapIso U V) : MapIso T V where
  darts := f.darts.trans g.darts
  root := by simp only [Equiv.trans_apply, f.root, g.root]
  edge d := by simp only [Equiv.trans_apply, f.edge, g.edge]
  vertex d := by simp only [Equiv.trans_apply, f.vertex, g.vertex]

/-- Changing the rooted isomorphism representative of a filling preserves
the filling property. -/
theorem filling_of_sourceIso {T U V : RootedMap} {c : List T.Dart} (f : MapIso U V)
    (h : IsFilling c V) : IsFilling c U := by
  obtain ⟨g, hb, hi, hj, hf, he⟩ := h
  have hm (d : U.Dart) : d ∈ U.boundary ↔ f.darts d ∈ V.boundary := by
    rw [← RootStep.map_boundary f]
    exact (List.mem_map_of_injective f.darts.injective).symm
  have hI : MapsTo f.darts {d | U.leftFace d ≠ U.externalFace}
      {d | V.leftFace d ≠ V.externalFace} := fun d hd => (f.external_iff d).not.mp hd
  have hJ : MapsTo f.darts ({d | U.leftFace d ≠ U.externalFace} ∪ {d | d ∈ U.boundary})
      ({d | V.leftFace d ≠ V.externalFace} ∪ {d | d ∈ V.boundary}) :=
    fun d hd => hd.imp (hI ·) ((hm d).mp ·)
  refine ⟨g ∘ f.darts, by rw [← List.map_map, RootStep.map_boundary f, hb],
    ⟨fun d hd => hi.mapsTo (hI hd), ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a ha b hb heq
    exact f.darts.injective (hi.injOn (hI ha) (hI hb) heq)
  · intro a ha
    obtain ⟨b, hb, heq⟩ := hi.surjOn ha
    obtain ⟨c, rfl⟩ := f.darts.surjective b
    exact ⟨c, (f.external_iff c).not.mpr hb, heq⟩
  · intro a ha b hb heq
    exact f.darts.injective (hj (hJ ha) (hJ hb) heq)
  · intro d hd
    change g (f.darts (U.face d)) = _
    rw [f.face]
    exact hf _ (hI hd)
  · intro d hd hd'
    change g (f.darts (U.edge d)) = _
    rw [f.edge]
    have hh := hJ hd'
    rw [f.edge] at hh
    exact he _ (hJ hd) hh

private theorem map_inside_forward {T V : RootedMap} (f : MapIso T V)
    (c : List T.Dart) {F : T.Face} (h : F ∈ T.inside c) :
    f.faces F ∈ V.inside (c.map f.darts) := by
  obtain ⟨d, hd, he, hF⟩ := h
  have hm (x : T.Dart) : f.darts x ∈ c.map f.darts ↔ x ∈ c :=
    List.mem_map_of_injective f.darts.injective
  refine ⟨f.darts d, (hm d).mpr hd, by rw [← f.edge]; exact (hm _).not.mpr he, ?_⟩
  rw [← f.faces_leftFace]
  induction hF with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨a, rfl, rfl, ha, ha'⟩ := hs
    exact ih.tail ⟨f.darts a, (f.faces_leftFace a).symm,
      by rw [← f.edge, f.faces_leftFace], (hm a).not.mpr ha,
      by rw [← f.edge]; exact (hm _).not.mpr ha'⟩

private theorem map_inside {T V : RootedMap} (f : MapIso T V) (c : List T.Dart) (d : T.Dart) :
    V.leftFace (f.darts d) ∈ V.inside (c.map f.darts) ↔ T.leftFace d ∈ T.inside c := by
  constructor
  · intro h
    have hh := map_inside_forward (reverseMapIso f) _ h
    change T.leftFace (f.darts.symm (f.darts d)) ∈
      T.inside ((c.map f.darts).map f.darts.symm) at hh
    simpa [List.map_map, Function.comp_def] using hh
  · intro h
    exact map_inside_forward f c h

/-- Changing the ambient representative transports both the boundary and
its filling in the induced dart order. -/
theorem filling_of_ambientIso {T V U : RootedMap} {c : List T.Dart} (f : MapIso T V)
    (h : IsFilling c U) : IsFilling (c.map f.darts) U := by
  obtain ⟨g, hb, hi, hj, hf, he⟩ := h
  refine ⟨f.darts ∘ g, by rw [← List.map_map, hb], ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact fun d hd => (map_inside f c (g d)).mpr (hi.mapsTo hd)
  · exact fun _ ha _ hb' he => hi.injOn ha hb' (f.darts.injective he)
  · intro d hd
    obtain ⟨a, rfl⟩ := f.darts.surjective d
    obtain ⟨b, hb, rfl⟩ := hi.surjOn ((map_inside f c a).mp hd)
    exact ⟨b, hb, rfl⟩
  · exact fun _ ha _ hb' he => hj ha hb' (f.darts.injective he)
  · intro d hd
    change f.darts (g (U.face d)) = _
    rw [hf d hd, f.face]
    rfl
  · intro d hd hd'
    change f.darts (g (U.edge d)) = _
    rw [he d hd hd', f.edge]
    rfl

/-- A rooted isomorphism of completions composes with the explored-side
embedding of the reference. -/
theorem SideEmbedding.compMapIso {m u v : BMap} {e : WithHoles m.toRootedMap}
    {f : m.Dart → u.Dart} (h : SideEmbedding e f) (F : MapIso u.toRootedMap v.toRootedMap) :
    SideEmbedding e (F.darts ∘ f) := by
  refine ⟨F.darts.injective.comp_injOn h.inj, ?_, ?_, ?_⟩
  · simp only [comp_apply, h.root, F.edge, F.root]
  · intro d hd
    simp only [comp_apply, h.face d hd, F.face]
  · intro d hd
    simp only [comp_apply, h.edge d hd, F.edge]

theorem across_compMapIso {m u v : BMap} (F : MapIso u.toRootedMap v.toRootedMap)
    (f : m.Dart → u.Dart) (d : m.Dart) :
    across (T := m.toRootedMap) (T' := v.toRootedMap) (F.darts ∘ f) d =
      F.darts (across (T := m.toRootedMap) (T' := u.toRootedMap) f d) := by
  simp only [across, comp_apply, F.edge]

end GrowthFragmentationMartingales.P63
