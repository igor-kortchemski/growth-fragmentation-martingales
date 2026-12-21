/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.StepGeometry
public import GrowthFragmentationMartingales.Proofs.P63.HistoryLocality

public section

open Set Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.InfBoltzmann

open P63

private theorem imageState_eq_of_agree {m u : BMap} {e : WithHoles m.toRootedMap}
    {s : WithHoles u.toRootedMap} {f g : m.Dart → u.Dart} (hf : IsIso f e s)
    (hv : Valid e) (hfg : EqOn g f e.sides) :
    imageState g e = s := by
  apply state_ext
  · rw [hf.holes]
    apply List.map_congr_left
    intro c hc
    apply List.map_congr_left
    intro d hd
    exact congrArg u.edge (hfg (hv.right_side c hc d hd))
  · ext F
    change (∃ d ∈ e.sides, u.leftFace (g d) = F) ↔ F ∈ s.faces
    constructor
    · rintro ⟨d, hd, rfl⟩
      rw [hfg hd]
      exact hf.bijOn.mapsTo hd
    · intro hF
      have he : u.leftFace F.out = F := Quotient.out_eq F
      obtain ⟨d, hd, hdf⟩ := hf.bijOn.surjOn (show F.out ∈ s.sides by change u.leftFace F.out ∈ s.faces; rw [he]; exact hF)
      exact ⟨d, hd, by rw [hfg hd, hdf, he]⟩

private theorem peel_embedding_edge {m u : BMap} [Finite m.Dart] {e : WithHoles m.toRootedMap}
    (h : Frontier e) {f g : m.Dart → u.Dart} (H : SideEmbedding e f) (hfg : EqOn g f e.sides)
    {c : List m.Dart} {d : m.Dart} (hc : c ∈ e.holes) (hd : d ∈ c)
    (hg : g d = across f d) :
    ∀ a, IsGlued (edgePeel e d) a → g (m.edge a) = u.edge (g a) := by
  have hedge : g (m.edge d) = u.edge (g d) := by
    rw [hg, hfg (h.valid.right_side c hc d hd)]
    exact (u.edge_edge _).symm
  intro a ha
  rcases glued_after_peel_cases h hc hd ha with rfl | rfl | ha
  · exact hedge
  · rw [m.edge_edge, hedge, u.edge_edge]
  · rw [hfg ha.1, hfg ((isGlued_edge h a).mpr ha).1, H.edge a ha]

private theorem same_peel_of_extension {m u : BMap} [Finite m.Dart]
    {e : WithHoles m.toRootedMap} {s : WithHoles u.toRootedMap}
    (h : Frontier e) {f g : m.Dart → u.Dart} (hf : IsIso f e s) (hfg : EqOn g f e.sides)
    {c : List m.Dart} {d : m.Dart} (hc : c ∈ e.holes) (hd : d ∈ c)
    (H : SideEmbedding (edgePeel e d) g) :
    (edgePeel e d).Same (edgePeel s (across f d)) := by
  have hg := H.image_iso subset_rfl le_rfl (h.peel ⟨c, hc, hd⟩)
  have he := H.image_peel h ⟨c, hc, hd⟩ subset_rfl (h.peeled_glued ⟨c, hc, hd⟩)
  have hacross : across g d = across f d :=
    congrArg u.edge (hfg (h.valid.right_side c hc d hd))
  rw [he, imageState_eq_of_agree hf h.valid hfg, hacross] at hg
  exact ⟨g, hg⟩

/-- An identification with the same opposite frontier dart determines
the same successor history. -/
theorem same_peel_identification {m u : BMap} [Finite m.Dart]
    {e : WithHoles m.toRootedMap} {s : WithHoles u.toRootedMap}
    (h : Frontier e) {f : m.Dart → u.Dart} (hf : IsIso f e s)
    {c : List m.Dart} {d : m.Dart} (hc : c ∈ e.holes) (hd : d ∈ c)
    (hside : d ∈ e.sides) (hmatch : f d = across f d) :
    (edgePeel e d).Same (edgePeel s (across f d)) := by
  have hs : (edgePeel e d).sides = e.sides := by
    ext a
    change (m.leftFace a = m.leftFace d ∨ m.leftFace a ∈ e.faces) ↔ m.leftFace a ∈ e.faces
    exact ⟨fun h => h.elim (fun h => h.symm ▸ hside) id, Or.inr⟩
  apply same_peel_of_extension h hf (fun _ _ => rfl) hc hd
  refine ⟨by rw [hs]; exact hf.bijOn.injOn, hf.root, ?_, ?_⟩
  · rw [hs]
    exact hf.face
  · exact peel_embedding_edge h (sideEmbedding_of_isIso hf) (fun _ _ => rfl) hc hd hmatch

private theorem face_pow_mod {T : RootedMap} (d : T.Dart) (n : ℕ) :
    (T.face ^ (n % minimalPeriod T.face d)) d = (T.face ^ n) d := by
  simp only [Equiv.Perm.coe_pow, iterate_mod_minimalPeriod_eq]

/-- Discovery of an unexplored face of the same degree determines the
same successor history, even when the new face has identifications in
the unseen part of the map. -/
theorem same_peel_discovery {m u : BMap} [Finite m.Dart]
    {e : WithHoles m.toRootedMap} {s : WithHoles u.toRootedMap}
    (h : Frontier e) {f : m.Dart → u.Dart} (hf : IsIso f e s)
    {c : List m.Dart} {d : m.Dart} (hc : c ∈ e.holes) (hd : d ∈ c)
    (hnew : d ∉ e.sides) (hnew' : across f d ∉ s.sides)
    (hp : minimalPeriod m.face d = minimalPeriod u.face (across f d)) :
    (edgePeel e d).Same (edgePeel s (across f d)) := by
  classical
  let d' := across f d
  let g (a : m.Dart) : u.Dart :=
    if ha : m.leftFace a = m.leftFace d then
      (u.face ^ Classical.choose (exists_face_pow ha)) d'
    else f a
  have hold : EqOn g f e.sides := by
    intro a ha
    apply dite_eq_right
    intro he
    exact hnew (show m.leftFace d ∈ e.faces by rwa [← he])
  have hside (a : m.Dart) (ha : m.leftFace a = m.leftFace d) :
      u.leftFace (g a) = u.leftFace d' := by
    rw [show g a = _ from dite_eq_left ha, face_pow_leftFace]
  have hpow (j : ℕ) : g ((m.face ^ j) d) = (u.face ^ j) d' := by
    have ha := face_pow_leftFace d j
    let k := Classical.choose (exists_face_pow ha)
    have hk : k < minimalPeriod m.face d := (Classical.choose_spec (exists_face_pow ha)).1
    have hke : (m.face ^ k) d = (m.face ^ j) d := (Classical.choose_spec (exists_face_pow ha)).2
    have hpos : 0 < minimalPeriod m.face d := Nat.zero_lt_of_lt hk
    have he := orbit_injective d hk (Nat.mod_lt j hpos) (hke.trans (face_pow_mod d j).symm)
    change (if ha : m.leftFace ((m.face ^ j) d) = m.leftFace d then
      (u.face ^ Classical.choose (exists_face_pow ha)) d' else f ((m.face ^ j) d)) = _
    rw [dite_eq_left ha]
    change (u.face ^ k) d' = _
    rw [he, hp, face_pow_mod]
  have hgd : g d = d' := hpow 0
  apply same_peel_of_extension h hf hold hc hd
  refine ⟨?_, (hold h.valid.root_side).trans hf.root, ?_,
    peel_embedding_edge h (sideEmbedding_of_isIso hf) hold hc hd hgd⟩
  · intro a ha b hb hab
    rcases (show m.leftFace a = m.leftFace d ∨ a ∈ e.sides from ha) with ha | ha
    · rcases (show m.leftFace b = m.leftFace d ∨ b ∈ e.sides from hb) with hb | hb
      · obtain ⟨i, hi, rfl⟩ := exists_face_pow ha
        obtain ⟨j, hj, rfl⟩ := exists_face_pow hb
        rw [hpow, hpow] at hab
        have h := orbit_injective d' (hp ▸ hi) (hp ▸ hj) hab
        rw [h]
      · exfalso
        exact hnew' (show u.leftFace d' ∈ s.faces by
          rw [← hside a ha, hab, hold hb]
          exact hf.bijOn.mapsTo hb)
    · rcases (show m.leftFace b = m.leftFace d ∨ b ∈ e.sides from hb) with hb | hb
      · exfalso
        exact hnew' (show u.leftFace d' ∈ s.faces by
          rw [← hside b hb, ← hab, hold ha]
          exact hf.bijOn.mapsTo ha)
      · rw [hold ha, hold hb] at hab
        exact hf.bijOn.injOn ha hb hab
  · intro a ha
    rcases (show m.leftFace a = m.leftFace d ∨ a ∈ e.sides from ha) with ha | ha
    · obtain ⟨i, _, rfl⟩ := exists_face_pow ha
      rw [← Equiv.Perm.mul_apply, ← pow_succ', hpow, hpow, pow_succ', Equiv.Perm.mul_apply]
    · rw [hold ha, hold (face_mem_sides.mpr ha), hf.face a ha]

end GrowthFragmentationMartingales.InfBoltzmann
