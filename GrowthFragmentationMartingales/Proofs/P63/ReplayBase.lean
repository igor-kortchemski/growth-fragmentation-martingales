/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.GlueDarts

@[expose] public section

open Function Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.P63

variable {m u : BMap} {e s : WithHoles m.toRootedMap} {f : m.Dart → u.Dart}

theorem state_ext {T : RootedMap} {s t : WithHoles T}
    (hh : s.holes = t.holes) (hf : s.faces = t.faces) : s = t := by
  cases s
  cases t
  cases hh
  cases hf
  rfl

/-- The explored face rotations and already glued edges embed in a completion.
The embedding need only be injective on the explored sides. -/
structure SideEmbedding (e : WithHoles m.toRootedMap) (f : m.Dart → u.Dart) : Prop where
  inj : InjOn f e.sides
  root : f (m.edge m.root) = u.edge u.root
  face : ∀ d ∈ e.sides, f (m.face d) = u.face (f d)
  edge : ∀ d, IsGlued e d → f (m.edge d) = u.edge (f d)

/-- Transport the explored faces and ordered frontier into a completion. -/
noncomputable def imageState (f : m.Dart → u.Dart) (s : WithHoles m.toRootedMap) :
    WithHoles u.toRootedMap where
  faces := {F | ∃ d ∈ s.sides, u.leftFace (f d) = F}
  holes := s.holes.map (List.map (across f))

theorem SideEmbedding.map_face_pow (h : SideEmbedding e f) {d : m.Dart}
    (hd : d ∈ e.sides) (n : ℕ) :
    f ((m.face ^ n) d) = (u.face ^ n) (f d) := by
  have hm (n : ℕ) : (m.face ^ n) d ∈ e.sides := by
    induction n with
    | zero => exact hd
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact face_mem_sides.mpr ih
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ' u.face, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      h.face _ (hm n), ih]

private theorem leftFace_pow {T : RootedMap} (d : T.Dart) (n : ℕ) :
    T.leftFace ((T.face ^ n) d) = T.leftFace d :=
  Quotient.sound (Equiv.Perm.sameCycle_pow_right.mpr (.refl _ _)).symm

/-- The sides of the transported state are precisely the images of the
original explored sides. -/
theorem SideEmbedding.image_sides (h : SideEmbedding e f) (hs : s.faces ⊆ e.faces) :
    (imageState f s).sides = f '' s.sides := by
  ext d
  constructor
  · intro hd
    obtain ⟨a, ha, he⟩ := hd
    obtain ⟨n, _, hn⟩ := exists_face_pow (m := u) he.symm
    refine ⟨(m.face ^ n) a, ?_, (h.map_face_pow (hs ha) n).trans hn⟩
    change m.leftFace ((m.face ^ n) a) ∈ s.faces
    rwa [leftFace_pow]
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfl⟩

theorem SideEmbedding.image_mem_iff (h : SideEmbedding e f) (hs : s.faces ⊆ e.faces)
    {d : m.Dart} (hd : d ∈ e.sides) :
    f d ∈ (imageState f s).sides ↔ d ∈ s.sides := by
  rw [h.image_sides hs]
  constructor
  · rintro ⟨a, ha, he⟩
    exact h.inj (hs ha) hd he ▸ ha
  · exact fun ha => ⟨d, ha, rfl⟩

/-- An embedding of a terminal state restricts to an isomorphism into every
transported prefix whose glued edges persist in the terminal state. -/
theorem SideEmbedding.image_iso [Finite m.Dart] (h : SideEmbedding e f)
    (hs : s.faces ⊆ e.faces) (hg : IsGlued s ≤ IsGlued e) (hf : Frontier s) :
    WithHoles.IsIso f s (imageState f s) := by
  refine ⟨?_, h.root, fun d hd => h.face d (hs hd), ?_, rfl⟩
  · rw [h.image_sides hs]
    exact (h.inj.mono (show s.sides ⊆ e.sides from fun _ hd => hs hd)).bijOn_image
  · intro d hd hn
    apply h.edge
    apply hg
    apply (isGlued_iff hf hd).mpr
    rintro hmem
    obtain ⟨q, hq, hdq⟩ := List.mem_flatten.mp hmem
    exact hn q hq hdq

theorem SideEmbedding.period (h : SideEmbedding e f) {d : m.Dart} (hd : d ∈ e.sides) :
    minimalPeriod m.face d = minimalPeriod u.face (f d) := by
  have hperiod (n : ℕ) :
      IsPeriodicPt m.face n d ↔ IsPeriodicPt u.face n (f d) := by
    change m.face^[n] d = d ↔ u.face^[n] (f d) = f d
    rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow, ← h.map_face_pow hd]
    refine ⟨congrArg f, h.inj ?_ hd⟩
    change m.leftFace ((m.face ^ n) d) ∈ e.faces
    rwa [leftFace_pow]
  exact Nat.dvd_antisymm ((hperiod _).mpr (isPeriodicPt_minimalPeriod u.face (f d))).minimalPeriod_dvd
    ((hperiod _).mp (isPeriodicPt_minimalPeriod m.face d)).minimalPeriod_dvd

theorem perimeter_pos (T : BMap) : 0 < T.perimeter := by
  have hf : {d : T.Dart | T.leftFace d = T.externalFace}.Finite :=
    (T.face_finite (T.edge T.root)).subset fun d hd => (Quotient.exact hd).symm
  exact (Set.ncard_pos hf).mpr ⟨T.edge T.root, rfl⟩

/-- The initial state in the completion is the image of the reference
initial state. -/
theorem SideEmbedding.image_start (h : SideEmbedding e f) (he : m.externalFace ∈ e.faces) :
    imageState f (WithHoles.start m.toRootedMap) = WithHoles.start u.toRootedMap := by
  have hm (d : m.Dart) (hd : m.leftFace d = m.externalFace) :
      u.leftFace (f d) = u.externalFace := by
    obtain ⟨n, _, rfl⟩ := exists_face_pow (m := m) (d := m.edge m.root) hd
    rw [h.map_face_pow he, h.root, leftFace_pow]
    rfl
  have hs : (WithHoles.start m.toRootedMap).faces ⊆ e.faces := by
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact he
  have heq : (imageState f (WithHoles.start m.toRootedMap)).sides =
      (WithHoles.start u.toRootedMap).sides := by
    rw [h.image_sides hs]
    have hF : (imageState f (WithHoles.start m.toRootedMap)).faces = {u.externalFace} := by
      ext F
      constructor
      · rintro ⟨d, hd, heq⟩
        exact Set.mem_singleton_iff.mpr (heq.symm.trans (hm d (Set.mem_singleton_iff.mp hd)))
      · intro hF
        exact ⟨m.edge m.root, Set.mem_singleton _, (congrArg u.leftFace h.root).trans
          (Set.mem_singleton_iff.mp hF).symm⟩
    rw [← h.image_sides hs]
    exact congrArg (fun t => {d | u.leftFace d ∈ t}) hF
  have hper : m.perimeter = u.perimeter := by
    have hb : BijOn f (WithHoles.start m.toRootedMap).sides
        (WithHoles.start u.toRootedMap).sides := by
      rw [← heq, h.image_sides hs]
      exact (h.inj.mono (show (WithHoles.start m.toRootedMap).sides ⊆ e.sides from fun _ hd => hs hd)).bijOn_image
    exact hb.ncard_eq
  have hcont (k : ℕ) :
      f (m.edge (contour m.toRootedMap k)) = u.edge (contour u.toRootedMap k) := by
    induction k with
    | zero => exact h.root
    | succ k ih =>
      apply u.face.injective
      rw [face_edge_contour, ← h.face, face_edge_contour, ih]
      change m.leftFace (m.edge (contour m.toRootedMap (k + 1))) ∈ e.faces
      rw [external_edge_contour (perimeter_pos m)]
      exact he
  apply state_ext
  · change [m.boundary.map (across f)] = [u.boundary]
    congr 1
    apply List.ext_getElem
    · rw [List.length_map, length_boundary, length_boundary, hper]
    · intro k hk hk'
      rw [List.getElem_map, getElem_boundary, getElem_boundary]
      change u.edge (f (m.edge (contour m.toRootedMap k))) = contour u.toRootedMap k
      rw [hcont, u.edge_edge]
  · ext F
    constructor
    · rintro ⟨d, hd, heq⟩
      exact Set.mem_singleton_iff.mpr (heq.symm.trans (hm d (Set.mem_singleton_iff.mp hd)))
    · intro hF
      exact ⟨m.edge m.root, Set.mem_singleton _, (congrArg u.leftFace h.root).trans
        (Set.mem_singleton_iff.mp hF).symm⟩

end GrowthFragmentationMartingales.P63
