/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.HistoryLocality
public import GrowthFragmentationMartingales.Proofs.P63.FillingTransport

@[expose] public section

open Set Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles UIPT
open scoped Classical

namespace GrowthFragmentationMartingales.P63

/-- Darts on which the filling embedding has prescribed values. -/
def FillingCore (t : RootedMap) : Set t.Dart :=
  {d | t.leftFace d ≠ t.externalFace ∨ d ∈ t.boundary}

private theorem map_boundary_mem {t u : RootedMap} {c : List u.Dart} {g : t.Dart → u.Dart}
    (h : IsFillingVia c t g) {d : t.Dart} (hd : d ∈ t.boundary) : g d ∈ c := by
  rw [← h.1]
  exact List.mem_map.mpr ⟨d, hd, rfl⟩

private theorem close_fillingDart (t : BMap) (d : t.Dart) :
    ∃ r : ℕ, ∀ (u : RootedMap) (b : ℕ) {c : List u.Dart} (g : t.Dart → u.Dart),
      IsFillingVia c t.toRootedMap g → (∀ a ∈ c, a ∈ near u b) →
      d ∈ FillingCore t.toRootedMap → g d ∈ near u (b + r) := by
  have Hb (a : t.Dart) (ha : a ∈ t.boundary) :
      ∃ r : ℕ, ∀ (u : RootedMap) (b : ℕ) {c : List u.Dart} (g : t.Dart → u.Dart),
        IsFillingVia c t.toRootedMap g → (∀ z ∈ c, z ∈ near u b) →
        a ∈ FillingCore t.toRootedMap → g a ∈ near u (b + r) :=
    ⟨0, fun u b c g h hc _ => by simpa only [add_zero] using hc _ (map_boundary_mem h ha)⟩
  apply dart_induction (P := fun d =>
    ∃ r : ℕ, ∀ (u : RootedMap) (b : ℕ) {c : List u.Dart} (g : t.Dart → u.Dart),
      IsFillingVia c t.toRootedMap g → (∀ a ∈ c, a ∈ near u b) →
      d ∈ FillingCore t.toRootedMap → g d ∈ near u (b + r))
  · exact Hb t.root ((boundary_mem (perimeter_pos t) _).mpr rfl)
  · intro a ha
    by_cases hcore : a ∈ FillingCore t.toRootedMap
    · obtain ⟨r, hr⟩ := ha
      refine ⟨r + 1, fun u b c g h hc hd => ?_⟩
      rw [h.2.2.2.2 a hcore hd, ← Nat.add_assoc]
      exact edge_near_succ (hr u b g h hc hcore)
    · apply Hb
      exact (boundary_mem (perimeter_pos t) _).mpr (by
        rw [t.edge_edge]
        exact not_not.mp (fun hn => hcore (Or.inl hn)))
  · intro a ha
    by_cases hi : t.leftFace a = t.externalFace
    · refine ⟨0, fun u b c g h hc hd => ?_⟩
      have hb : t.face a ∈ t.boundary := hd.resolve_left (by
        rw [leftFace_face]
        exact not_not_intro hi)
      simpa only [add_zero] using hc _ (map_boundary_mem h hb)
    · obtain ⟨r, hr⟩ := ha
      refine ⟨r + 1, fun u b c g h hc _ => ?_⟩
      rw [h.2.2.2.1 a hi, ← Nat.add_assoc]
      exact vertex_near (edge_near_succ (hr u b g h hc (Or.inl hi)))

/-- The prescribed darts of any embedding of a fixed finite filling lie
within a uniformly bounded distance of the ball containing its boundary. -/
theorem finiteFilling_core_near (t : BMap) [Finite t.Dart] :
    ∃ r : ℕ, ∀ (u : RootedMap) (b : ℕ) {c : List u.Dart} (g : t.Dart → u.Dart),
      IsFillingVia c t.toRootedMap g → (∀ a ∈ c, a ∈ near u b) →
      MapsTo g (FillingCore t.toRootedMap) (near u (b + r)) := by
  choose r hr using close_fillingDart t
  let : Fintype t.Dart := Fintype.ofFinite _
  refine ⟨Finset.univ.sup r, fun u b c g h hc d hd => ?_⟩
  exact near_mono (Nat.add_le_add_left (Finset.le_sup (f := r) (Finset.mem_univ d)) b)
    (hr d u b g h hc hd)

private theorem inner_mem_core {t : RootedMap} {d : t.Dart}
    (hd : t.leftFace d ≠ t.externalFace) : d ∈ FillingCore t := Or.inl hd

/-- A ball containing all prescribed darts and their opposite darts
transports a finite filling with its ordered boundary. -/
theorem fillingVia_of_ballIso {t u v : BMap} {r : ℕ}
    (F : BallIso (r + 1) u.toRootedMap v.toRootedMap) {c : List u.Dart} {g : t.Dart → u.Dart}
    (h : IsFillingVia c t.toRootedMap g)
    (hn : MapsTo g (FillingCore t.toRootedMap) (near u.toRootedMap r)) :
    IsFillingVia (c.map F.darts) t.toRootedMap (F.darts ∘ g) := by
  let k := F.darts ∘ g
  let I : Set t.Dart := {d | t.leftFace d ≠ t.externalFace}
  have hb : t.boundary.map k = c.map F.darts := by
    rw [← List.map_map, h.1]
  have hnear (d : t.Dart) (hd : d ∈ FillingCore t.toRootedMap) :
      g d ∈ near u.toRootedMap (r + 1) := near_mono (Nat.le_succ r) (hn hd)
  have mapEdge (d : t.Dart) (hd : d ∈ FillingCore t.toRootedMap)
      (hd' : t.edge d ∈ FillingCore t.toRootedMap) : k (t.edge d) = v.edge (k d) := by
    change F.darts (g (t.edge d)) = _
    rw [h.2.2.2.2 d hd hd']
    exact Proposition3Infinite.edge_map F (hnear d hd) (edge_near_succ (hn hd))
  have hf (d : t.Dart) (hd : d ∈ I) : k (t.face d) = v.face (k d) := by
    change F.darts (g (t.face d)) = _
    rw [h.2.2.2.1 d hd]
    change F.darts (u.vertex (u.edge (g d))) = v.vertex (v.edge (F.darts (g d)))
    have hh := edge_near_succ (hn (inner_mem_core hd))
    rw [F.vertex _ hh, Proposition3Infinite.edge_map F (hnear d (inner_mem_core hd)) hh]
  have hi : InjOn k (FillingCore t.toRootedMap) := fun d hd e heq hk =>
    h.2.2.1 hd heq (F.bij.injOn (hnear d hd) (hnear e heq) hk)
  have hcnear (d : u.Dart) (hd : d ∈ c) : d ∈ near u.toRootedMap r := by
    rw [← h.1] at hd
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
    exact hn (Or.inr ha)
  have hm (d : u.Dart) (hd : d ∈ near u.toRootedMap (r + 1)) :
      F.darts d ∈ c.map F.darts ↔ d ∈ c := by
    constructor
    · intro heq
      obtain ⟨a, ha, hae⟩ := List.mem_map.mp heq
      exact F.bij.injOn (near_mono (Nat.le_succ r) (hcnear a ha)) hd hae ▸ ha
    · exact fun hm => List.mem_map.mpr ⟨d, hm, rfl⟩
  have hface (d : t.Dart) (hd : d ∈ I) (a : v.Dart) (ha : v.leftFace a = v.leftFace (k d)) :
      ∃ d' ∈ I, k d' = a := by
    obtain ⟨n, _, hn⟩ := exists_face_pow (m := v) ha
    have H (n : ℕ) : ∃ d' ∈ I, k d' = (v.face ^ n) (k d) := by
      induction n with
      | zero => exact ⟨d, hd, rfl⟩
      | succ n ih =>
        obtain ⟨a, ha, hka⟩ := ih
        refine ⟨t.face a, by simpa only [I, mem_ofPred_eq, leftFace_face] using ha, ?_⟩
        rw [hf _ ha, hka, pow_succ', Equiv.Perm.mul_apply]
    rw [← hn]
    exact H n
  have hroot (d : u.Dart) (hd : d ∈ c) (hd' : u.edge d ∉ c) :
      ∃ a ∈ I, g a = d := h.2.1.surjOn (leftFace_mem_inside hd hd')
  have liftFace (i : t.Dart) (hi : i ∈ I) (d : u.Dart)
      (hd : u.leftFace d = u.leftFace (g i)) :
      v.leftFace (F.darts d) = v.leftFace (k i) := by
    obtain ⟨n, _, hn⟩ := exists_face_pow (m := u) hd
    have H (n : ℕ) : ∃ a ∈ I, g a = (u.face ^ n) (g i) ∧ v.leftFace (k a) = v.leftFace (k i) := by
      induction n with
      | zero => exact ⟨i, hi, rfl, rfl⟩
      | succ n ih =>
        obtain ⟨a, ha, hag, hav⟩ := ih
        refine ⟨t.face a, by simpa only [I, mem_ofPred_eq, leftFace_face] using ha, ?_, ?_⟩
        · rw [h.2.2.2.1 _ ha, hag, pow_succ', Equiv.Perm.mul_apply]
        · rw [hf _ ha, leftFace_face, hav]
    obtain ⟨a, _, hag, hav⟩ := H n
    rw [hn] at hag
    exact (congrArg (fun z => v.leftFace (F.darts z)) hag).symm.trans hav
  have hfwd (d : u.Dart) (hd : u.leftFace d ∈ u.inside c) :
      v.leftFace (F.darts d) ∈ v.inside (c.map F.darts) := by
    obtain ⟨a, ha, he, hpath⟩ := hd
    let R : u.Face → u.Face → Prop := fun E G =>
      ∃ b, u.leftFace b = E ∧ u.leftFace (u.edge b) = G ∧ b ∉ c ∧ u.edge b ∉ c
    have H (E : u.Face) (hE : Relation.ReflTransGen R (u.leftFace a) E) :
        ∀ d : u.Dart, u.leftFace d = E → v.leftFace (F.darts d) ∈ v.inside (c.map F.darts) := by
      induction hE with
      | refl =>
        intro d hd
        obtain ⟨i, hi, hgi⟩ := hroot a ha he
        rw [liftFace i hi d (hd.trans (congrArg u.leftFace hgi).symm)]
        change v.leftFace (F.darts (g i)) ∈ _
        rw [hgi]
        refine leftFace_mem_inside (List.mem_map.mpr ⟨a, ha, rfl⟩) ?_
        rw [← Proposition3Infinite.edge_map F (near_mono (Nat.le_succ r) (hcnear a ha))
          (edge_near_succ (hcnear a ha)), hm _ (edge_near_succ (hcnear a ha))]
        exact he
      | @tail E G p hstep ih =>
        obtain ⟨d, hde, hdg, hd, hedge⟩ := hstep
        intro z hz
        obtain ⟨i, hi, hgi⟩ := h.2.1.surjOn (show u.leftFace d ∈ u.inside c from
          ⟨a, ha, he, hde ▸ p⟩)
        have hie : t.edge i ∈ I := by
          by_contra H
          exact hd (hgi ▸ map_boundary_mem h
            ((boundary_mem (perimeter_pos t) _).mpr (not_not.mp H)))
        have hge := h.2.2.2.2 i (Or.inl hi) (Or.inl hie)
        rw [hgi] at hge
        rw [liftFace (t.edge i) hie z (hz.trans (hdg.symm.trans (congrArg u.leftFace hge).symm))]
        rw [mapEdge i (Or.inl hi) (Or.inl hie)]
        apply leftFace_edge_mem_inside
        · change v.leftFace (F.darts (g i)) ∈ _
          rw [hgi]
          exact ih d hde
        · change F.darts (g i) ∉ _
          rw [hm _ (hnear i (Or.inl hi)), hgi]
          exact hd
        · rw [← mapEdge i (Or.inl hi) (Or.inl hie)]
          change F.darts (g (t.edge i)) ∉ _
          rw [hm _ (hnear (t.edge i) (Or.inl hie)), hge]
          exact hedge
    exact H _ hpath d rfl
  have hsurj (d : v.Dart) (hd : v.leftFace d ∈ v.inside (c.map F.darts)) :
      ∃ i ∈ I, k i = d := by
    obtain ⟨a, ha, he, hpath⟩ := hd
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    have hea : u.edge a' ∉ c := by
      intro hmem
      apply he
      exact (Proposition3Infinite.edge_map F (near_mono (Nat.le_succ r) (hcnear a' ha'))
        (edge_near_succ (hcnear a' ha'))) ▸ List.mem_map.mpr ⟨_, hmem, rfl⟩
    obtain ⟨i, hi, hgi⟩ := hroot a' ha' hea
    let R : v.Face → v.Face → Prop := fun E G =>
      ∃ b, v.leftFace b = E ∧ v.leftFace (v.edge b) = G ∧
        b ∉ c.map F.darts ∧ v.edge b ∉ c.map F.darts
    have H (E : v.Face) (hpath : Relation.ReflTransGen R (v.leftFace (F.darts a')) E) :
        ∃ i ∈ I, v.leftFace (k i) = E := by
      induction hpath with
      | refl => exact ⟨i, hi, congrArg v.leftFace (congrArg F.darts hgi)⟩
      | @tail E G p hstep ih =>
        obtain ⟨b, hb, hbe, hbc, _⟩ := hstep
        obtain ⟨j, hj, hjE⟩ := ih
        obtain ⟨j', hj', hkj⟩ := hface j hj b (hb.trans hjE.symm)
        have hje : t.edge j' ∈ I := by
          by_contra H
          exact hbc (hkj ▸ (List.mem_map.mpr ⟨g j',
            map_boundary_mem h ((boundary_mem (perimeter_pos t) _).mpr (not_not.mp H)), rfl⟩))
        exact ⟨t.edge j', hje, by rw [mapEdge _ (Or.inl hj') (Or.inl hje), hkj, hbe]⟩
    obtain ⟨i, hi, hvi⟩ := H _ hpath
    exact hface i hi d hvi.symm
  exact ⟨hb, ⟨fun d hd => hfwd _ (h.2.1.mapsTo hd), hi.mono (fun _ hd => Or.inl hd),
    hsurj⟩, hi, hf, mapEdge⟩

end GrowthFragmentationMartingales.P63
