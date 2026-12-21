/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.MarkedContinuation
public import GrowthFragmentationMartingales.Proofs.P66.WatchTransport
public import GrowthFragmentationMartingales.Proofs.T68.RealizeLetter

@[expose] public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 GrowthFragmentationMartingales.T68 WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.P66

/-- At a split, the back daughter takes the old slot if the front daughter is empty. -/
def continuedSlot (s : OrientedStep) (i : ℕ) : ℕ :=
  match s with
  | .gluing b false => i + if b = 0 then 0 else 1
  | _ => i

noncomputable def discoveryDaughter {m : BMap} (d : m.Dart) (b : List m.Dart) : List m.Dart :=
  (List.range (Function.minimalPeriod m.face d - 1)).map
    (fun i => m.edge ((m.face ^ (Function.minimalPeriod m.face d - 1 - i)) d)) ++ after d b

noncomputable def continuedDaughter (s : OrientedStep) {m : BMap} (d : m.Dart)
    (b : List m.Dart) : List m.Dart :=
  match s with
  | .discovery _ => discoveryDaughter d b
  | .gluing _ true => gluingFront d b
  | .gluing _ false => gluingBack d b

theorem frontier_holes_nodup {m : BMap} {e : WithHoles m.toRootedMap}
    (F : Frontier e) : e.holes.Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij he
  have hn := F.valid.nonempty _ (List.getElem_mem hi)
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hn
  exact List.disjoint_left.mp (List.pairwise_iff_getElem.mp F.holes_disjoint i j hi hj hij)
    hd (he ▸ hd)

theorem frontier_slot_eq {m : BMap} {e : WithHoles m.toRootedMap} (F : Frontier e)
    {i j : ℕ} {b : List m.Dart} (hi : e.holes[i]? = some b) (hj : e.holes[j]? = some b) :
    i = j := by
  have hi' := (List.getElem?_eq_some_iff.mp hi).choose
  have hj' := (List.getElem?_eq_some_iff.mp hj).choose
  rw [List.getElem?_eq_getElem hi', Option.some.injEq] at hi
  rw [List.getElem?_eq_getElem hj', Option.some.injEq] at hj
  exact ((frontier_holes_nodup F).getElem_inj_iff).mp (hi.trans hj.symm)

theorem realizedLetter_of_daughter {A : EdgePeelingAlgorithm} {m : BMap} [Finite m.Dart] {j : ℕ}
    (F : Frontier (A.explore m j))
    (hEven : ∀ b ∈ (A.explore m (j + 1)).holes, Even b.length)
    {d : m.Dart} {b c : List m.Dart}
    (hn : A.next m (A.explore m j) = some d) (hb : b ∈ (A.explore m j).holes)
    (hd : d ∈ b) (hc : c ∈ peelHole (A.explore m j).faces d (after d b))
    (hE : Even b.length) :
    ∃ s, RealizedLetter (m := m) A j (b.length / 2) (c.length / 2) s ∧
      c = continuedDaughter s d b := by
  obtain ⟨l, r, hr⟩ := List.append_of_mem hb
  obtain ⟨p, hp⟩ := hE
  have hl := congrArg List.length (cons_after hd)
  simp only [List.length_cons, List.length_rotate] at hl
  by_cases hf : m.leftFace d ∈ (A.explore m j).faces
  · have hop : m.edge d ∈ after d b := by
      have hh : m.edge d ∈ d :: after d b := by
        rw [cons_after hd, List.mem_rotate]
        exact F.opposite_mem hb hd hf
      exact (List.mem_cons.mp hh).resolve_left (m.edge_ne d)
    have hlen := congrArg List.length (split_arc_at hop)
    change (after d b).length = (gluingFront d b ++ m.edge d :: gluingBack d b).length at hlen
    simp only [List.length_append, List.length_cons] at hlen
    have H (v : List m.Dart) (hv : v ∈ [gluingFront d b, gluingBack d b]) :
        ∃ a : ℕ, v.length = 2 * a := by
      by_cases he : v = []
      · exact ⟨0, by simp [he]⟩
      have hm : v ∈ (A.explore m (j + 1)).holes := by
        rw [EdgePeelingAlgorithm.explore, hn, holes_peel_at F hr hd, peelHole_eq_gluingDaughters hf]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hv, decide_eq_true he⟩))
      obtain ⟨a, ha⟩ := hEven v hm
      exact ⟨a, by omega⟩
    obtain ⟨a, ha⟩ := H (gluingFront d b) (by simp)
    obtain ⟨a', ha'⟩ := H (gluingBack d b) (by simp)
    have hparent : b.length / 2 = a + a' + 1 := by omega
    rw [peelHole_eq_gluingDaughters hf] at hc
    have hm : c = gluingFront d b ∨ c = gluingBack d b := by
      simpa using (List.mem_filter.mp hc).1
    rcases hm with rfl | rfl
    · refine ⟨.gluing a' true, ?_, rfl⟩
      rw [hparent, show (gluingFront d b).length / 2 = a by omega]
      exact .front hn hr hd hf hop ha ha'
    · refine ⟨.gluing a false, ?_, rfl⟩
      rw [hparent, show (gluingBack d b).length / 2 = a' by omega]
      exact .back hn hr hd hf hop ha ha'
  · obtain ⟨k, hk⟩ := m.even_degree d
    obtain ⟨t, ht, _⟩ := P63.exists_face_pow (m := m) (d := d) rfl
    have hdeg := faceDeg_eq_period m d
    have hk' : m.faceDeg (m.leftFace d) = 2 * (k - 1 + 1) := by omega
    have hh : c = discoveryDaughter d b := by
      simpa only [peelHole, ite_eq_right hf, List.mem_singleton, discoveryDaughter] using hc
    have hlength : c.length / 2 = p + (k - 1) := by
      rw [hh]
      simp only [discoveryDaughter, List.length_append, List.length_map, List.length_range]
      omega
    refine ⟨.discovery (k - 1), ?_, hh⟩
    rw [show b.length / 2 = p by omega, hlength]
    exact .discovery hn hr hd hf (by omega) hk'

/-- The selected nonempty daughter of a realized letter is at the
prescribed index in the new ordered frontier. -/
theorem letter_slots {A : EdgePeelingAlgorithm} {m : BMap} {j p y i : ℕ}
    {s : OrientedStep} (hs : RealizedLetter (m := m) A j p y s)
    (F : Frontier (A.explore m j)) (hy : 0 < y)
    {d : m.Dart} {b : List m.Dart}
    (hn : A.next m (A.explore m j) = some d) (hd : d ∈ b)
    (hi : (A.explore m j).holes[i]? = some b) :
    b.length / 2 = p ∧ (continuedDaughter s d b).length / 2 = y ∧
      continuedDaughter s d b ∈ peelHole (A.explore m j).faces d (after d b) ∧
      (A.explore m (j + 1)).holes[continuedSlot s i]? = some (continuedDaughter s d b) := by
  have hb := List.mem_of_getElem? hi
  have headSlot (l r : List (List m.Dart)) (he : (A.explore m j).holes = l ++ b :: r) :
      l.length = i := by
    apply frontier_slot_eq (m := m) F _ hi
    rw [he, List.getElem?_append_right (by omega)]
    simp
  cases hs with
  | @discovery d' l r b' hn' he hd' hf a k hlen hdeg =>
    have hdd := Option.some.inj (hn'.symm.trans hn)
    subst d'
    have hbb := frontier_hole_eq_of_common_dart F
      (he.symm ▸ List.mem_append_right _ (List.mem_cons_self ..)) hb hd' hd
    subst b'
    have hslot := headSlot l r he
    have hstep : peelHole (A.explore m j).faces d (after d b) = [discoveryDaughter d b] :=
      ite_eq_right hf
    have hafter := congrArg List.length (cons_after hd)
    simp only [List.length_cons, List.length_rotate] at hafter
    rw [faceDeg_eq_period] at hdeg
    refine ⟨by omega, ?_, ?_, ?_⟩
    · simp only [continuedDaughter, discoveryDaughter, List.length_append, List.length_map, List.length_range]
      omega
    · rw [hstep]; exact List.mem_singleton_self _
    · rw [EdgePeelingAlgorithm.explore, hn, holes_peel_at F he hd, hstep]
      change (l ++ [discoveryDaughter d b] ++ r)[i]? = _
      rw [← hslot, List.append_assoc, List.getElem?_append_right (by omega)]
      simp [continuedDaughter]
  | @front d' l r b' hn' he hd' hf hop a z ha hz =>
    have hdd := Option.some.inj (hn'.symm.trans hn)
    subst d'
    have hbb := frontier_hole_eq_of_common_dart F
      (he.symm ▸ List.mem_append_right _ (List.mem_cons_self ..)) hb hd' hd
    subst b'
    have hslot := headSlot l r he
    have hsplit := congrArg List.length (split_arc_at hop)
    have hafter := congrArg List.length (cons_after hd)
    change (after d b).length = (gluingFront d b ++ m.edge d :: gluingBack d b).length at hsplit
    simp only [List.length_append, List.length_cons] at hsplit
    simp only [List.length_cons, List.length_rotate] at hafter
    have hne : gluingFront d b ≠ [] := by intro h; rw [h, List.length_nil] at ha; omega
    refine ⟨by omega, by change (gluingFront d b).length / 2 = y; omega, ?_, ?_⟩
    · rw [peelHole_eq_gluingDaughters hf]
      exact List.mem_filter.mpr ⟨by simp [continuedDaughter], decide_eq_true hne⟩
    · rw [EdgePeelingAlgorithm.explore, hn, holes_peel_at F he hd, peelHole_eq_gluingDaughters hf]
      change (l ++ [gluingFront d b, gluingBack d b].filter _ ++ r)[i]? = _
      rw [← hslot, List.append_assoc, List.getElem?_append_right (by omega)]
      simp [hne, continuedDaughter]
  | @back d' l r b' hn' he hd' hf hop z a hz ha =>
    have hdd := Option.some.inj (hn'.symm.trans hn)
    subst d'
    have hbb := frontier_hole_eq_of_common_dart F
      (he.symm ▸ List.mem_append_right _ (List.mem_cons_self ..)) hb hd' hd
    subst b'
    have hslot := headSlot l r he
    have hsplit := congrArg List.length (split_arc_at hop)
    have hafter := congrArg List.length (cons_after hd)
    change (after d b).length = (gluingFront d b ++ m.edge d :: gluingBack d b).length at hsplit
    simp only [List.length_append, List.length_cons] at hsplit
    simp only [List.length_cons, List.length_rotate] at hafter
    have hne : gluingBack d b ≠ [] := by intro h; rw [h, List.length_nil] at ha; omega
    refine ⟨by omega, by change (gluingBack d b).length / 2 = y; omega, ?_, ?_⟩
    · rw [peelHole_eq_gluingDaughters hf]
      exact List.mem_filter.mpr ⟨by simp [continuedDaughter], decide_eq_true hne⟩
    · rw [EdgePeelingAlgorithm.explore, hn, holes_peel_at F he hd, peelHole_eq_gluingDaughters hf]
      change (l ++ [gluingFront d b, gluingBack d b].filter _ ++ r)[i + (if z = 0 then 0 else 1)]? = _
      rw [← hslot, List.append_assoc, List.getElem?_append_right (by omega)]
      by_cases h : z = 0
      · have hb' : gluingFront d b = [] := List.length_eq_zero_iff.mp (by omega)
        simp [h, hb', hne, continuedDaughter]
      · have hb' : gluingFront d b ≠ [] := by intro he'; rw [he', List.length_nil] at hz; omega
        simp [h, hb', hne, continuedDaughter]

theorem realizedLetter_cases {A : EdgePeelingAlgorithm} {m : BMap} {j p y : ℕ}
    {s : OrientedStep} (hs : RealizedLetter (m := m) A j p y s) :
    (p ≤ y ∧ s = .discovery (y - p)) ∨
    (y < p ∧ (s = .gluing (p - y - 1) true ∨ s = .gluing (p - y - 1) false)) := by
  cases hs with
  | discovery =>
    left
    constructor
    · omega
    · congr 1; omega
  | front =>
    right
    refine ⟨by omega, Or.inl ?_⟩
    congr 1; omega
  | back =>
    right
    refine ⟨by omega, Or.inr ?_⟩
    congr 1; omega

/-- The selected boundary at an old index has the prescribed size. -/
def SelectedSlot (A : EdgePeelingAlgorithm) (m : BMap) (j i p : ℕ) : Prop :=
  ∃ (d : m.Dart) (b : List m.Dart), A.next m (A.explore m j) = some d ∧
    (A.explore m j).holes[i]? = some b ∧ d ∈ b ∧ b.length = 2 * p

theorem slot_lookup_map {m u : BMap} {e : WithHoles m.toRootedMap} {e' : WithHoles u.toRootedMap}
    {f : m.Dart → u.Dart} (hf : IsIso f e e') (i : ℕ) :
    e'.holes[i]? = (e.holes[i]?).map (List.map (across f)) := by
  rw [hf.holes, List.getElem?_map]

theorem selectedSlot_iff {A : EdgePeelingAlgorithm} {m u : BMap}
    {j i p : ℕ} {f : m.Dart → u.Dart} (hf : IsIso f (A.explore m j) (A.explore u j))
    (Fm : Frontier (A.explore m j)) :
    SelectedSlot A m j i p ↔ SelectedSlot A u j i p := by
  have hn := A.next_eq m u _ _ f (explore_reachable A m j) (explore_reachable A u j) hf
  have hi := slot_lookup_map hf i
  constructor
  · rintro ⟨d, b, hd, hb, hdb, hlen⟩
    exact ⟨across f d, b.map (across f), by rw [hn, hd, Option.map_some],
      by rw [hi, hb, Option.map_some], List.mem_map_of_mem hdb,
      by rw [List.length_map, hlen]⟩
  · rintro ⟨d, b, hd, hb, hdb, hlen⟩
    rw [hn] at hd
    rw [hi] at hb
    cases hm : A.next m (A.explore m j) with
    | none => simp [hm] at hd
    | some a =>
      cases hcm : (A.explore m j).holes[i]? with
      | none => simp [hcm] at hb
      | some c =>
        simp only [hm, Option.map_some, Option.some.injEq] at hd
        simp only [hcm, Option.map_some, Option.some.injEq] at hb
        subst d
        subst b
        obtain ⟨x, hx, hxa⟩ := A.mem_hole m _ a hm
        obtain ⟨a', ha', haa⟩ := List.mem_map.mp hdb
        have hv := Fm.valid
        have he : a' = a := m.edge.injective (hf.bijOn.injOn
          (hv.right_side _ (List.mem_of_getElem? hcm) _ ha') (hv.right_side _ hx _ hxa)
          (u.edge.injective haa))
        exact ⟨a, c, hm, hcm, he ▸ ha', by simpa only [List.length_map] using hlen⟩

/-- A finite representative can be chosen for any allowable ordered
outcome at a selected slot. -/
theorem exists_letter_completion {A : EdgePeelingAlgorithm} {m : BMap} [Finite m.Dart]
    {j i p y : ℕ} (H : SelectedSlot A m j i p) (hp : 0 < p) {s : OrientedStep}
    (hs : (p ≤ y ∧ s = .discovery (y - p)) ∨
      (y < p ∧ (s = .gluing (p - y - 1) true ∨ s = .gluing (p - y - 1) false))) :
    ∃ v : BMap, Finite v.Dart ∧ v.perimeter = m.perimeter ∧
      (A.explore m j).Same (A.explore v j) ∧ RealizedLetter (m := v) A j p y s := by
  obtain ⟨d, b, hd, hb, hdb, hlen⟩ := H
  rcases hs with ⟨h, rfl⟩ | ⟨h, hs⟩
  · have hh : p + (y - p) = y := by omega
    obtain ⟨v, hfin, hper, he, hv⟩ :=
      exists_realized_discovery A hd (List.mem_of_getElem? hb) hdb hp hlen (k := y - p)
    exact ⟨v, hfin, hper, he, Eq.mp (congrArg (fun n => RealizedLetter (m := v) A j p n (.discovery (y - p))) hh) hv⟩
  · have h₁ : p = y + (p - y - 1) + 1 := by omega
    have h₂ : p = (p - y - 1) + y + 1 := by omega
    rcases hs with rfl | rfl
    · obtain ⟨v, hfin, hper, he, hv, _⟩ := exists_realized_gluing A hd (List.mem_of_getElem? hb)
        hdb (a := y) (b := p - y - 1) (h₁ ▸ hlen)
      exact ⟨v, hfin, hper, he, Eq.mp (congrArg (fun n => RealizedLetter (m := v) A j n y (.gluing (p - y - 1) true)) h₁.symm) hv⟩
    · obtain ⟨v, hfin, hper, he, _, hv⟩ := exists_realized_gluing A hd (List.mem_of_getElem? hb)
        hdb (a := p - y - 1) (b := y) (h₂ ▸ hlen)
      exact ⟨v, hfin, hper, he, Eq.mp (congrArg (fun n => RealizedLetter (m := v) A j n y (.gluing (p - y - 1) false)) h₂.symm) hv⟩

/-- Any observed daughter in a map admitting finite approximants has
an oriented letter and occupies the corresponding slot. -/
theorem letter_of_observed_daughter {A : EdgePeelingAlgorithm} {u : BMap}
    (hu : HasFiniteApproximants u) {j i : ℕ} {d : u.Dart} {b c : List u.Dart}
    (hn : A.next u (A.explore u j) = some d) (hb : (A.explore u j).holes[i]? = some b)
    (hd : d ∈ b) (hc : c ∈ peelHole (A.explore u j).faces d (after d b))
    (hy : 0 < c.length / 2) :
    ∃ s, RealizedLetter (m := u) A j (b.length / 2) (c.length / 2) s ∧
      (A.explore u (j + 1)).holes[continuedSlot s i]? = some c := by
  obtain ⟨m, hm, f, hf⟩ := exists_finite_explore_same A u hu (j + 1)
  let : Finite m.Dart := hm
  let g := across f
  have hi := finite_history_prefix_iso A (Nat.le_succ j) hf
  have F (k : ℕ) := frontier_of_reachable (perimeter_pos m) (explore_reachable A m k)
  have he (k : ℕ) (v : List m.Dart) (hv : v ∈ (A.explore m k).holes) : Even v.length := by
    have H := cutRootedMap_even_perimeter (F k) hv
    rwa [cutRootedMap_perimeter] at H
  have ha := A.next_eq m u _ _ f (explore_reachable A m j) (explore_reachable A u j) hi
  rw [hn] at ha
  have hb' := slot_lookup_map hi i
  rw [hb] at hb'
  cases hm' : A.next m (A.explore m j) with
  | none => simp [hm'] at ha
  | some a =>
    cases hB : (A.explore m j).holes[i]? with
    | none => simp [hB] at hb'
    | some B =>
      simp only [hm', Option.map_some, Option.some.injEq] at ha
      simp only [hB, Option.map_some, Option.some.injEq] at hb'
      subst d
      subst b
      have hBm := List.mem_of_getElem? hB
      obtain ⟨v, hv, hva⟩ := A.mem_hole m _ a hm'
      obtain ⟨a', ha', he'⟩ := List.mem_map.mp hd
      have haa : a' = a := m.edge.injective (hi.bijOn.injOn
        ((F j).valid.right_side _ hBm _ ha') ((F j).valid.right_side _ hv _ hva)
        (u.edge.injective he'))
      have hda : a ∈ B := haa ▸ ha'
      rw [peelHole_map_of_history_iso A le_rfl hf hBm hda hm'] at hc
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hc
      have hy' : 0 < C.length / 2 := by simpa only [List.length_map] using hy
      obtain ⟨s, hs, hshape⟩ := realizedLetter_of_daughter (F j) (he (j + 1)) hm' hBm hda hC (he j B hBm)
      have hslot := (letter_slots hs (F j) hy' hm' hda hB).2.2.2
      refine ⟨s, by simpa only [List.length_map] using hs.transport hf, ?_⟩
      rw [slot_lookup_map hf, hslot, ← hshape, Option.map_some]

end GrowthFragmentationMartingales.P66
