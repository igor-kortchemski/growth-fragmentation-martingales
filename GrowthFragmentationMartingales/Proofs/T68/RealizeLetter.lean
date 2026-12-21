/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.DiskReroot
public import GrowthFragmentationMartingales.Proofs.T68.DiskGraft

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.T68

set_option backward.isDefEq.respectTransparency false

/-- A discovery of any allowed even degree can be installed at any selected
side of a finite history. -/
theorem exists_realized_discovery {m : BMap} [Finite m.Dart] (A : EdgePeelingAlgorithm)
    {n : ℕ} {d : m.Dart} (hd : A.next m (A.explore m n) = some d)
    {c : List m.Dart} (hc : c ∈ (A.explore m n).holes) (hdc : d ∈ c)
    {p k : ℕ} (hp : 0 < p) (hcy : c.length = 2 * p) :
    ∃ u : BMap, Finite u.Dart ∧ u.perimeter = m.perimeter ∧
      (A.explore m n).Same (A.explore u n) ∧
      RealizedLetter (m := u) A n p (p + k) (.discovery k) := by
  obtain ⟨disk, hf, hper, hi, hdeg⟩ := exists_root_discovery_disk p k hp
  let : Finite disk.Dart := hf
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hc
  obtain ⟨slot, hs⟩ := List.mem_iff_get.mp hdc
  have hj' : (A.explore m n).holes[j] = c := hj
  have hs' : (c : List m.Dart)[slot.val]? = some d := (List.getElem?_eq_getElem slot.isLt).trans (congrArg some hs)
  have hlt : slot.val < disk.perimeter := by rw [hper, ← hcy]; exact slot.isLt
  obtain ⟨r, hr⟩ := exists_rerootDisk_at_slot disk hlt
  let v := rerootDisk disk r
  let : Finite v.Dart := inferInstanceAs (Finite disk.Dart)
  have Hv : v.perimeter = c.length := (rerootDisk_perimeter disk r).trans (hper.trans hcy.symm)
  have Hx : v.leftFace disk.root ≠ v.externalFace := by
    change disk.leftFace disk.root ≠ v.externalFace
    rwa [rerootDisk_external]
  exact exists_completion_discovery A hd j hj' hs' hr hcy Hv Hx hdeg

/-- Both ordered gluings are realized by the same bridge disk. A zero
side-half-perimeter is permitted. -/
theorem exists_realized_gluing {m : BMap} [Finite m.Dart] (A : EdgePeelingAlgorithm)
    {n : ℕ} {d : m.Dart} (hd : A.next m (A.explore m n) = some d)
    {c : List m.Dart} (hc : c ∈ (A.explore m n).holes) (hdc : d ∈ c)
    {a b : ℕ} (hcy : c.length = 2 * (a + b + 1)) :
    ∃ u : BMap, Finite u.Dart ∧ u.perimeter = m.perimeter ∧
      (A.explore m n).Same (A.explore u n) ∧
      RealizedLetter (m := u) A n (a + b + 1) a (.gluing b true) ∧
      RealizedLetter (m := u) A n (a + b + 1) b (.gluing a false) := by
  obtain ⟨disk, hf, hper, hop, ha, hb⟩ := exists_root_gluing_disk a b
  let : Finite disk.Dart := hf
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hc
  obtain ⟨slot, hs⟩ := List.mem_iff_get.mp hdc
  have hj' : (A.explore m n).holes[j] = c := hj
  have hs' : (c : List m.Dart)[slot.val]? = some d := (List.getElem?_eq_getElem slot.isLt).trans (congrArg some hs)
  have hlt : slot.val < disk.perimeter := by rw [hper, ← hcy]; exact slot.isLt
  obtain ⟨r, hr⟩ := exists_rerootDisk_at_slot disk hlt
  let v := rerootDisk disk r
  let : Finite v.Dart := inferInstanceAs (Finite disk.Dart)
  have Hv : v.perimeter = c.length := (rerootDisk_perimeter disk r).trans (hper.trans hcy.symm)
  have H := after_rerootDisk disk r (root_mem_boundary_bipartite disk)
  refine exists_completion_gluing A hd j hj' hs' hr Hv ?_ ?_ ?_
  · change disk.edge disk.root ∈ after (T := v.toRootedMap) disk.root v.boundary
    exact H.symm ▸ hop
  · unfold gluingFront
    rw [H]
    exact ha
  · unfold gluingBack
    rw [H]
    exact hb

/-- The selected branch is large and every other hole stays below half the
initial perimeter. Lengths are dart counts, so the latter bound is `anchor`. -/
@[expose] def FocusedFrontier {m : BMap} (e : WithHoles m.toRootedMap) (anchor p : ℕ) : Prop :=
  ∃ c ∈ e.holes, c.length = 2 * p ∧ ∀ z ∈ e.holes, z ≠ c → z.length ≤ anchor

theorem FocusedFrontier.map {m u : BMap} {e : WithHoles m.toRootedMap} {s : WithHoles u.toRootedMap}
    {f : m.Dart → u.Dart} (hf : IsIso f e s) {anchor p : ℕ} (H : FocusedFrontier e anchor p) :
    FocusedFrontier s anchor p := by
  obtain ⟨c, hc, hp, hn⟩ := H
  refine ⟨c.map (across f), ?_, by simpa only [List.length_map] using hp, ?_⟩
  · rw [hf.holes]
    exact List.mem_map_of_mem hc
  · intro l hl hne
    rw [hf.holes] at hl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    rw [List.length_map]
    exact hn x hx (fun h => hne (congrArg (List.map (across f)) h))

private theorem side_bound_from_focus {m : BMap} {e : WithHoles m.toRootedMap}
    {anchor p : ℕ} (h : FocusedFrontier e anchor p) (hlarge : anchor < 2 * p)
    {c : List m.Dart} (hc : c ∈ e.holes) (hlen : c.length = 2 * p) :
    ∀ z ∈ e.holes, z ≠ c → z.length ≤ anchor := by
  obtain ⟨b, hb, hlen', hlim⟩ := h
  have he : c = b := by
    by_contra hn
    have H := hlim c hc hn
    omega
  simpa only [he] using hlim

private theorem update_focused {D : Type*} {l r daughters : List (List D)} {c big : List D}
    {anchor : ℕ} (hnd : (l ++ c :: r : List (List D)).flatten.Nodup)
    (hc : c ≠ []) (hs : ∀ z ∈ l ++ c :: r, z ≠ c → z.length ≤ anchor)
    (hbig : big ∈ daughters)
    (hsmall : ∀ z ∈ daughters, z ≠ big → z.length ≤ anchor) :
    big ∈ l ++ daughters ++ r ∧ ∀ z ∈ l ++ daughters ++ r, z ≠ big → z.length ≤ anchor := by
  have hd : (l.flatten ++ c ++ r.flatten).Nodup := by
    simpa only [List.flatten_append, List.flatten_cons, List.append_assoc] using hnd
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hc
  have H := List.nodup_append'.mp hd
  have H' := List.nodup_append'.mp H.1
  have hlc (z : List D) (hz : z ∈ l) : z ≠ c := fun he =>
    H'.2.2 (List.mem_flatten.mpr ⟨z, hz, he.symm ▸ ha⟩) ha
  have hrc (z : List D) (hz : z ∈ r) : z ≠ c := fun he =>
    H.2.2 (List.mem_append_right _ ha) (List.mem_flatten.mpr ⟨z, hz, he.symm ▸ ha⟩)
  refine ⟨List.mem_append_left _ (List.mem_append_right _ hbig), ?_⟩
  intro z hz hne
  rcases List.mem_append.mp hz with hz | hz
  · rcases List.mem_append.mp hz with hz | hz
    · exact hs z (List.mem_append_left _ hz) (hlc z hz)
    · exact hsmall z hz hne
  · exact hs z (List.mem_append_right _ (List.mem_cons_of_mem _ hz)) (hrc z hz)

theorem RealizedLetter.advances_focus {m : BMap} [Finite m.Dart] {A : EdgePeelingAlgorithm}
    {i anchor p p' : ℕ} {s : OrientedStep} (T : RealizedLetter (m := m) A i p p' s)
    (H : FocusedFrontier (A.explore m i) anchor p)
    (hb : 3 * anchor ≤ 4 * p) (ha : 4 * p ≤ 5 * anchor) (hb' : 3 * anchor ≤ 4 * p')
    (h0 : 0 < anchor) : FocusedFrontier (A.explore m (i + 1)) anchor p' := by
  have hlarge : anchor < 2 * p := by omega
  have hF := frontier_of_reachable (perimeter_pos m) (explore_reachable A m i)
  cases T with
  | @discovery d l r cy hd hc hdcy hf p k hcy hface =>
    have Hc : cy ∈ l ++ cy :: r := List.mem_append_right _ (List.mem_cons_self ..)
    have hside := side_bound_from_focus H hlarge (hc.symm ▸ Hc) hcy
    have hn := hF.valid.nonempty _ (hc.symm ▸ Hc)
    have hholes := holes_peel_at hF hc hdcy
    let d' := ((List.range (Function.minimalPeriod m.face d - 1)).map
      (fun j => m.edge ((m.face ^ (Function.minimalPeriod m.face d - 1 - j)) d))) ++ after d cy
    have hD : peelHole (A.explore m i).faces d (after d cy) = [d'] := by
      simp only [peelHole, ite_eq_right hf, d']
    have hlen := congrArg List.length (cons_after hdcy)
    simp only [List.length_cons, List.length_rotate] at hlen
    have hp := faceDeg_eq_period m d
    have hlen' : d'.length = 2 * (p + k) := by
      dsimp [d']
      simp only [List.length_append, List.length_map, List.length_range]
      omega
    rw [FocusedFrontier, EdgePeelingAlgorithm.explore, hd]
    dsimp only
    rw [hholes, hD]
    obtain ⟨hm, hh⟩ := update_focused (hc ▸ hF.nodup) hn
      (fun z hz hne => hside z (hc.symm ▸ hz) hne) (List.mem_singleton_self _)
      (fun _ hz hne => (hne (List.mem_singleton.mp hz)).elim)
    exact ⟨d', hm, hlen', hh⟩
  | @front d l r cy hd hc hdcy hf hop a b hfront hback =>
    let front := gluingFront d cy
    let back := gluingBack d cy
    change front.length = 2 * p' at hfront
    change back.length = 2 * b at hback
    have hD := peelHole_eq_gluingDaughters (c := cy) hf
    have hl := congrArg List.length (P63.split_arc_at hop)
    have hlen := congrArg List.length (cons_after hdcy)
    change (after d cy).length = (front ++ m.edge d :: back).length at hl
    simp only [List.length_append, List.length_cons] at hl
    simp only [List.length_cons, List.length_rotate] at hlen
    have Hc : cy ∈ l ++ cy :: r := List.mem_append_right _ (List.mem_cons_self ..)
    have hside := side_bound_from_focus H hlarge (hc.symm ▸ Hc) (by omega)
    have hn := hF.valid.nonempty _ (hc.symm ▸ Hc)
    have hm : front ∈ ([front, back].filter (· ≠ [])) := List.mem_filter.mpr
      ⟨by simp, decide_eq_true (by intro ht; rw [ht] at hfront; simp at hfront; omega)⟩
    rw [FocusedFrontier, EdgePeelingAlgorithm.explore, hd]
    dsimp only
    rw [holes_peel_at hF hc hdcy, hD]
    obtain ⟨hh, hh'⟩ := update_focused (hc ▸ hF.nodup) hn
      (fun z hz hne => hside z (hc.symm ▸ hz) hne) hm (fun z hz hne => by
        have hz' := (List.mem_filter.mp hz).1
        have He : z = back := by simpa [hne] using hz'
        subst z
        omega)
    exact ⟨front, hh, hfront, hh'⟩
  | @back d l r cy hd hc hdcy hf hop a b hfront hback =>
    let front := gluingFront d cy
    let back := gluingBack d cy
    change front.length = 2 * a at hfront
    change back.length = 2 * p' at hback
    have hD := peelHole_eq_gluingDaughters (c := cy) hf
    have hl := congrArg List.length (P63.split_arc_at hop)
    have hlen := congrArg List.length (cons_after hdcy)
    change (after d cy).length = (front ++ m.edge d :: back).length at hl
    simp only [List.length_append, List.length_cons] at hl
    simp only [List.length_cons, List.length_rotate] at hlen
    have Hc : cy ∈ l ++ cy :: r := List.mem_append_right _ (List.mem_cons_self ..)
    have hside := side_bound_from_focus H hlarge (hc.symm ▸ Hc) (by omega)
    have hn := hF.valid.nonempty _ (hc.symm ▸ Hc)
    have hm : back ∈ ([front, back].filter (· ≠ [])) := List.mem_filter.mpr
      ⟨by simp, decide_eq_true (by intro ht; rw [ht] at hback; simp at hback; omega)⟩
    rw [FocusedFrontier, EdgePeelingAlgorithm.explore, hd]
    dsimp only
    rw [holes_peel_at hF hc hdcy, hD]
    obtain ⟨hh, hh'⟩ := update_focused (hc ▸ hF.nodup) hn
      (fun z hz hne => hside z (hc.symm ▸ hz) hne) hm (fun z hz hne => by
        have hz' := (List.mem_filter.mp hz).1
        have He : z = front := by simpa [hne] using hz'
        subst z
        omega)
    exact ⟨back, hh, hback, hh'⟩

/-- Admissible words in the relative perimeter window have finite realizations
for the focused clockwise algorithm. -/
theorem exists_realized_word {anchor : ℕ} (h0 : 0 < anchor)
    (n : ℕ) (P : ℕ → ℕ) (word : ℕ → OrientedStep) (hP : P 0 = anchor)
    (hw : ∀ i ≤ n, 3 * anchor ≤ 4 * P i ∧ 4 * P i ≤ 5 * anchor)
    (hinc : ∀ i < n, (P (i + 1) : ℤ) = P i + (word i).increment) :
    ∃ m : BMap, Finite m.Dart ∧ m.perimeter = 2 * anchor ∧
      (∀ i < n, RealizedLetter (m := m) largestLayerAlgorithm i (P i) (P (i + 1)) (word i)) ∧
      FocusedFrontier (largestLayerAlgorithm.explore m n) anchor (P n) := by
  let A := largestLayerAlgorithm
  induction n with
  | zero =>
    obtain ⟨m, hm, hp, _, _⟩ := exists_tree_disk (anchor - 1) 0
    have hp' : m.perimeter = 2 * anchor := by omega
    refine ⟨m, hm, hp', by simp, m.boundary, by simp [EdgePeelingAlgorithm.explore, WithHoles.start],
      by rw [length_boundary, hp', hP], ?_⟩
    intro z hz hn
    exact (hn (List.mem_singleton.mp hz)).elim
  | succ n ih =>
    obtain ⟨m, hm, hp, hletters, hfocus⟩ := ih
      (fun i hi => hw i (Nat.le_succ_of_le hi)) (fun i hi => hinc i (Nat.lt_succ_of_lt hi))
    let : Finite m.Dart := hm
    obtain ⟨c, hc, hlen, hs⟩ := hfocus
    have hOld := hw n (Nat.le_succ n)
    have hNew := hw (n + 1) le_rfl
    have hl : ∀ z ∈ (A.explore m n).holes, z ≠ c → z.length < c.length := by
      intro z hz hn
      have hh := hs z hz hn
      omega
    have hne : c ≠ [] := by intro H; rw [H] at hlen; simp at hlen; omega
    obtain ⟨d, hdc, hd⟩ := largestLayerAlgorithm_next_mem_of_strict hc hne hl
    have hnewest : ∃ u : BMap, Finite u.Dart ∧ u.perimeter = m.perimeter ∧
        (A.explore m n).Same (A.explore u n) ∧
        RealizedLetter (m := u) A n (P n) (P (n + 1)) (word n) := by
      have H := hinc n (Nat.lt_succ_self _)
      cases hword : word n with
      | discovery k =>
        rw [hword, OrientedStep.increment] at H
        have he : P (n + 1) = P n + k := by omega
        rw [he]
        exact exists_realized_discovery A hd hc hdc (by omega) hlen
      | gluing j front =>
        rw [hword, OrientedStep.increment] at H
        have he : P n = P (n + 1) + j + 1 := by omega
        cases front
        · obtain ⟨u, hu, hp', hs, _, ht⟩ := exists_realized_gluing A hd hc hdc
            (a := j) (b := P (n + 1)) (by omega)
          exact ⟨u, hu, hp', hs, (by omega : j + P (n + 1) + 1 = P n) ▸ ht⟩
        · obtain ⟨u, hu, hp', hs, ht, _⟩ := exists_realized_gluing A hd hc hdc
            (a := P (n + 1)) (b := j) (by omega)
          exact ⟨u, hu, hp', hs, he.symm ▸ ht⟩
    obtain ⟨u, hu, hper, ⟨f, hf⟩, ht⟩ := hnewest
    let : Finite u.Dart := hu
    refine ⟨u, hu, hper.trans hp, ?_, ht.advances_focus (FocusedFrontier.map hf ⟨c, hc, hlen, hs⟩)
      hOld.1 hOld.2 hNew.1 h0⟩
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact (hletters j hj).transport (finite_history_prefix_iso A hj hf)
    · exact ht

/-- Perimeter is already determined by the initial state of a matching
exploration history. -/
theorem perimeter_eq_of_same_history {m u : BMap} [Finite m.Dart] (A : EdgePeelingAlgorithm)
    (n : ℕ) (h : (A.explore m n).Same (A.explore u n)) : m.perimeter = u.perimeter := by
  obtain ⟨f, hf⟩ := h
  have H := (finite_history_prefix_iso A (Nat.zero_le n) hf).bijOn.ncard_eq
  exact H

/-- All completions realizing a reference word, with the parent perimeter
included so that the initial cylinder is prescribed even for an empty word. -/
@[expose] def geometricWordEvent (A : EdgePeelingAlgorithm) (anchor n : ℕ) (P : ℕ → ℕ)
    (word : ℕ → OrientedStep) : Set BMap :=
  {u | u.perimeter = 2 * anchor ∧
    ∀ i < n, RealizedLetter (m := u) A i (P i) (P (i + 1)) (word i)}

/-- Geometric word events are exactly the corresponding finite history
cylinders, including when evaluated on infinite maps. -/
theorem geometricWordEvent_eq_cylinder {m : BMap} [Finite m.Dart]
    (A : EdgePeelingAlgorithm) {anchor n : ℕ} (P : ℕ → ℕ) (word : ℕ → OrientedStep)
    (hp : m.perimeter = 2 * anchor)
    (hm : ∀ i < n, RealizedLetter (m := m) A i (P i) (P (i + 1)) (word i)) :
    geometricWordEvent A anchor n P word = {u | (A.explore m n).Same (A.explore u n)} := by
  ext u
  constructor
  · intro h
    exact same_history_of_realized_word A (hp.trans h.1.symm) n P word hm h.2
  · intro h
    have H := perimeter_eq_of_same_history A n h
    exact ⟨H.symm.trans hp, (realized_word_iff_history_cylinder A H n P word hm).mpr h⟩

/-- Ordinary Boltzmann singleton mass for an admissible geometric word in
the focused exploration. The value is independent of the representative. -/
theorem measure_geometricWordEvent {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {anchor : ℕ} (h0 : 0 < anchor)
    (n : ℕ) (P : ℕ → ℕ) (word : ℕ → OrientedStep) (hP : P 0 = anchor)
    (hw : ∀ i ≤ n, 3 * anchor ≤ 4 * P i ∧ 4 * P i ≤ 5 * anchor)
    (hinc : ∀ i < n, (P (i + 1) : ℤ) = P i + (word i).increment) :
    boltzmannLaw q anchor (geometricWordEvent largestLayerAlgorithm anchor n P word) =
      (∏ i : Fin n, ENNReal.ofReal ((word i).rate q γ)) *
        ENNReal.ofReal (ordinaryWeight q γ (P n) / ordinaryWeight q γ anchor) := by
  obtain ⟨m, hm, hp, hletters, _⟩ := exists_realized_word h0 n P word hP hw hinc
  let : Finite m.Dart := hm
  rw [geometricWordEvent_eq_cylinder largestLayerAlgorithm P word hp hletters]
  exact cylinderMass_of_realized_letters hq hθ largestLayerAlgorithm hp hP
    (fun i => word i.val) (fun i => hletters i i.isLt)

/-- The probability of an admissible geometric word with its terminal mark
in the designated continued hole. The same terminal index is used for the
pointed and infinite laws. -/
theorem measure_markedGeometricWordEvent {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {anchor : ℕ} (h0 : 0 < anchor)
    (n : ℕ) (P : ℕ → ℕ) (word : ℕ → OrientedStep) (hP : P 0 = anchor)
    (hw : ∀ i ≤ n, 3 * anchor ≤ 4 * P i ∧ 4 * P i ≤ 5 * anchor)
    (hinc : ∀ i < n, (P (i + 1) : ℤ) = P i + (word i).increment) :
    let A := largestLayerAlgorithm
    let E := geometricWordEvent A anchor n P word
    let R := ∏ i : Fin n, ENNReal.ofReal ((word i).rate q γ)
    ∃ j : ℕ,
      (∀ u ∈ E, ∃ c, (A.explore u n).holes[j]? = some c ∧ c.length = 2 * P n ∧
        ∀ z ∈ (A.explore u n).holes, z ≠ c → z.length ≤ anchor) ∧
      (∀ μ : MeasureTheory.Measure BMap, IsInfiniteBoltzmann q anchor μ →
        μ {u | u ∈ E ∧
          ∀ c, (A.explore u n).holes[j]? = some c → (u.toRootedMap.inside c).Infinite} =
          R * ENNReal.ofReal (hUp (P n) / hUp anchor)) ∧
      pointedBoltzmannLaw q anchor {p | p.map ∈ E ∧
        ∀ c, (A.explore p.map n).holes[j]? = some c → p.pt ∈ fillingVertices c} =
        R * ENNReal.ofReal (hDown (P n) / hDown anchor) := by
  dsimp only
  let A := largestLayerAlgorithm
  let R := ∏ i : Fin n, ENNReal.ofReal ((word i).rate q γ)
  obtain ⟨m, hm, hp, hletters, hfocus⟩ := exists_realized_word h0 n P word hP hw hinc
  let : Finite m.Dart := hm
  obtain ⟨cy, hc, hlen, hs⟩ := hfocus
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hc
  have hj' : (A.explore m n).holes[j] = cy := hj
  have hP' : (A.explore m n).holes[j].length / 2 = P n := by rw [hj', hlen]; omega
  have hEq := geometricWordEvent_eq_cylinder A P word hp hletters
  have hR : cylinderMass q anchor A m n =
      R * ENNReal.ofReal (ordinaryWeight q γ (P n) / ordinaryWeight q γ anchor) :=
    cylinderMass_of_realized_letters hq hθ A hp hP (fun i => word i.val) (fun i => hletters i i.isLt)
  have hR' : cylinderMass q anchor A m n =
      R * ENNReal.ofReal (ordinaryWeight q γ ((A.explore m n).holes[j].length / 2) /
        ordinaryWeight q γ anchor) := by rw [hP']; exact hR
  refine ⟨j.val, ?_, ?_, ?_⟩
  · intro u hu
    rw [hEq] at hu
    obtain ⟨f, hf⟩ := hu
    let c := cy.map (across f)
    have hlookup : (A.explore u n).holes[(j : ℕ)]? = some c := by
      rw [hf.holes, List.getElem?_map, List.getElem?_eq_getElem j.isLt, Option.map_some]
      exact congrArg (fun z => some (z.map (across f))) hj'
    refine ⟨c, hlookup, by simpa only [c, List.length_map] using hlen, ?_⟩
    intro z hz hne
    rw [hf.holes] at hz
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hz
    simpa only [List.length_map] using hs d hd (fun H => hne (congrArg (List.map (across f)) H))
  · intro μ hμ
    have H := infiniteMarkedCylinder_endpoint hq A hp hμ j R hR'
    change μ {u | u ∈ geometricWordEvent A anchor n P word ∧
      ∀ l, (A.explore u n).holes[j.val]? = some l → (u.toRootedMap.inside l).Infinite} = _
    rw [hEq]
    exact H.trans (by rw [hP'])
  · have H := pointedMarkedCylinder_endpoint hq A hp j R hR'
    rw [hP'] at H
    change pointedBoltzmannLaw q anchor {p | p.map ∈ geometricWordEvent A anchor n P word ∧
      ∀ l, (A.explore p.map n).holes[j.val]? = some l → p.pt ∈ fillingVertices l} = _
    rw [hEq]
    exact (MeasureTheory.measure_congr (ae_pointedVisibleCylinder_eq q anchor A n j)).trans H

end GrowthFragmentationMartingales.T68
