/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.PeelHistoryIso
public import GrowthFragmentationMartingales.Proofs.P66.CycleTracking
public import GrowthFragmentationMartingales.Proofs.P64.History

@[expose] public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 GrowthFragmentationMartingales.T68 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.P66

/-- A discovery or a gluing, with the half-perimeters in boundary order. -/
inductive OrderedPeel
  | discovery (k : ℕ)
  | gluing (front back : ℕ)
  deriving DecidableEq

/-- The locally largest retained half-perimeter. -/
def OrderedPeel.keepLargest : OrderedPeel → ℕ → ℕ
  | .discovery k, p => p + k
  | .gluing a b, _ => max a b

/-- Geometric realization in the full exploration at a deterministic time. -/
def OrderedPeel.Realizes (o : OrderedPeel) (A : EdgePeelingAlgorithm) (m : BMap) (j p : ℕ) : Prop :=
  match o with
  | .discovery k => RealizedLetter (m := m) A j p (p + k) (.discovery k)
  | .gluing a b => p = a + b + 1 ∧ RealizedLetter (m := m) A j p a (.gluing b true)

theorem frontier_hole_eq_of_common_dart {m : BMap} {e : WithHoles m.toRootedMap}
    (h : Frontier e) {c b : List m.Dart} (hc : c ∈ e.holes) (hb : b ∈ e.holes)
    {d : m.Dart} (hd : d ∈ c) (hd' : d ∈ b) : c = b := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hc
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hb
  have H := List.pairwise_iff_getElem.mp h.holes_disjoint
  rcases lt_trichotomy i.val j.val with hl | he | hr
  · exact False.elim (H i j i.isLt j.isLt hl
      (by simpa only [← List.get_eq_getElem, hi] using hd)
      (by simpa only [← List.get_eq_getElem, hj] using hd'))
  · rw [← hi, ← hj, Fin.ext he]
  · exact False.elim (H j i j.isLt i.isLt hr
      (by simpa only [← List.get_eq_getElem, hj] using hd')
      (by simpa only [← List.get_eq_getElem, hi] using hd))

private theorem realizedLetter_geometry {A : EdgePeelingAlgorithm} {m : BMap} {j p p' : ℕ}
    {s : OrientedStep} (h : RealizedLetter (m := m) A j p p' s) :
    ∃ (d : m.Dart) (cy : List m.Dart), A.next m (A.explore m j) = some d ∧
      cy ∈ (A.explore m j).holes ∧ d ∈ cy ∧
      match s with
      | .discovery k => cy.length = 2 * p ∧ m.leftFace d ∉ (A.explore m j).faces ∧
          m.faceDeg (m.leftFace d) = 2 * (k + 1)
      | .gluing _ _ => True := by
  cases h with
  | discovery hd hc hm hf hcy hface =>
    exact ⟨_, _, hd, hc.symm ▸ List.mem_append_right _ (List.mem_cons_self ..), hm, hcy, hf, hface⟩
  | front hd hc hm _ _ _ _ | back hd hc hm _ _ _ _ =>
    exact ⟨_, _, hd, hc.symm ▸ List.mem_append_right _ (List.mem_cons_self ..), hm, trivial⟩

private theorem realized_discovery_geometry {A : EdgePeelingAlgorithm} {m : BMap} {j p k : ℕ}
    (h : OrderedPeel.Realizes (.discovery k) A m j p) :
    ∃ (d : m.Dart) (cy : List m.Dart), A.next m (A.explore m j) = some d ∧
      cy ∈ (A.explore m j).holes ∧ d ∈ cy ∧ cy.length = 2 * p ∧
      m.leftFace d ∉ (A.explore m j).faces ∧ m.faceDeg (m.leftFace d) = 2 * (k + 1) :=
  realizedLetter_geometry h

private theorem realized_gluing_geometry {A : EdgePeelingAlgorithm} {m : BMap} {j p a b : ℕ}
    (h : OrderedPeel.Realizes (.gluing a b) A m j p) :
    ∃ (d : m.Dart) (cy : List m.Dart), A.next m (A.explore m j) = some d ∧
      cy ∈ (A.explore m j).holes ∧ d ∈ cy ∧
      m.leftFace d ∈ (A.explore m j).faces ∧ m.edge d ∈ after d cy ∧
      (gluingFront d cy).length = 2 * a ∧ (gluingBack d cy).length = 2 * b := by
  obtain ⟨he, h⟩ := h
  cases h with
  | front hd hc hm hf hop ha hb =>
    exact ⟨_, _, hd, hc.symm ▸ List.mem_append_right _ (List.mem_cons_self ..), hm, hf, hop, ha, hb⟩

/-- The same ordered gluing also realizes the back-oriented letter. -/
theorem OrderedPeel.Realizes.back_letter {A : EdgePeelingAlgorithm} {m : BMap} {j p a b : ℕ}
    (h : OrderedPeel.Realizes (.gluing a b) A m j p) :
    RealizedLetter (m := m) A j p b (.gluing a false) := by
  obtain ⟨d, cy, hd, hc, hdc, hf, hop, ha, hb⟩ := realized_gluing_geometry h
  obtain ⟨l, r, hr⟩ := List.append_of_mem hc
  rw [h.1]
  exact RealizedLetter.back hd hr hdc hf hop ha hb

/-- At a given explored state the realized ordered outcome is unique. -/
theorem OrderedPeel.Realizes.unique {A : EdgePeelingAlgorithm} {m : BMap} {j p p' : ℕ}
    (hF : Frontier (A.explore m j)) {o o' : OrderedPeel}
    (h : o.Realizes A m j p) (h' : o'.Realizes A m j p') : o = o' := by
  cases o with
  | discovery k =>
    obtain ⟨d, _, hd, _, _, _, hf, hdeg⟩ := realized_discovery_geometry h
    cases o' with
    | discovery k' =>
      obtain ⟨d', _, hd', _, _, _, _, hdeg'⟩ := realized_discovery_geometry h'
      have hd' := Option.some.inj (hd.symm.trans hd')
      subst d'
      congr 1
      omega
    | gluing a b =>
      obtain ⟨d', _, hd', _, _, hf', _⟩ := realized_gluing_geometry h'
      have he := Option.some.inj (hd.symm.trans hd')
      subst d'
      exact (hf hf').elim
  | gluing a b =>
    obtain ⟨d, c, hd, hc, hdc, hf, _, ha, hb⟩ := realized_gluing_geometry h
    cases o' with
    | discovery k' =>
      obtain ⟨d', _, hd', _, _, _, hf', _⟩ := realized_discovery_geometry h'
      have he := Option.some.inj (hd.symm.trans hd')
      subst d'
      exact (hf' hf).elim
    | gluing a' b' =>
      obtain ⟨d', c', hd', hc', hdc', _, _, ha', hb'⟩ := realized_gluing_geometry h'
      have he := Option.some.inj (hd.symm.trans hd')
      subst d'
      have hec := frontier_hole_eq_of_common_dart hF hc hc' hdc hdc'
      subst c'
      congr 1 <;> omega

/-- An outcome recorded in a finite next-state cylinder is the same in
every completion of that cylinder. -/
theorem OrderedPeel.Realizes.transport {m u : BMap} [Finite m.Dart]
    {A : EdgePeelingAlgorithm} {j p : ℕ} {o : OrderedPeel}
    (h : o.Realizes A m j p) (hs : (A.explore m (j + 1)).Same (A.explore u (j + 1))) :
    o.Realizes A u j p := by
  obtain ⟨f, hf⟩ := hs
  cases o with
  | discovery k =>
    exact RealizedLetter.transport h hf
  | gluing a b =>
    exact ⟨h.1, RealizedLetter.transport h.2 hf⟩

/-- Inside one old cylinder, the ordered outcome fixes the new cylinder. -/
theorem OrderedPeel.Realizes.same_succ {m u : BMap} [Finite m.Dart]
    {A : EdgePeelingAlgorithm} {j p : ℕ} {o : OrderedPeel}
    (h : o.Realizes A m j p) (h' : o.Realizes A u j p)
    (hs : (A.explore m j).Same (A.explore u j)) : (A.explore m (j + 1)).Same (A.explore u (j + 1)) := by
  cases o with
  | discovery k => exact same_succ_of_realizedLetter A hs h h'
  | gluing a b => exact same_succ_of_realizedLetter A hs h.2 h'.2

/-- The old cylinder together with an ordered outcome is exactly the
cylinder of any finite representative that realizes that outcome. -/
theorem OrderedPeel.Realizes.event_eq {m : BMap} [Finite m.Dart]
    {A : EdgePeelingAlgorithm} {j p : ℕ} {o : OrderedPeel}
    (h : o.Realizes A m j p) :
    {u : BMap | (A.explore m j).Same (A.explore u j) ∧ o.Realizes A u j p} =
      {u | (A.explore m (j + 1)).Same (A.explore u (j + 1))} := by
  ext u
  exact ⟨fun hs => h.same_succ hs.2 hs.1,
    fun hs => ⟨GrowthFragmentationMartingales.P64.explore_same_of_le A (Nat.le_succ j) hs, h.transport hs⟩⟩

/-- The next peel of a finite map has an ordered outcome, allowing empty
daughters. -/
theorem exists_orderedPeel {A : EdgePeelingAlgorithm} {m : BMap} [Finite m.Dart]
    {j : ℕ} {d : m.Dart} (hd : A.next m (A.explore m j) = some d)
    {cy : List m.Dart} (hc : cy ∈ (A.explore m j).holes) (hdc : d ∈ cy) :
    ∃ o : OrderedPeel, o.Realizes A m j (cy.length / 2) := by
  let e := A.explore m j
  have hfront := frontier_of_reachable (perimeter_pos m) (explore_reachable A m j)
  obtain ⟨l, r, hr⟩ := List.append_of_mem hc
  by_cases hf : m.leftFace d ∈ e.faces
  · have hop : m.edge d ∈ after d cy := by
      have hh : m.edge d ∈ d :: after d cy := by
        rw [cons_after hdc, List.mem_rotate]
        exact hfront.opposite_mem hc hdc hf
      exact (List.mem_cons.mp hh).resolve_left (m.edge_ne d)
    have hsplit : after d cy = gluingFront d cy ++ m.edge d :: gluingBack d cy := split_arc_at hop
    have hafter := congrArg List.length (cons_after hdc)
    have hlength := congrArg List.length hsplit
    simp only [List.length_cons, List.length_rotate] at hafter
    simp only [List.length_append, List.length_cons] at hlength
    have hnew : (A.explore m (j + 1)).holes =
        l ++ [gluingFront d cy, gluingBack d cy].filter (· ≠ []) ++ r := by
      rw [EdgePeelingAlgorithm.explore, hd, holes_peel_at hfront hr hdc, peelHole_eq_gluingDaughters hf]
    have hev (c : List m.Dart) (hm : c ∈ [gluingFront d cy, gluingBack d cy]) :
        ∃ a : ℕ, c.length = 2 * a := by
      by_cases h : c = []
      · exact ⟨0, by simp [h]⟩
      have hc' : c ∈ (A.explore m (j + 1)).holes := by
        rw [hnew]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr
          ⟨hm, decide_eq_true h⟩))
      have hp := cutRootedMap_even_perimeter
        (frontier_of_reachable (perimeter_pos m) (explore_reachable A m (j + 1))) hc'
      rw [cutRootedMap_perimeter] at hp
      obtain ⟨k, hk⟩ := hp
      exact ⟨k, by omega⟩
    obtain ⟨a, ha⟩ := hev (gluingFront d cy) (by simp)
    obtain ⟨b, hb⟩ := hev (gluingBack d cy) (by simp)
    have he : cy.length / 2 = a + b + 1 := by omega
    refine ⟨.gluing a b, he, ?_⟩
    rw [he]
    exact RealizedLetter.front hd hr hdc hf hop ha hb
  · have hh := cutRootedMap_even_perimeter hfront hc
    rw [cutRootedMap_perimeter] at hh
    obtain ⟨p, hp⟩ := hh
    obtain ⟨k, hk⟩ := m.even_degree d
    have hper := faceDeg_eq_period m d
    obtain ⟨i, hi, _⟩ := P63.exists_face_pow (m := m) (d := d) rfl
    have hdeg : m.faceDeg (m.leftFace d) = 2 * (k - 1 + 1) := by omega
    have he : cy.length / 2 = p := by omega
    refine ⟨.discovery (k - 1), ?_⟩
    rw [he]
    exact RealizedLetter.discovery hd hr hdc hf (by omega) hdeg

private theorem pickLargest_gluing_length {D : Type} (a b : List D) :
    ((EdgePeelingAlgorithm.pickLargest ([a, b].filter (· ≠ []))).map List.length).getD 0 =
      max a.length b.length := by
  by_cases ha : a = []
  · subst a
    by_cases hb : b = []
    · subst b
      simp [EdgePeelingAlgorithm.pickLargest]
    · simp [EdgePeelingAlgorithm.pickLargest, hb]
  · by_cases hb : b = []
    · subst b
      simp [EdgePeelingAlgorithm.pickLargest, ha]
    · by_cases hab : b.length ≤ a.length
      · simp [EdgePeelingAlgorithm.pickLargest, ha, hb, hab]
      · simp [EdgePeelingAlgorithm.pickLargest, ha, hb, hab, Nat.le_of_not_ge hab]

/-- A realized ordered outcome determines the half-perimeter returned
by the largest-daughter rule, including an empty split or a tie. -/
theorem OrderedPeel.Realizes.pickLargest_halfPerim {A : EdgePeelingAlgorithm} {m : BMap} [Finite m.Dart]
    {j p : ℕ} {o : OrderedPeel} (h : o.Realizes A m j p)
    {d : m.Dart} (hd : A.next m (A.explore m j) = some d)
    {cy : List m.Dart} (hc : cy ∈ (A.explore m j).holes) (hdc : d ∈ cy) :
    ((EdgePeelingAlgorithm.pickLargest (peelHole (A.explore m j).faces d (after d cy))).map
      List.length).getD 0 / 2 = o.keepLargest p := by
  have hF := frontier_of_reachable (perimeter_pos m) (explore_reachable A m j)
  cases o with
  | discovery k =>
    obtain ⟨b, c, hb, hc', hbc, hlen, hf, hdeg⟩ := realized_discovery_geometry h
    have he := Option.some.inj (hd.symm.trans hb)
    subst b
    have hec := frontier_hole_eq_of_common_dart hF hc hc' hdc hbc
    subst c
    have hafter := congrArg List.length (cons_after hdc)
    rw [List.length_cons, List.length_rotate] at hafter
    rw [faceDeg_eq_period] at hdeg
    simp only [peelHole, ite_eq_right hf, EdgePeelingAlgorithm.pickLargest, List.find?_cons,
      List.forall_mem_singleton, le_refl, decide_true, Option.map_some, Option.getD_some,
      List.length_append, List.length_map, List.length_range, OrderedPeel.keepLargest]
    omega
  | gluing a b =>
    obtain ⟨d', c, hd', hc', hdc', hf, _, ha, hb⟩ := realized_gluing_geometry h
    have he := Option.some.inj (hd.symm.trans hd')
    subst d'
    have hec := frontier_hole_eq_of_common_dart hF hc hc' hdc hdc'
    subst c
    rw [peelHole_eq_gluingDaughters hf, pickLargest_gluing_length, ha, hb]
    change max (2 * a) (2 * b) / 2 = max a b
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab, max_eq_right (Nat.mul_le_mul_left 2 hab)]
      omega
    · rw [max_eq_left hba, max_eq_left (Nat.mul_le_mul_left 2 hba)]
      omega

/-- At the first peel of a distinguished largest cycle, the next
observed perimeter is the larger of the ordered daughters in a gluing. -/
theorem OrderedPeel.Realizes.perimLargest_succ {A : EdgePeelingAlgorithm} {m : BMap} [Finite m.Dart]
    {i r j p : ℕ} {o : OrderedPeel} {cy : List m.Dart} {d : m.Dart}
    (ho : o.Realizes A m j p)
    (hi : A.distSeq m EdgePeelingAlgorithm.pickLargest i = (r, some cy))
    (hr : r ≤ j) (hd : A.next m (A.explore m j) = some d) (hdc : d ∈ cy)
    (hf : ∀ t, r ≤ t → t < j → ∀ b ∈ cy, A.next m (A.explore m t) ≠ some b) :
    A.perimLargest m (i + 1) = o.keepLargest p := by
  have hc := distSeq_some_mem_holes A m _ (fun h => List.mem_of_find?_eq_some h) i hi
  have hcj := mem_holes_of_unpeeled A m hr hc hf
  unfold EdgePeelingAlgorithm.perimLargest EdgePeelingAlgorithm.distHalfPerim
  rw [distSeq_succ_of_first A m _ hi hr hd hdc hf]
  exact ho.pickLargest_halfPerim hd hcj hdc

end GrowthFragmentationMartingales.P66
