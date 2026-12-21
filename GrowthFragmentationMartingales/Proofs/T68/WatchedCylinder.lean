/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.RealizeLetter
public import GrowthFragmentationMartingales.Proofs.T68.InfiniteLayers

@[expose] public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.T68

set_option backward.isDefEq.respectTransparency false

private theorem eq_of_large {m : BMap} {e : WithHoles m.toRootedMap}
    {anchor : ℕ} {c : List m.Dart} (h : ∀ z ∈ e.holes, z ≠ c → z.length ≤ anchor)
    {z : List m.Dart} (hz : z ∈ e.holes) (hl : anchor < z.length) : z = c := by
  by_contra hn
  exact (not_lt_of_ge (h z hz hn)) hl

private theorem side_survives {m : BMap} {A : EdgePeelingAlgorithm} {i : ℕ}
    (F : Frontier (A.explore m i)) {d : m.Dart} {c z : List m.Dart}
    (hc : c ∈ (A.explore m i).holes) (hd : A.next m (A.explore m i) = some d)
    (hdc : d ∈ c) (hz : z ∈ (A.explore m i).holes) (hne : z ≠ c) :
    z ∈ (A.explore m (i + 1)).holes := by
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hc
  obtain ⟨k, hk⟩ := List.mem_iff_get.mp hz
  have hj' : (A.explore m i).holes[j.val] = c := hj
  have hk' : (A.explore m i).holes[k.val] = z := hk
  have H := List.pairwise_iff_getElem.mp F.holes_disjoint
  have hz' : d ∉ z := by
    intro hdz
    rcases lt_trichotomy j.val k.val with h | h | h
    · exact List.disjoint_left.mp (H j.val k.val j.isLt k.isLt h)
        (hj'.symm ▸ hdc) (hk'.symm ▸ hdz)
    · exact hne (hk.symm.trans ((congrArg _ (Fin.ext h.symm)).trans hj))
    · exact List.disjoint_left.mp (H k.val j.val k.isLt j.isLt h)
        (hk'.symm ▸ hdz) (hj'.symm ▸ hdc)
  rw [EdgePeelingAlgorithm.explore, hd]
  exact List.mem_flatMap.mpr ⟨z, hz, by simp [hz']⟩

/-- An admissible geometric step retains a daughter in the window, while all
other holes of the old frontier survive untouched. -/
theorem RealizedLetter.focused_move {m : BMap} {A : EdgePeelingAlgorithm}
    {i anchor p p' : ℕ} {s : OrientedStep} (T : RealizedLetter (m := m) A i p p' s)
    (F : Frontier (A.explore m i))
    {c c' : List m.Dart}
    (hb : 3 * anchor ≤ 4 * p) (ha : 4 * p ≤ 5 * anchor) (hb' : 3 * anchor ≤ 4 * p')
    (h0 : 0 < anchor)
    (H : ∀ z ∈ (A.explore m i).holes, z ≠ c → z.length ≤ anchor)
    (H' : ∀ z ∈ (A.explore m (i + 1)).holes, z ≠ c' → z.length ≤ anchor) :
    ∃ d ∈ c, A.next m (A.explore m i) = some d ∧
      c' ∈ peelHole (A.explore m i).faces d (after d c) ∧
      (∀ z ∈ (A.explore m i).holes, z ≠ c → z ∈ (A.explore m (i + 1)).holes) ∧
      ∀ pick : List (List m.Dart) → Option (List m.Dart),
        A.distSeq m pick i = (i, some c) →
        pick (peelHole (A.explore m i).faces d (after d c)) = some c' →
        A.distSeq m pick (i + 1) = (i + 1, some c') ∧
        orientedObservation A m pick i = some s := by
  have hp : anchor < 2 * p := by omega
  have hp' : anchor < 2 * p' := by omega
  cases T with
  | @discovery d l r cy hd hc hdc hf p k hcy hface =>
    have hm : cy ∈ (A.explore m i).holes := hc.symm ▸ List.mem_append_right _ (List.mem_cons_self ..)
    have he := eq_of_large H hm (hcy.symm ▸ hp)
    subst cy
    let child := ((List.range (Function.minimalPeriod m.face d - 1)).map
      (fun j => m.edge ((m.face ^ (Function.minimalPeriod m.face d - 1 - j)) d))) ++ after d c
    have hD : peelHole (A.explore m i).faces d (after d c) = [child] :=
      ite_eq_right hf
    have hl := congrArg List.length (cons_after hdc)
    simp only [List.length_cons, List.length_rotate] at hl
    have hdeg := faceDeg_eq_period m d
    have hlen : child.length = 2 * (p + k) := by
      simp only [child, List.length_append, List.length_map, List.length_range]
      omega
    have hmem : child ∈ (A.explore m (i + 1)).holes := by
      rw [EdgePeelingAlgorithm.explore, hd]
      exact List.mem_flatMap.mpr ⟨c, hm, by rw [ite_eq_left hdc, hD]; simp⟩
    have he' := eq_of_large H' hmem (hlen.symm ▸ hp')
    refine ⟨d, hdc, hd, ?_, fun z hz hn => side_survives F hm hd hdc hz hn, ?_⟩
    · rw [← he', hD]
      exact List.mem_singleton_self _
    · intro pick hs hpick
      have ht := distSeq_succ_of_first A m pick hs le_rfl hd hdc (by omega)
      rw [hpick] at ht
      refine ⟨ht, ?_⟩
      rw [orientedObservation_discovery A m pick hs ht le_rfl hd hf, hface]
      congr 2
      omega
  | @front d l r cy hd hc hdc hf hop a b hfront hback =>
    have hl := congrArg List.length (split_arc_at hop)
    have hcy := congrArg List.length (cons_after hdc)
    change (after d cy).length = (gluingFront d cy ++ m.edge d :: gluingBack d cy).length at hl
    simp only [List.length_append, List.length_cons] at hl
    simp only [List.length_cons, List.length_rotate] at hcy
    have hm : cy ∈ (A.explore m i).holes := hc.symm ▸ List.mem_append_right _ (List.mem_cons_self ..)
    have he := eq_of_large H hm (by omega)
    subst cy
    have hD := peelHole_eq_gluingDaughters (c := c) hf
    have hn : gluingFront d c ≠ [] := by intro h; rw [h] at hfront; simp at hfront; omega
    have hchild : gluingFront d c ∈ peelHole (A.explore m i).faces d (after d c) := by
      rw [hD]
      exact List.mem_filter.mpr ⟨by simp, decide_eq_true hn⟩
    have hmem : gluingFront d c ∈ (A.explore m (i + 1)).holes := by
      rw [EdgePeelingAlgorithm.explore, hd]
      exact List.mem_flatMap.mpr ⟨c, hm, by rwa [ite_eq_left hdc]⟩
    have he' := eq_of_large H' hmem (by omega)
    refine ⟨d, hdc, hd, he' ▸ hchild, fun z hz hn => side_survives F hm hd hdc hz hn, ?_⟩
    intro pick hs hpick
    have ht := distSeq_succ_of_first A m pick hs le_rfl hd hdc (by omega)
    rw [hpick] at ht
    refine ⟨ht, ?_⟩
    rw [orientedObservation_gluing A m pick hs ht le_rfl hd hf, ite_eq_left he'.symm, hback]
    congr 2
    omega
  | @back d l r cy hd hc hdc hf hop a b hfront hback =>
    have hl := congrArg List.length (split_arc_at hop)
    have hcy := congrArg List.length (cons_after hdc)
    change (after d cy).length = (gluingFront d cy ++ m.edge d :: gluingBack d cy).length at hl
    simp only [List.length_append, List.length_cons] at hl
    simp only [List.length_cons, List.length_rotate] at hcy
    have hm : cy ∈ (A.explore m i).holes := hc.symm ▸ List.mem_append_right _ (List.mem_cons_self ..)
    have he := eq_of_large H hm (by omega)
    subst cy
    have hD := peelHole_eq_gluingDaughters (c := c) hf
    have hn : gluingBack d c ≠ [] := by intro h; rw [h] at hback; simp at hback; omega
    have hchild : gluingBack d c ∈ peelHole (A.explore m i).faces d (after d c) := by
      rw [hD]
      exact List.mem_filter.mpr ⟨by simp, decide_eq_true hn⟩
    have hmem : gluingBack d c ∈ (A.explore m (i + 1)).holes := by
      rw [EdgePeelingAlgorithm.explore, hd]
      exact List.mem_flatMap.mpr ⟨c, hm, by rwa [ite_eq_left hdc]⟩
    have he' := eq_of_large H' hmem (by omega)
    have hne : c' ≠ gluingFront d c := by
      intro h
      have heq := congrArg List.length (he'.trans h)
      omega
    refine ⟨d, hdc, hd, he' ▸ hchild, fun z hz hn => side_survives F hm hd hdc hz hn, ?_⟩
    intro pick hs hpick
    have ht := distSeq_succ_of_first A m pick hs le_rfl hd hdc (by omega)
    rw [hpick] at ht
    refine ⟨ht, ?_⟩
    rw [orientedObservation_gluing A m pick hs ht le_rfl hd hf, ite_eq_right hne, hfront]
    congr 2
    omega

private theorem find_unique_mark {D : Type*} (mark : D → Prop) [DecidablePred mark]
    {l : List D} {a : D} (ha : a ∈ l) (hm : mark a) (hu : ∀ b ∈ l, mark b → b = a) :
    l.find? (fun b => decide (mark b)) = some a := by
  cases h : l.find? (fun b => decide (mark b)) with
  | none =>
    have H := List.find?_eq_none.mp h a ha
    exact (H (decide_eq_true hm)).elim
  | some b =>
    have hb : decide (mark b) = true := List.find?_some (p := fun b => decide (mark b)) h
    exact congrArg some (hu b (List.mem_of_find?_eq_some h) (of_decide_eq_true hb))

private theorem geometricWordEvent_frontier {m : BMap} {anchor n : ℕ} (h0 : 0 < anchor)
    (P : ℕ → ℕ) (word : ℕ → OrientedStep) (hP : P 0 = anchor)
    (hw : ∀ i ≤ n, 3 * anchor ≤ 4 * P i ∧ 4 * P i ≤ 5 * anchor)
    (hinc : ∀ i < n, (P (i + 1) : ℤ) = P i + (word i).increment)
    (hm : m ∈ geometricWordEvent largestLayerAlgorithm anchor n P word)
    (i : ℕ) (hi : i ≤ n) :
    Frontier (largestLayerAlgorithm.explore m i) ∧
      FocusedFrontier (largestLayerAlgorithm.explore m i) anchor (P i) := by
  let A := largestLayerAlgorithm
  change m.perimeter = 2 * anchor ∧
    ∀ j < n, RealizedLetter (m := m) A j (P j) (P (j + 1)) (word j) at hm
  obtain ⟨v, hfin, hp, hv, hfocus⟩ := exists_realized_word h0 i P word hP
    (fun j hj => hw j (hj.trans hi)) (fun j hj => hinc j (hj.trans_le hi))
  let : Finite v.Dart := hfin
  obtain ⟨f, hf⟩ := same_history_of_realized_word A (hp.trans hm.1.symm) i P word hv
    (fun j hj => hm.2 j (hj.trans_le hi))
  have hr := explore_reachable A v i
  exact ⟨frontier_of_same hf (frontier_of_reachable (perimeter_pos v) hr)
    (valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m i))
    (frontier_chain_of_reachable hr), hfocus.map hf⟩

/-- The watched word and its clock agree with the consecutive focused peels
when the mark is present at all prefixes and has a unique terminal hole.
A small side hole survives to the terminal frontier and therefore cannot
have been selected at an earlier split. -/
theorem geometricWordEvent_watched_of_terminal {m : BMap} {anchor n : ℕ} (h0 : 0 < anchor)
    (P : ℕ → ℕ) (word : ℕ → OrientedStep) (hP : P 0 = anchor)
    (hw : ∀ i ≤ n, 3 * anchor ≤ 4 * P i ∧ 4 * P i ≤ 5 * anchor)
    (hinc : ∀ i < n, (P (i + 1) : ℤ) = P i + (word i).increment)
    (hm : m ∈ geometricWordEvent largestLayerAlgorithm anchor n P word)
    (mark : List m.Dart → Prop) [DecidablePred mark]
    (hex : ∀ i ≤ n, ∃ c ∈ (largestLayerAlgorithm.explore m i).holes, mark c)
    {terminal : List m.Dart}
    (ht : terminal ∈ (largestLayerAlgorithm.explore m n).holes)
    (hlen : terminal.length = 2 * P n)
    (huniq : ∀ c ∈ (largestLayerAlgorithm.explore m n).holes, mark c → c = terminal) :
    let pick := fun l : List (List m.Dart) => l.find? (fun c => decide (mark c))
    (∀ i ≤ n, ∃ c ∈ (largestLayerAlgorithm.explore m i).holes,
      c.length = 2 * P i ∧ largestLayerAlgorithm.distSeq m pick i = (i, some c) ∧ mark c) ∧
    orientedPrefix largestLayerAlgorithm m pick n = fun i => some (word i.val) := by
  change m.perimeter = 2 * anchor ∧
    ∀ i < n, RealizedLetter (m := m) largestLayerAlgorithm i (P i) (P (i + 1)) (word i) at hm
  let A := largestLayerAlgorithm
  let pick := fun l : List (List m.Dart) => l.find? (fun c => decide (mark c))
  change (∀ i ≤ n, ∃ c ∈ (A.explore m i).holes,
    c.length = 2 * P i ∧ A.distSeq m pick i = (i, some c) ∧ mark c) ∧
    orientedPrefix A m pick n = _
  have Hall := geometricWordEvent_frontier h0 P word hP hw hinc hm
  have H (i : ℕ) : i ≤ n → ∃ c ∈ (A.explore m i).holes,
      c.length = 2 * P i ∧ ∀ z ∈ (A.explore m i).holes, z ≠ c → z.length ≤ anchor :=
    fun hi => (Hall i hi).2
  have H' (i : ℕ) : ∃ c : List m.Dart, i ≤ n →
      c ∈ (A.explore m i).holes ∧ c.length = 2 * P i ∧
        ∀ z ∈ (A.explore m i).holes, z ≠ c → z.length ≤ anchor := by
    by_cases hi : i ≤ n
    · obtain ⟨c, hc, hp, hz⟩ := H i hi
      exact ⟨c, fun _ => ⟨hc, hp, hz⟩⟩
    · exact ⟨[], fun h => (hi h).elim⟩
  choose c hc using H'
  have large (i : ℕ) (hi : i ≤ n) : anchor < (c i).length := by
    have hl := (hc i hi).2.1
    have hb := (hw i hi).1
    omega
  have hterminal : terminal = c n := eq_of_large (hc n le_rfl).2.2 ht (by
    have h := large n le_rfl
    rw [(hc n le_rfl).2.1] at h
    simpa only [hlen] using h)
  have move (i : ℕ) (hi : i < n) :=
    (hm.2 i hi).focused_move (Hall i hi.le).1 (hw i hi.le).1 (hw i hi.le).2
      (hw (i + 1) (Nat.succ_le_of_lt hi)).1 h0 (hc i hi.le).2.2
      (hc (i + 1) (Nat.succ_le_of_lt hi)).2.2
  have side (i : ℕ) (hi : i ≤ n) (z : List m.Dart) (hz : z ∈ (A.explore m i).holes)
      (hne : z ≠ c i) : z ∈ (A.explore m n).holes ∧ z ≠ terminal := by
    have hsmall := (hc i hi).2.2 z hz hne
    have hpersist (j : ℕ) (hij : i ≤ j) (hjn : j ≤ n) : z ∈ (A.explore m j).holes := by
      induction j, hij using Nat.le_induction with
      | base => exact hz
      | succ j hij ih =>
        have hj : j < n := by omega
        obtain ⟨_, _, _, _, hstay, _⟩ := move j hj
        exact hstay z (ih hj.le) (fun h => (not_le_of_gt (large j hj.le)) (h ▸ hsmall))
    exact ⟨hpersist n hi le_rfl, fun h => (not_le_of_gt (large n le_rfl))
      (hterminal ▸ h ▸ hsmall)⟩
  have unique (i : ℕ) (hi : i ≤ n) (z : List m.Dart) (hz : z ∈ (A.explore m i).holes)
      (hh : mark z) : z = c i := by
    by_contra hn
    obtain ⟨hz', hn'⟩ := side i hi z hz hn
    exact hn' (huniq z hz' hh)
  have marks (i : ℕ) (hi : i ≤ n) : mark (c i) := by
    obtain ⟨z, hz, hh⟩ := hex i hi
    exact unique i hi z hz hh ▸ hh
  have step (i : ℕ) (hi : i < n) (hs : A.distSeq m pick i = (i, some (c i))) :
      A.distSeq m pick (i+1) = (i+1, some (c (i+1))) ∧
        orientedObservation A m pick i = some (word i) := by
    obtain ⟨d, hdc, hd, hc', _, hstep⟩ := move i hi
    apply hstep pick hs
    apply find_unique_mark mark hc' (marks _ (Nat.succ_le_of_lt hi))
    intro z hz hmark
    apply unique _ (Nat.succ_le_of_lt hi) z _ hmark
    rw [EdgePeelingAlgorithm.explore, hd]
    exact List.mem_flatMap.mpr ⟨c i, (hc i hi.le).1, by rwa [ite_eq_left hdc]⟩
  have hseq (i : ℕ) (hi : i ≤ n) : A.distSeq m pick i = (i, some (c i)) := by
    induction i with
    | zero =>
      have hz := (hc 0 hi).1
      change c 0 ∈ [m.boundary] at hz
      rw [List.mem_singleton.mp hz]
      rfl
    | succ i ih =>
      have hil : i < n := by omega
      exact (step i hil (ih hil.le)).1
  refine ⟨fun i hi => ⟨c i, (hc i hi).1, (hc i hi).2.1, hseq i hi, marks i hi⟩, ?_⟩
  funext i
  exact (step i i.isLt (hseq i i.isLt.le)).2

/-- The locally largest rule watches every letter of an admissible focused word.
The preferred daughter has strictly larger perimeter than every side hole. -/
theorem geometricWordEvent_watched_largest {m : BMap} {anchor n : ℕ} (h0 : 0 < anchor)
    (P : ℕ → ℕ) (word : ℕ → OrientedStep) (hP : P 0 = anchor)
    (hw : ∀ i ≤ n, 3 * anchor ≤ 4 * P i ∧ 4 * P i ≤ 5 * anchor)
    (hinc : ∀ i < n, (P (i + 1) : ℤ) = P i + (word i).increment)
    (hm : m ∈ geometricWordEvent largestLayerAlgorithm anchor n P word) :
    orientedPrefix largestLayerAlgorithm m EdgePeelingAlgorithm.pickLargest n =
      fun i => some (word i.val) := by
  let A := largestLayerAlgorithm
  let pick := @EdgePeelingAlgorithm.pickLargest m.Dart
  have Hall := geometricWordEvent_frontier h0 P word hP hw hinc hm
  have H (i : ℕ) : ∃ c : List m.Dart, i ≤ n →
      c ∈ (A.explore m i).holes ∧ c.length = 2 * P i ∧
        ∀ z ∈ (A.explore m i).holes, z ≠ c → z.length ≤ anchor := by
    by_cases hi : i ≤ n
    · obtain ⟨c, hc, hp, hz⟩ := (Hall i hi).2
      exact ⟨c, fun _ => ⟨hc, hp, hz⟩⟩
    · exact ⟨[], fun h => (hi h).elim⟩
  choose c hc using H
  have step (i : ℕ) (hi : i < n) (hs : A.distSeq m pick i = (i, some (c i))) :
      A.distSeq m pick (i+1) = (i+1, some (c (i+1))) ∧
        orientedObservation A m pick i = some (word i) := by
    have hj : i + 1 ≤ n := hi
    obtain ⟨d, hdc, hd, hchild, _, hstep⟩ :=
      (hm.2 i hi).focused_move (Hall i hi.le).1 (hw i hi.le).1 (hw i hi.le).2
        (hw _ hj).1 h0 (hc i hi.le).2.2 (hc _ hj).2.2
    apply hstep pick hs
    let l := peelHole (A.explore m i).faces d (after d (c i))
    have hsmall (z : List m.Dart) (hz : z ∈ l) (hne : z ≠ c (i+1)) :
        z.length < (c (i+1)).length := by
      have hmem : z ∈ (A.explore m (i+1)).holes := by
        rw [EdgePeelingAlgorithm.explore, hd]
        exact List.mem_flatMap.mpr ⟨c i, (hc i hi.le).1, by rwa [ite_eq_left hdc]⟩
      have hle := (hc _ hj).2.2 z hmem hne
      have hlen := (hc _ hj).2.1
      have hwindow := (hw _ hj).1
      omega
    change l.find? (fun z => decide (∀ z' ∈ l, z'.length ≤ z.length)) = some (c (i+1))
    apply find_unique_mark _ hchild
    · intro z hz
      by_cases he : z = c (i+1)
      · exact le_of_eq (congrArg List.length he)
      · exact (hsmall z hz he).le
    · intro z hz hmax
      by_contra he
      exact (not_le_of_gt (hsmall z hz he)) (hmax _ hchild)
  have hseq (i : ℕ) (hi : i ≤ n) : A.distSeq m pick i = (i, some (c i)) := by
    induction i with
    | zero =>
      have hz := (hc 0 hi).1
      change c 0 ∈ [m.boundary] at hz
      rw [List.mem_singleton.mp hz]
      rfl
    | succ i ih =>
      have hil : i < n := by omega
      exact (step i hil (ih hil.le)).1
  funext i
  exact (step i i.isLt (hseq i i.isLt.le)).2

end GrowthFragmentationMartingales.T68
