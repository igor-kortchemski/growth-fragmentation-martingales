/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.WatchedCylinder
public import GrowthFragmentationMartingales.Proofs.T68.WatchedFrontier
public import GrowthFragmentationMartingales.Proofs.P63.CutGeometry

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.T68

set_option backward.isDefEq.respectTransparency false

/-- The selected daughter occurs at the global time immediately after the watched peel. -/
theorem WatchedPeel.daughter_mem {m : BMap} {A : EdgePeelingAlgorithm}
    {pick : List (List m.Dart) → Option (List m.Dart)} {i : ℕ}
    (T : WatchedPeel A m pick i) (hpick : ∀ l c, pick l = some c → c ∈ l) :
    T.daughter ∈ (A.explore m (T.time + 1)).holes := by
  rw [EdgePeelingAlgorithm.explore, T.next_eq]
  exact List.mem_flatMap.mpr ⟨T.cycle, T.cycle_mem hpick, by
    rw [ite_eq_left T.dart_mem]
    exact hpick _ _ T.daughter_eq⟩

/-- A non-cemetery watched letter and its signed perimeter increment recover
the exact geometric peel at the corresponding global time. -/
theorem WatchedPeel.realizes {m : BMap} (hm : HasFiniteApproximants m)
    {A : EdgePeelingAlgorithm} {pick : List (List m.Dart) → Option (List m.Dart)} {i : ℕ}
    (T : WatchedPeel A m pick i) (hpick : ∀ l c, pick l = some c → c ∈ l)
    {p p' : ℕ} (hcy : T.cycle.length = 2 * p)
    (hinc : (p' : ℤ) = p + T.letter.increment) :
    RealizedLetter (m := m) A T.time p p' T.letter ∧ T.daughter.length = 2 * p' := by
  let e := A.explore m T.time
  let out := peelHole e.faces T.dart (after T.dart T.cycle)
  have hc := T.cycle_mem hpick
  obtain ⟨l, r, hholes⟩ := List.append_of_mem hc
  have hmem : T.daughter ∈ out := hpick _ _ T.daughter_eq
  have heven (b : List m.Dart) (hb : b ∈ out) : Even b.length := by
    obtain ⟨v, hfin, f, hiso⟩ := exists_finite_explore_same A m hm (T.time + 1)
    let : Finite v.Dart := hfin
    have H := explore_cutGeometry A (T.time + 1) ⟨f, hiso⟩ hm
    apply H.even
    rw [EdgePeelingAlgorithm.explore, T.next_eq]
    exact List.mem_flatMap.mpr ⟨T.cycle, hc, by rwa [ite_eq_left T.dart_mem]⟩
  have hrot := congrArg List.length (cons_after T.dart_mem)
  simp only [List.length_cons, List.length_rotate] at hrot
  by_cases hf : m.leftFace T.dart ∈ e.faces
  · have hop : m.edge T.dart ∈ after T.dart T.cycle := by
      obtain ⟨v, hfin, f, hiso⟩ := exists_finite_explore_same A m hm T.time
      let : Finite v.Dart := hfin
      have Hd := explored_disjoint_inside A T.time ⟨f, hiso⟩ hm hc
      have H : m.edge T.dart ∈ T.cycle := by
        by_contra hn
        exact Set.disjoint_left.mp Hd hf ⟨T.dart, T.dart_mem, hn, .refl⟩
      have hr : List.Perm (T.dart :: after T.dart T.cycle) T.cycle := by
        rw [cons_after T.dart_mem]
        exact List.rotate_perm _ _
      exact (List.mem_cons.mp (hr.mem_iff.mpr H)).resolve_left (m.edge_ne _)
    let front := gluingFront T.dart T.cycle
    let back := gluingBack T.dart T.cycle
    have hD : out = [front, back].filter (· ≠ []) := peelHole_eq_gluingDaughters hf
    have even_both (z : List m.Dart) (hz : z ∈ [front, back]) : Even z.length := by
      by_cases hn : z = []
      · simp [hn]
      · apply heven
        rw [hD]
        exact List.mem_filter.mpr ⟨hz, decide_eq_true hn⟩
    obtain ⟨a, ha⟩ := even_both front (by simp)
    obtain ⟨b, hb⟩ := even_both back (by simp)
    have ha' : front.length = 2*a := by omega
    have hb' : back.length = 2*b := by omega
    have hlen := congrArg List.length (split_arc_at hop)
    change (after T.dart T.cycle).length = (front ++ m.edge T.dart :: back).length at hlen
    simp only [List.length_append, List.length_cons] at hlen
    have hp : p = a + b + 1 := by omega
    rw [hD] at hmem
    by_cases hfront : T.daughter = front
    · have hlet : T.letter = .gluing b true := by
        rw [WatchedPeel.letter, ite_eq_right (not_not_intro hf), ite_eq_left hfront]
        change OrientedStep.gluing (back.length / 2) true = _
        rw [hb', Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      rw [hlet, OrientedStep.increment] at hinc
      have hpp : p' = a := by omega
      exact ⟨by rw [hlet, hp, hpp]; exact .front T.next_eq hholes T.dart_mem hf hop ha' hb',
        by rw [hfront, ha', hpp]⟩
    · have hback : T.daughter = back := by simpa [hfront] using (List.mem_filter.mp hmem).1
      have hlet : T.letter = .gluing a false := by
        rw [WatchedPeel.letter, ite_eq_right (not_not_intro hf), ite_eq_right hfront]
        change OrientedStep.gluing (front.length / 2) false = _
        rw [ha', Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      rw [hlet, OrientedStep.increment] at hinc
      have hpp : p' = b := by omega
      exact ⟨by rw [hlet, hp, hpp]; exact .back T.next_eq hholes T.dart_mem hf hop ha' hb',
        by rw [hback, hb', hpp]⟩
  · obtain ⟨j, hj⟩ := m.even_degree T.dart
    have hperiod : 0 < Function.minimalPeriod m.face T.dart := by
      obtain ⟨a, ha, _⟩ := exists_face_pow (m := m) (d := T.dart) rfl
      omega
    let k := j - 1
    have hdeg := faceDeg_eq_period m T.dart
    have hd : m.faceDeg (m.leftFace T.dart) = 2 * (k + 1) := by dsimp [k]; omega
    have hlet : T.letter = .discovery k := by
      rw [WatchedPeel.letter, ite_eq_left hf, hd, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      simp
    rw [hlet, OrientedStep.increment] at hinc
    have hpp : p' = p + k := by omega
    refine ⟨by rw [hlet, hpp]; exact .discovery T.next_eq hholes T.dart_mem hf hcy hd, ?_⟩
    have hout : out = [((List.range (Function.minimalPeriod m.face T.dart - 1)).map
      (fun a => m.edge ((m.face ^ (Function.minimalPeriod m.face T.dart - 1 - a)) T.dart))) ++
        after T.dart T.cycle] := ite_eq_right hf
    rw [hout, List.mem_singleton] at hmem
    rw [hmem, List.length_append, List.length_map, List.length_range, hpp]
    omega

/-- A non-cemetery watched peel advances to its recorded daughter. -/
theorem WatchedPeel.succ_eq {m : BMap} {A : EdgePeelingAlgorithm}
    {pick : List (List m.Dart) → Option (List m.Dart)} {i : ℕ}
    (T : WatchedPeel A m pick i) :
    A.distSeq m pick (i+1) = (T.time+1, some T.daughter) := by
  rw [distSeq_succ_of_first A m pick T.start_eq T.start_le T.next_eq T.dart_mem T.first,
    T.daughter_eq]

/-- An admissible watched prefix of the largest-hole rule realizes its
geometric word. The watch runs without skipping a global step throughout
the localization window. -/
theorem geometricWordEvent_of_watched {m : BMap} (hm : HasFiniteApproximants m)
    {anchor n : ℕ} (h0 : 0 < anchor) (P : ℕ → ℕ) (word : ℕ → OrientedStep)
    (hper : m.perimeter = 2 * anchor) (hP : P 0 = anchor)
    (hw : ∀ i ≤ n, 3 * anchor ≤ 4 * P i ∧ 4 * P i ≤ 5 * anchor)
    (hinc : ∀ i < n, (P (i + 1) : ℤ) = P i + (word i).increment)
    (pick : List (List m.Dart) → Option (List m.Dart))
    (hmem : ∀ l c, pick l = some c → c ∈ l)
    (hobs : orientedPrefix largestLayerAlgorithm m pick n = fun i => some (word i.val)) :
    m ∈ geometricWordEvent largestLayerAlgorithm anchor n P word ∧
      ∀ i ≤ n, ∃ c ∈ (largestLayerAlgorithm.explore m i).holes,
        c.length = 2 * P i ∧ largestLayerAlgorithm.distSeq m pick i = (i, some c) := by
  let A := largestLayerAlgorithm
  have H (i : ℕ) (hi : i ≤ n) :
      (∀ j < i, RealizedLetter (m := m) A j (P j) (P (j+1)) (word j)) ∧
      ∃ c ∈ (A.explore m i).holes, c.length = 2 * P i ∧ A.distSeq m pick i = (i, some c) := by
    induction i with
    | zero =>
      refine ⟨by simp, m.boundary, List.mem_singleton_self _, ?_, rfl⟩
      rw [length_boundary, hper, hP]
    | succ i ih =>
      have hil : i < n := Nat.lt_of_succ_le hi
      obtain ⟨hletters, c, hc, hlen, hs⟩ := ih hil.le
      obtain ⟨v, hfin, hp, hv, hfocus⟩ := exists_realized_word h0 i P word hP
        (fun j hj => hw j (hj.trans hil.le)) (fun j hj => hinc j (hj.trans hil))
      let : Finite v.Dart := hfin
      obtain ⟨f, hf⟩ := same_history_of_realized_word A (hp.trans hper.symm) i P word hv hletters
      obtain ⟨b, hb, hbl, hside⟩ := hfocus.map hf
      have hlarge : anchor < 2 * P i := by have H := (hw i hil.le).1; omega
      have hcb : c = b := by
        by_contra hn
        have hh := hside c hc hn
        omega
      have hne : c ≠ [] := by intro e; rw [e] at hlen; simp at hlen; omega
      obtain ⟨d, hdc, hd⟩ := largestLayerAlgorithm_next_mem_of_strict hc hne (fun z hz hne' => by
        have hh := hside z hz (fun h => hne' (h.trans hcb.symm))
        omega)
      obtain ⟨T, hT⟩ := (orientedPrefix_fibre_iff_watched A m pick
        (fun j : Fin n => word j.val)).mp hobs ⟨i, hil⟩
      have he := Prod.mk.inj (T.start_eq.symm.trans hs)
      have hTc : T.cycle = c := Option.some.inj he.2
      have htime : T.time = i := by
        have hle : i ≤ T.time := he.1.ge.trans T.start_le
        by_contra hn
        have hh : i < T.time := lt_of_le_of_ne hle (Ne.symm hn)
        exact T.first i he.1.le hh d (hTc.symm ▸ hdc) hd
      obtain ⟨hr, hchild⟩ := T.realizes hm hmem (hTc.symm ▸ hlen) (hT.symm ▸ hinc i hil)
      have hd' := T.daughter_mem hmem
      have hs' := T.succ_eq
      rw [htime, hT] at hr
      rw [htime] at hd' hs'
      exact ⟨fun j hj => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim
        (hletters j) (fun h => h.symm ▸ hr), T.daughter, hd', hchild, hs'⟩
  exact ⟨⟨hper, (H n le_rfl).1⟩, fun i hi => (H i hi).2⟩

/-- At the end of a nonempty observed word the continued daughter contains
the mark used by the selector. -/
theorem mark_of_watched_prefix_terminal {m : BMap} {A : EdgePeelingAlgorithm}
    (mark : List m.Dart → Prop) [DecidablePred mark] {n t : ℕ} (hn : 0 < n)
    (word : Fin n → OrientedStep)
    (hobs : orientedPrefix A m (fun l => l.find? (fun c => decide (mark c))) n =
      fun i => some (word i))
    {c : List m.Dart}
    (hc : A.distSeq m (fun l => l.find? (fun c => decide (mark c))) n = (t, some c)) : mark c := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨T, _⟩ := (orientedPrefix_fibre_iff_watched A m _ word).mp hobs ⟨i, Nat.lt_succ_self _⟩
  have h := Option.some.inj (Prod.mk.inj (T.succ_eq.symm.trans hc)).2
  have hh : decide (mark T.daughter) = true :=
    List.find?_some (p := fun b => decide (mark b)) T.daughter_eq
  exact h ▸ of_decide_eq_true hh

/-- On maps of the specified perimeter the complete watched singleton is
exactly its marked geometric cylinder. The terminal slot is fixed by the
geometric history, and the mark conditions concern only existing holes. -/
theorem watched_iff_marked_geometric {m : BMap} (hm : HasFiniteApproximants m)
    {anchor n : ℕ} (h0 : 0 < anchor) (hn : 0 < n) (P : ℕ → ℕ) (word : ℕ → OrientedStep)
    (hper : m.perimeter = 2 * anchor) (hP : P 0 = anchor)
    (hw : ∀ i ≤ n, 3 * anchor ≤ 4 * P i ∧ 4 * P i ≤ 5 * anchor)
    (hinc : ∀ i < n, (P (i+1) : ℤ) = P i + (word i).increment)
    (mark : List m.Dart → Prop) [DecidablePred mark] (j : ℕ)
    (hslot : m ∈ geometricWordEvent largestLayerAlgorithm anchor n P word →
      ∃ b, (largestLayerAlgorithm.explore m n).holes[j]? = some b ∧ b.length = 2 * P n ∧
        ∀ z ∈ (largestLayerAlgorithm.explore m n).holes, z ≠ b → z.length ≤ anchor)
    (hex : ∀ b ∈ (largestLayerAlgorithm.explore m n).holes, mark b →
      ∀ i ≤ n, ∃ c ∈ (largestLayerAlgorithm.explore m i).holes, mark c)
    (huniq : m ∈ geometricWordEvent largestLayerAlgorithm anchor n P word →
      ∀ b ∈ (largestLayerAlgorithm.explore m n).holes, mark b →
      ∀ c ∈ (largestLayerAlgorithm.explore m n).holes, mark c → c = b) :
    let A := largestLayerAlgorithm
    let pick := fun l : List (List m.Dart) => l.find? (fun c => decide (mark c))
    (orientedPrefix A m pick n = fun i => some (word i.val)) ↔
      m ∈ geometricWordEvent A anchor n P word ∧
        ∀ b, (A.explore m n).holes[j]? = some b → mark b := by
  dsimp only
  constructor
  · intro h
    obtain ⟨he, hseq⟩ := geometricWordEvent_of_watched hm h0 P word hper hP hw hinc _
      (fun _ _ => List.mem_of_find?_eq_some) h
    obtain ⟨b, hb, _, hs⟩ := hslot he
    obtain ⟨c, hc, hlen, hseq'⟩ := hseq n le_rfl
    have H : c = b := by
      by_contra hc'
      have hh := hs c hc hc'
      have hwin := (hw n le_rfl).1
      omega
    have hmark := mark_of_watched_prefix_terminal mark hn (fun i => word i.val) h hseq'
    refine ⟨he, fun a ha => ?_⟩
    exact (H.trans (Option.some.inj (hb.symm.trans ha))) ▸ hmark
  · rintro ⟨he, hmark⟩
    obtain ⟨b, hb, hlen, _⟩ := hslot he
    have hmem := List.mem_of_getElem? hb
    exact (geometricWordEvent_watched_of_terminal h0 P word hP hw hinc he mark
      (hex b hmem (hmark b hb)) hmem hlen (huniq he b hmem (hmark b hb))).2

end GrowthFragmentationMartingales.T68
