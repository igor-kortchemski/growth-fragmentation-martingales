/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.DiskReplay
public import GrowthFragmentationMartingales.Proofs.C67.DropGeometry

@[expose] public section

open PlanarMapsGrowthFragmentations WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.C67

open P63 PeelingD2

noncomputable def largestPosition (L : List ℕ) : Option ℕ :=
  L.findIdx? fun x => decide (∀ v ∈ L, v ≤ x)

/-- Keep track of the first largest replacement hole. In the exhaustive
variant, the policy starts exploring the other holes when that branch ends. -/
noncomputable def diskLargestPolicy (exhaustive : Bool) : DiskPeelingPolicy (Option ℕ) where
  initial := some 0
  choose i _ := if exhaustive then some (i.getD 0, 0) else i.map fun j => (j, 0)
  update i old new := i.bind fun j =>
    (largestPosition ((new.drop j).take (new.length + 1 - old.length))).map (j + ·)

private theorem largestPosition_get {D : Type} (L : List (List D)) :
    (largestPosition (L.map List.length)).bind (getElem? L) =
      EdgePeelingAlgorithm.pickLargest L := by
  rw [largestPosition, List.findIdx?_map, EdgePeelingAlgorithm.pickLargest,
    List.find?_eq_bind_findIdx?_getElem?]
  congr 2
  funext c
  simp only [Function.comp_apply]
  congr 1
  apply propext
  constructor
  · intro h d hd
    exact h _ (List.mem_map_of_mem hd)
  · rintro h _ hv
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hv
    exact h d hd

private theorem disk_peel_holes_append {m : BMap} {e : WithHoles m.toRootedMap}
    (hF : Frontier e) {p q : List (List m.Dart)} {c : List m.Dart} {d : m.Dart}
    (hc : e.holes = p ++ c :: q) (hd : d ∈ c) :
    (edgePeel e d).holes = p ++ peelHole e.faces d (after d c) ++ q := by
  have hpq := List.pairwise_append.mp (hc ▸ hF.holes_disjoint)
  have hp (a : List m.Dart) (ha : a ∈ p) : d ∉ a :=
    fun hm => List.disjoint_left.mp (hpq.2.2 _ ha _ (by simp)) hm hd
  have hq (a : List m.Dart) (ha : a ∈ q) : d ∉ a :=
    fun hm => List.disjoint_left.mp ((List.pairwise_cons.mp hpq.2.1).1 _ ha) hd hm
  let R (a : List m.Dart) := if d ∈ a then peelHole e.faces d (after d a) else [a]
  have hflat (L : List (List m.Dart)) (h : ∀ a ∈ L, d ∉ a) : L.flatMap R = L := by
    induction L with
    | nil => rfl
    | cons a L ih =>
      rw [List.flatMap_cons, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
      simp [R, h a List.mem_cons_self]
  change e.holes.flatMap R = _
  rw [hc, List.flatMap_append, List.flatMap_cons, hflat p hp, hflat q hq]
  simp [R, hd, List.append_assoc]

private theorem diskLargest_selected_some {ex : Bool} {m : BMap}
    {e : WithHoles m.toRootedMap} {i : ℕ} {c : List m.Dart} {d : m.Dart}
    (hc : e.holes[i]? = some c) (hd : getElem? c 0 = some d) :
    (diskLargestPolicy ex).selected e (some i) = some d := by
  rw [DiskPeelingPolicy.selected, diskLargestPolicy]
  cases ex <;> simp [StatefulPeeling.atPosition, hc, hd]

private theorem afterLocalReplacement {D : Type} (p B q : List (List D)) (c : List D) :
    let k := p.length
    let old := (p ++ c :: q).map List.length
    let new := (p ++ B ++ q).map List.length
    (new.drop k).take (new.length + 1 - old.length) = B.map List.length := by
  dsimp only
  simp only [List.map_append, List.map_cons, List.length_append, List.length_map, List.length_cons]
  have hlen : p.length + B.length + q.length + 1 - (p.length + (q.length + 1)) = B.length := by omega
  rw [hlen, List.append_assoc]
  simp only [← List.length_map (f := @List.length D) (as := p), List.drop_left,
    ← List.length_map (f := @List.length D) (as := B), List.take_left]

private theorem diskLargest_update_some {ex : Bool} {m : BMap}
    {e : WithHoles m.toRootedMap} (hF : Frontier e)
    {i : ℕ} {c : List m.Dart} {d : m.Dart}
    (hi : i < e.holes.length) (hc : getElem e.holes i hi = c) (hd : d ∈ c) :
    let B := peelHole e.faces d (after d c)
    (diskLargestPolicy ex).update (some i) (e.holes.map List.length)
      ((edgePeel e d).holes.map List.length) =
      (largestPosition (B.map List.length)).map (i + ·) := by
  intro B
  let p := e.holes.take i
  let q := e.holes.drop (i + 1)
  have hp : p.length = i := by simp [p, Nat.min_eq_left hi.le]
  have hE : e.holes = p ++ c :: q := by
    simpa only [List.drop_eq_getElem_cons hi, hc, p, q] using (List.take_append_drop i e.holes).symm
  have hE' := disk_peel_holes_append hF hE hd
  unfold diskLargestPolicy
  simp only [Option.bind_some]
  congr 2
  rw [← hp, hE, hE']
  exact afterLocalReplacement p B q c

private theorem getElem?_replacements {D : Type} (p B q : List (List D))
    {j : ℕ} (hj : j < B.length) :
    (p ++ B ++ q)[p.length + j]? = B[j]? := by
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]

private theorem find_largest_replacement {D : Type} (p B q : List (List D)) :
    ((largestPosition (B.map List.length)).map (p.length + ·)).bind
      (getElem? (p ++ B ++ q)) = EdgePeelingAlgorithm.pickLargest B := by
  rw [← largestPosition_get B]
  cases h : largestPosition (B.map List.length) with
  | none => rfl
  | some j =>
    have hj : j < B.length := by
      have hh := (List.findIdx?_eq_some_iff_getElem.mp h).1
      simpa only [List.length_map] using hh
    simp only [Option.map_some, Option.bind_some, getElem?_replacements p B q hj]

/-- At each live step, the new index picks exactly the locally largest
replacement contour in the ordered state. -/
theorem diskLargest_update_picks_largest {ex : Bool} {m : BMap}
    {e : WithHoles m.toRootedMap} (hF : Frontier e)
    {i : ℕ} {c : List m.Dart} {d : m.Dart}
    (hi : i < e.holes.length) (hc : getElem e.holes i hi = c) (hd : d ∈ c) :
    ((diskLargestPolicy ex).update (some i) (e.holes.map List.length)
      ((edgePeel e d).holes.map List.length)).bind (getElem? (edgePeel e d).holes) =
      EdgePeelingAlgorithm.pickLargest (peelHole e.faces d (after d c)) := by
  let p := e.holes.take i
  let q := e.holes.drop (i + 1)
  have hp : p.length = i := by simp [p, Nat.min_eq_left hi.le]
  have hE : e.holes = p ++ c :: q := by
    simpa only [List.drop_eq_getElem_cons hi, hc, p, q] using (List.take_append_drop i e.holes).symm
  rw [diskLargest_update_some hF hi hc hd, disk_peel_holes_append hF hE hd, ← hp]
  exact find_largest_replacement p _ q

private theorem diskLargest_update_lt {ex : Bool} (state : Option ℕ)
    (old new : List ℕ) {j : ℕ} (hj : (diskLargestPolicy ex).update state old new = some j) :
    j < new.length := by
  cases state with
  | none => change none = some j at hj; contradiction
  | some i =>
    obtain ⟨k, hk, hkj⟩ := Option.map_eq_some_iff.mp hj
    have hl := (List.findIdx?_eq_some_iff_getElem.mp hk).1
    simp only [List.length_take, List.length_drop] at hl
    have hlt : k < new.length - i := hl.trans_le (min_le_right _ _)
    omega

private theorem diskLargest_run_valid {ex : Bool} (m : BMap) (n i : ℕ)
    (hi : ((diskLargestPolicy ex).run m n).2 = some i) :
    i < ((diskLargestPolicy ex).run m n).1.holes.length := by
  let P := diskLargestPolicy ex
  induction n with
  | zero =>
    have he : i = 0 := Option.some.inj hi.symm
    subst i
    simp [DiskPeelingPolicy.run, WithHoles.start]
  | succ n ih =>
    cases h : P.selected (P.run m n).1 (P.run m n).2 with
    | none =>
      rw [P.run_succ_none h] at hi ⊢
      exact ih hi
    | some d =>
      rw [P.run_succ_some h] at hi ⊢
      simpa only [List.length_map] using
        diskLargest_update_lt (ex := ex) _ _ _ hi

/-- The locally largest active contour of the policy, with the cemetery
represented by an absent index. -/
noncomputable def diskLargestActive (ex : Bool) (m : BMap) (n : ℕ) : Option (List m.Dart) :=
  let r := (diskLargestPolicy ex).run m n
  r.2.bind (getElem? r.1.holes)

/-- All holes other than the continuing one in the stopped disk run. -/
noncomputable def diskFrozen (m : BMap) (n : ℕ) : List (List m.Dart) :=
  let r := (diskLargestPolicy false).run m n
  match r.2 with
  | none => r.1.holes
  | some i => r.1.holes.eraseIdx i

/-- At each live step the actual policy peels a dart of the watched contour
and the next active contour is the largest of the replacements. -/
theorem diskLargest_active_step {ex : Bool} {m : BMap} [Finite m.Dart] {n : ℕ}
    {c : List m.Dart} (hc : diskLargestActive ex m n = some c) :
    let P := diskLargestPolicy ex
    let r := P.run m n
    ∃ d ∈ c, P.selected r.1 r.2 = some d ∧
      diskLargestActive ex m (n + 1) = EdgePeelingAlgorithm.pickLargest
        (peelHole r.1.faces d (after d c)) := by
  intro P r
  obtain ⟨i, hi, hci⟩ := Option.bind_eq_some_iff.mp hc
  change r.2 = some i at hi
  change r.1.holes[i]? = some c at hci
  obtain ⟨hil, hc'⟩ := List.getElem?_eq_some_iff.mp hci
  have hcM : c ∈ r.1.holes := hc' ▸ List.getElem_mem hil
  have hnon := (valid_of_edgeReachable (perimeter_pos m) (P.run_reachable m n)).nonempty c hcM
  have hpos := List.length_pos_iff.mpr hnon
  let d : m.Dart := getElem c (0 : ℕ) hpos
  have hd : d ∈ c := List.getElem_mem hpos
  have hds : P.selected r.1 r.2 = some d := by
    rw [hi]
    exact diskLargest_selected_some hci (List.getElem?_eq_getElem hpos)
  refine ⟨d, hd, hds, ?_⟩
  unfold diskLargestActive
  rw [P.run_succ_some hds]
  change ((diskLargestPolicy ex).update r.2 _ _).bind _ = _
  rw [hi]
  exact diskLargest_update_picks_largest
    (frontier_of_reachable (perimeter_pos m) (P.run_reachable m n)) hil hc' hd

private theorem diskLargest_mem_none_succ (ex : Bool) (m : BMap) (n : ℕ)
    (h : ((diskLargestPolicy ex).run m n).2 = none) :
    ((diskLargestPolicy ex).run m (n + 1)).2 = none := by
  let P := diskLargestPolicy ex
  cases hs : P.selected (P.run m n).1 (P.run m n).2 with
  | none => rw [P.run_succ_none hs]; exact h
  | some d =>
    rw [P.run_succ_some hs]
    change (diskLargestPolicy ex).update (P.run m n).2 _ _ = _
    rw [h]
    rfl

/-- The stopped and exhaustive policies have the same locally largest
contours. They can diverge only after both continuing contours die. -/
theorem diskLargestActive_eq_exhaustive (m : BMap) (n : ℕ) :
    diskLargestActive false m n = diskLargestActive true m n := by
  let P := diskLargestPolicy false
  let Q := diskLargestPolicy true
  have h (n : ℕ) : P.run m n = Q.run m n ∨
      (P.run m n).2 = none ∧ (Q.run m n).2 = none := by
    induction n with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rcases ih with he | ⟨hP, hQ⟩
      · rcases hi : (P.run m k).2 with _ | i
        · exact Or.inr ⟨diskLargest_mem_none_succ false m k hi,
            diskLargest_mem_none_succ true m k (he ▸ hi)⟩
        · left
          unfold DiskPeelingPolicy.run
          rw [he]
          dsimp only
          have hi' : (Q.run m k).2 = some i := he ▸ hi
          conv =>
            lhs
            rw [show P.selected (Q.run m k).1 (Q.run m k).2 =
                Q.selected (Q.run m k).1 (Q.run m k).2 by
              rw [hi']
              rfl]
          cases Q.selected (Q.run m k).1 (Q.run m k).2 <;> rfl
      · exact Or.inr ⟨diskLargest_mem_none_succ false m k hP, diskLargest_mem_none_succ true m k hQ⟩
  change (P.run m n).2.bind (getElem? (P.run m n).1.holes) =
    (Q.run m n).2.bind (getElem? (Q.run m n).1.holes)
  rcases h n with he | ⟨hp, hq⟩
  · rw [he]
  · rw [hp, hq]; rfl

private theorem diskLargest_no_stop (m : DiskPeelingPolicy.FiniteDisk) (n : ℕ)
    (h : ((diskLargestPolicy true).run m.val n).1.holes ≠ []) :
    (diskLargestPolicy true).selected ((diskLargestPolicy true).run m.val n).1
      ((diskLargestPolicy true).run m.val n).2 ≠ none := by
  let r := (diskLargestPolicy true).run m.val n
  have hi : r.2.getD 0 < r.1.holes.length := by
    cases hs : r.2 with
    | none => exact List.length_pos_iff.mpr h
    | some i => exact diskLargest_run_valid m.val n i hs
  let c : List m.val.Dart := getElem r.1.holes (r.2.getD 0) hi
  have hn := (valid_of_edgeReachable (perimeter_pos m.val)
    ((diskLargestPolicy true).run_reachable m.val n)).nonempty c (List.getElem_mem hi)
  have hc : r.1.holes[r.2.getD 0]? = some c := List.getElem?_eq_getElem hi
  have hpos := List.length_pos_iff.mpr hn
  change (diskLargestPolicy true).selected r.1 r.2 ≠ none
  simp [DiskPeelingPolicy.selected, diskLargestPolicy, StatefulPeeling.atPosition, hc,
    List.getElem?_eq_getElem hpos]

/-- The actual largest-only path is the distinguished-cycle path of a single
exhaustive algorithm, usable for every perimeter in Proposition 6.6. -/
theorem exists_exhaustive_diskLargest :
    ∃ A : EdgePeelingAlgorithm, A.IsExhaustive ∧
      ∀ m : DiskPeelingPolicy.FiniteDisk, ∀ n : ℕ,
        (A.distSeq m.val EdgePeelingAlgorithm.pickLargest n).2 = diskLargestActive false m.val n := by
  let P := diskLargestPolicy true
  obtain ⟨A, hRun, hNext, hex⟩ := P.exists_algorithm_replay_all
  refine ⟨A, hex diskLargest_no_stop, fun m n => ?_⟩
  let := m.property
  have hi (n : ℕ) :
      ∀ c, diskLargestActive true m.val n = some c →
        A.distSeq m.val EdgePeelingAlgorithm.pickLargest n = (n, some c) := by
    induction n with
    | zero =>
      intro c hc
      have hh : c = m.val.boundary := Option.some.inj hc.symm
      rw [hh]
      rfl
    | succ n ih =>
      intro c hc
      cases ha : diskLargestActive true m.val n with
      | none =>
        have hn : (P.run m.val n).2 = none := by
          cases hh : (P.run m.val n).2 with
          | none => rfl
          | some i =>
            have hh' := diskLargest_run_valid m.val n i hh
            unfold diskLargestActive at ha
            change (P.run m.val n).2.bind _ = none at ha
            rw [hh, Option.bind_some, List.getElem?_eq_getElem hh'] at ha
            contradiction
        have hnone := diskLargest_mem_none_succ true m.val n hn
        unfold diskLargestActive at hc
        change (P.run m.val (n + 1)).2.bind _ = some c at hc
        rw [hnone] at hc
        contradiction
      | some b =>
        obtain ⟨d, hd, hsel, hnew⟩ := diskLargest_active_step ha
        rw [hc, ← hRun m n] at hnew
        have hstep := T68.distSeq_succ_of_first A m.val _ (ih b ha) le_rfl
          ((hNext m n).trans hsel) hd (fun t hle hlt => (hlt.not_ge hle).elim)
        simpa only [← hnew] using hstep
  have hn (n : ℕ) :
      (A.distSeq m.val EdgePeelingAlgorithm.pickLargest n).2 = diskLargestActive true m.val n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      cases hc : diskLargestActive true m.val n with
      | none =>
        have hA : (A.distSeq m.val EdgePeelingAlgorithm.pickLargest n).2 = none := ih.trans hc
        have hn : (P.run m.val n).2 = none := by
          cases hh : (P.run m.val n).2 with
          | none => rfl
          | some i =>
            have hh' := diskLargest_run_valid m.val n i hh
            unfold diskLargestActive at hc
            change (P.run m.val n).2.bind _ = none at hc
            rw [hh, Option.bind_some, List.getElem?_eq_getElem hh'] at hc
            contradiction
        have hnone := diskLargest_mem_none_succ true m.val n hn
        rw [EdgePeelingAlgorithm.distSeq]
        cases hs : A.distSeq m.val EdgePeelingAlgorithm.pickLargest n with
        | mk k o =>
          have : o = none := by simpa only [hs] using hA
          subst o
          change none = (P.run m.val (n + 1)).2.bind _
          rw [hnone]
          rfl
      | some b =>
        obtain ⟨d, hd, hsel, hnew⟩ := diskLargest_active_step hc
        rw [← hRun m n] at hnew
        have hstep := T68.distSeq_succ_of_first A m.val _ (hi n b hc) le_rfl
          ((hNext m n).trans hsel) hd (fun t hle hlt => (hlt.not_ge hle).elim)
        rw [hstep, hnew]
  exact (hn n).trans (diskLargestActive_eq_exhaustive m.val n).symm

/-- The frozen part of a bipartite disk frontier grows by inserting new
discarded contours without peeling any of the earlier ones. -/
theorem diskFrozen_succ_sublist (m : BMap) [Finite m.Dart] (n : ℕ) :
    (diskFrozen m n).Sublist (diskFrozen m (n + 1)) := by
  let P := diskLargestPolicy false
  let r := P.run m n
  rcases hi : r.2 with _ | i
  · have hs : P.selected r.1 r.2 = none := hi ▸ rfl
    unfold diskFrozen
    rw [P.run_succ_none hs]
  · have hil : i < r.1.holes.length := diskLargest_run_valid m n i hi
    let c : List m.Dart := getElem r.1.holes i hil
    let p := r.1.holes.take i
    let q := r.1.holes.drop (i + 1)
    have hlen : p.length = i := by simp [p, Nat.min_eq_left hil.le]
    have hc : r.1.holes[i]? = some c := List.getElem?_eq_getElem hil
    have hA : diskLargestActive false m n = some c := by
      change r.2.bind _ = some c
      rw [hi, Option.bind_some, hc]
    obtain ⟨d, hd, hsel, _⟩ := diskLargest_active_step hA
    have hE : r.1.holes = p ++ c :: q := by
      simpa only [List.drop_eq_getElem_cons hil, c, p, q] using
        (List.take_append_drop i r.1.holes).symm
    have hF := frontier_of_reachable (perimeter_pos m) (P.run_reachable m n)
    have hstep := disk_peel_holes_append hF hE hd
    let B := peelHole r.1.faces d (after d c)
    have hupdate := diskLargest_update_some (ex := false) hF hil rfl hd
    change (match r.2 with
      | none => r.1.holes
      | some j => r.1.holes.eraseIdx j).Sublist (diskFrozen m (n + 1))
    rw [hi, hE, ← hlen]
    change ((p ++ c :: q).eraseIdx p.length).Sublist (diskFrozen m (n + 1))
    rw [List.eraseIdx_append_of_length_le le_rfl, Nat.sub_self, List.eraseIdx_cons_zero]
    rw [diskFrozen]
    rw [P.run_succ_some hsel]
    change (p ++ q).Sublist (match P.update r.2 (r.1.holes.map List.length)
        ((edgePeel r.1 d).holes.map List.length) with
      | none => (edgePeel r.1 d).holes
      | some j => (edgePeel r.1 d).holes.eraseIdx j)
    rw [hi, hupdate, hstep]
    change (p ++ q).Sublist (match (largestPosition (B.map List.length)).map (i + ·) with
      | none => p ++ B ++ q
      | some j => (p ++ B ++ q).eraseIdx j)
    rw [← hlen]
    change (p ++ q).Sublist (match (largestPosition (B.map List.length)).map (p.length + ·) with
      | none => p ++ B ++ q
      | some j => (p ++ B ++ q).eraseIdx j)
    cases hidx : largestPosition (B.map List.length) with
    | none => simpa only [Option.map_none, List.append_assoc] using (List.sublist_append_right B q).append_left p
    | some j =>
      have hj : j < B.length := by
        simpa only [List.length_map] using (List.findIdx?_eq_some_iff_getElem.mp hidx).1
      simp only [Option.map_some]
      rw [List.append_assoc, List.eraseIdx_append_of_length_le (by omega), Nat.add_sub_cancel_left,
        List.eraseIdx_append_of_lt_length hj]
      exact (List.sublist_append_right _ _).append_left p

theorem diskFrozen_sublist (m : BMap) [Finite m.Dart] {n N : ℕ} (h : n ≤ N) :
    (diskFrozen m n).Sublist (diskFrozen m N) := by
  induction N, h using Nat.le_induction with
  | base => exact List.Sublist.refl _
  | succ k _ ih => exact ih.trans (diskFrozen_succ_sublist m k)

/-- A live drop of more than one edge produces a discarded hole in the
actual closed exploration, still present at every later horizon. -/
theorem diskFrozen_has_new_live_drop {m : BMap} [Finite m.Dart] {n : ℕ}
    {c b : List m.Dart} (hc : diskLargestActive false m n = some c)
    (hb : diskLargestActive false m (n + 1) = some b)
    (hdrop : b.length / 2 + 1 < c.length / 2) :
    ∃ a ∈ diskFrozen m (n + 1), a ∉ diskFrozen m n ∧
      c.length / 2 = b.length / 2 + a.length / 2 + 1 := by
  let P := diskLargestPolicy false
  let r := P.run m n
  obtain ⟨d, hd, hsel, hnew⟩ := diskLargest_active_step hc
  obtain ⟨i, hi, hci⟩ := Option.bind_eq_some_iff.mp hc
  have hcM : c ∈ r.1.holes := List.mem_iff_getElem?.mpr ⟨i, hci⟩
  have hbM : b ∈ peelHole r.1.faces d (after d c) := by
    have hh := hnew.symm.trans hb
    exact List.mem_of_find?_eq_some hh
  have hF := frontier_of_reachable (perimeter_pos m) (P.run_reachable m n)
  obtain ⟨a, haB, ha, hab, hs⟩ := bipartite_drop_has_discarded_hole hF hcM hd hbM hdrop
  obtain ⟨j, hj, hj'⟩ := Option.bind_eq_some_iff.mp hb
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp ha
  have hk' : (P.run m (n + 1)).1.holes[k]? = some a := by
    rw [P.run_succ_some hsel]
    exact hk
  have hne : k ≠ j := by
    rintro rfl
    exact hab (Option.some.inj (hk'.symm.trans hj'))
  have hmem : a ∈ diskFrozen m (n + 1) := by
    unfold diskFrozen
    change a ∈ (match (P.run m (n + 1)).2 with
      | none => (P.run m (n + 1)).1.holes
      | some i => (P.run m (n + 1)).1.holes.eraseIdx i)
    change (P.run m (n + 1)).2 = some j at hj
    rw [hj]
    exact List.mem_eraseIdx_iff_getElem?.mpr ⟨k, hne, hk'⟩
  refine ⟨a, hmem, ?_, hs⟩
  let p := r.1.holes.take i
  let q := r.1.holes.drop (i + 1)
  have hil : i < r.1.holes.length := (List.getElem?_eq_some_iff.mp hci).1
  have hc' : getElem r.1.holes i hil = c := (List.getElem?_eq_some_iff.mp hci).2
  have hlen : p.length = i := by simp [p, Nat.min_eq_left hil.le]
  have hE : r.1.holes = p ++ c :: q := by
    simpa only [List.drop_eq_getElem_cons hil, hc', p, q] using
      (List.take_append_drop i r.1.holes).symm
  have hfr := (hF.peel ⟨c, hcM, hd⟩)
  have hnd : (p ++ peelHole r.1.faces d (after d c) ++ q).Pairwise List.Disjoint := by
    rw [← disk_peel_holes_append hF hE hd]
    exact hfr.holes_disjoint
  have hap : a ∉ p := fun hp => by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _
      (hfr.valid.nonempty a ha)
    have h₁ := (List.pairwise_append.mp (List.pairwise_append.mp hnd).1).2.2 _ hp _ haB
    exact List.disjoint_left.mp h₁ hx hx
  have haq : a ∉ q := fun hq => by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _
      (hfr.valid.nonempty a ha)
    have h₁ := (List.pairwise_append.mp hnd).2.2 _
      (List.mem_append_right _ haB) _ hq
    exact List.disjoint_left.mp h₁ hx hx
  change r.2 = some i at hi
  change a ∉ (match r.2 with | none => r.1.holes | some j => r.1.holes.eraseIdx j)
  rw [hi, hE, ← hlen]
  change a ∉ (p ++ c :: q).eraseIdx p.length
  rw [List.eraseIdx_append_of_length_le le_rfl, Nat.sub_self, List.eraseIdx_cons_zero,
    List.mem_append]
  exact not_or.mpr ⟨hap, haq⟩

theorem diskFrozen_has_live_drop {m : BMap} [Finite m.Dart] {n N : ℕ} (hN : n + 1 ≤ N)
    {c b : List m.Dart} (hc : diskLargestActive false m n = some c)
    (hb : diskLargestActive false m (n + 1) = some b)
    (hdrop : b.length / 2 + 1 < c.length / 2) :
    ∃ a ∈ diskFrozen m N, c.length / 2 = b.length / 2 + a.length / 2 + 1 := by
  obtain ⟨a, ha, _, hs⟩ := diskFrozen_has_new_live_drop hc hb hdrop
  exact ⟨a, (diskFrozen_sublist m hN).subset ha, hs⟩

end GrowthFragmentationMartingales.C67
