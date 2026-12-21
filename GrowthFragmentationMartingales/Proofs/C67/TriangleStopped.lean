/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaH2History
public import PlanarMapsGrowthFragmentations.Twigs.Basic
public import PlanarMapsGrowthFragmentations.StageB.StatefulPeelingPlan
public import GrowthFragmentationMartingales.Proofs.C67.DropGeometry

@[expose] public section

open PlanarMapsGrowthFragmentations MeasureTheory
open PeelingD2 StatefulPeeling WithHoles
open scoped ENNReal

namespace GrowthFragmentationMartingales.C67

/-- Follow the locally largest child at every triangulation peel. The memory
stores its position in the full ordered frontier, including all frozen holes. -/
def triangleLargestPolicy : Policy (Option ℕ) where
  initial _ := some 0
  choose i _ := i.map fun j => (j, 0)
  update _ q pos e :=
    match e with
    | .close => none
    | .grow => some pos.1
    | .split k => some (if k + 1 < q[pos.1]?.getD 0 - k then pos.1 + 1 else pos.1)

/-- The frozen contours of the largest-only triangulation exploration. -/
noncomputable def triangleFrozen (T : Triangulation) (n : ℕ) : List (List T.Dart) :=
  let r := triangleLargestPolicy.run T n
  match r.2 with
  | none => r.1.holes
  | some i => r.1.holes.eraseIdx i

private theorem triangle_run_succ {T : Triangulation} {n i : ℕ}
    (hi : (triangleLargestPolicy.run T n).2 = some i) {c : List T.Dart}
    (hc : (triangleLargestPolicy.run T n).1.holes[i]? = some c) {d : T.Dart}
    (hd : getElem? c 0 = some d) :
    let r := triangleLargestPolicy.run T n
    triangleLargestPolicy.run T (n + 1) =
      (r.1.peel d, triangleLargestPolicy.update r.2 (r.1.holes.map List.length)
        (i, 0) (event d (after d c))) := by
  rw [Policy.run]
  rcases hr : triangleLargestPolicy.run T n with ⟨H, o⟩
  simp only [hr] at hi hc
  change o = some i at hi
  subst o
  simp only [triangleLargestPolicy, Option.map_some, atPosition, hc, Option.bind_some, hd]

private theorem triangle_run_none {T : Triangulation} {n : ℕ}
    (h : (triangleLargestPolicy.run T n).2 = none) :
    triangleLargestPolicy.run T (n + 1) = triangleLargestPolicy.run T n := by
  rw [Policy.run]
  rcases hr : triangleLargestPolicy.run T n with ⟨H, o⟩
  rw [hr] at h
  change o = none at h
  subst o
  rfl

private theorem triangle_run_valid_index (T : Triangulation) (n : ℕ) :
    ∀ i, (triangleLargestPolicy.run T n).2 = some i →
      i < (triangleLargestPolicy.run T n).1.holes.length := by
  induction n with
  | zero =>
    intro i hi
    have he : i = 0 := Option.some.inj hi.symm
    subst i
    simp [Policy.run, WithHoles.start]
  | succ n ih =>
    intro j hj
    rcases hi : (triangleLargestPolicy.run T n).2 with _ | i
    · rw [triangle_run_none hi, hi] at hj
      contradiction
    · let H := (triangleLargestPolicy.run T n).1
      have hi' : i < H.holes.length := ih i hi
      let c := H.holes[i]
      have hcm : c ∈ H.holes := List.getElem_mem hi'
      have hnon := (valid_of_reachable (triangleLargestPolicy.run_reachable T n)).nonempty c hcm
      have hd' := List.length_pos_iff.mpr hnon
      let d : T.Dart := getElem c (0 : ℕ) hd'
      have hc : H.holes[i]? = some c := List.getElem?_eq_getElem hi'
      have hd : getElem? c 0 = some d := List.getElem?_eq_getElem hd'
      have hdc : d ∈ c := List.getElem_mem hd'
      have hr := triangle_run_succ hi hc hd
      have hH : H.holes = H.holes.take i ++ c :: H.holes.drop (i + 1) := by
        simpa only [List.drop_eq_getElem_cons hi', c] using (List.take_append_drop i H.holes).symm
      obtain ⟨R, hR⟩ := reachableRegions T H (triangleLargestPolicy.run_reachable T n)
      have hp := peel_holes_append hR hH hdc
      have hplen := congrArg List.length hp
      have hrep := peelHole_lengths hdc
      have hrepLen := congrArg List.length hrep
      have hn : (H.holes.take i).length = i := by simp [Nat.min_eq_left hi'.le]
      simp only [List.length_map] at hrepLen
      change triangleLargestPolicy.run T (n + 1) = (H.peel d, _) at hr
      rw [hr] at hj ⊢
      rw [hplen, List.length_append, List.length_append, hn, hrepLen]
      change (match event d (after d c) with
        | .close => none
        | .grow => some i
        | .split k => some (if k + 1 < (H.holes.map List.length)[i]?.getD 0 - k
          then i + 1 else i)) = some j at hj
      cases he : event d (after d c) with
      | close => rw [he] at hj; contradiction
      | grow =>
        simp only [he, Option.some.injEq] at hj
        simp only [childLengths, List.length_cons, List.length_nil]
        omega
      | split k =>
        simp only [he, Option.some.injEq] at hj
        simp only [childLengths, List.length_cons, List.length_nil]
        split at hj <;> omega

/-- At each step of the actual largest-only run, the frozen frontier can
only gain contours. The order and identity of all earlier contours persist. -/
theorem triangleFrozen_succ_sublist (T : Triangulation) (n : ℕ) :
    (triangleFrozen T n).Sublist (triangleFrozen T (n + 1)) := by
  rcases hi : (triangleLargestPolicy.run T n).2 with _ | i
  · rw [triangleFrozen, triangleFrozen, triangle_run_none hi]
  · let H := (triangleLargestPolicy.run T n).1
    have hi' : i < H.holes.length := triangle_run_valid_index T n i hi
    let c := H.holes[i]
    have hcm : c ∈ H.holes := List.getElem_mem hi'
    have hnon := (valid_of_reachable (triangleLargestPolicy.run_reachable T n)).nonempty c hcm
    have hd' := List.length_pos_iff.mpr hnon
    let d : T.Dart := getElem c (0 : ℕ) hd'
    have hc : H.holes[i]? = some c := List.getElem?_eq_getElem hi'
    have hd : getElem? c 0 = some d := List.getElem?_eq_getElem hd'
    have hdc : d ∈ c := List.getElem_mem hd'
    have h := triangle_run_succ hi hc hd
    change triangleLargestPolicy.run T (n + 1) = (H.peel d, _) at h
    let p := H.holes.take i
    let q := H.holes.drop (i + 1)
    have hlen : p.length = i := by dsimp [p]; simp [Nat.min_eq_left hi'.le]
    have hH : H.holes = p ++ c :: q := by
      simpa only [List.drop_eq_getElem_cons hi', c, p, q] using (List.take_append_drop i H.holes).symm
    obtain ⟨R, hR⟩ := reachableRegions T H (triangleLargestPolicy.run_reachable T n)
    have hp := peel_holes_append hR hH hdc
    have hrep := peelHole_lengths hdc
    rw [triangleFrozen, triangleFrozen, hi, h]
    change (H.holes.eraseIdx i).Sublist (match
      triangleLargestPolicy.update (triangleLargestPolicy.run T n).2
        (H.holes.map List.length) (i, 0) (event d (after d c)) with
      | none => (H.peel d).holes
      | some j => (H.peel d).holes.eraseIdx j)
    have hFrozen : H.holes.eraseIdx i = p ++ q := by
      rw [hH, ← hlen, List.eraseIdx_append_of_length_le le_rfl, Nat.sub_self, List.eraseIdx_cons_zero]
    rw [hFrozen, hp]
    change (p ++ q).Sublist (match (match event d (after d c) with
      | .close => none
      | .grow => some i
      | .split k => some (if k + 1 < (H.holes.map List.length)[i]?.getD 0 - k
        then i + 1 else i)) with
      | none => p ++ WithHoles.peelHole d (after d c) ++ q
      | some j => (p ++ WithHoles.peelHole d (after d c) ++ q).eraseIdx j)
    let L := WithHoles.peelHole d (after d c)
    have haux (j : ℕ) (hj : j < L.length) :
        (p ++ q).Sublist ((p ++ L ++ q).eraseIdx (i + j)) := by
      rw [← hlen, List.append_assoc, List.eraseIdx_append_of_length_le (by omega),
        Nat.add_sub_cancel_left, List.eraseIdx_append_of_lt_length hj]
      exact (List.sublist_append_right _ _).append_left p
    have hrepLen := congrArg List.length hrep
    simp only [List.length_map] at hrepLen
    cases he : event d (after d c) with
    | close =>
      rw [List.append_assoc]
      exact (List.sublist_append_right _ _).append_left p
    | grow =>
      have hlen' : L.length = 1 := by simpa [L, he, childLengths] using hrepLen
      exact haux 0 (hlen'.symm ▸ Nat.zero_lt_succ 0)
    | split k =>
      have hlen' : L.length = 2 := by simpa [L, he, childLengths] using hrepLen
      by_cases hh : k + 1 < (H.holes.map List.length)[i]?.getD 0 - k
      · simp only [ite_eq_left hh]
        exact haux 1 (hlen'.symm ▸ (by decide : 1 < 2))
      · simp only [ite_eq_right hh]
        exact haux 0 (hlen'.symm ▸ (by decide : 0 < 2))

theorem triangleFrozen_sublist (T : Triangulation) {n N : ℕ} (h : n ≤ N) :
    (triangleFrozen T n).Sublist (triangleFrozen T N) := by
  induction N, h using Nat.le_induction with
  | base => exact List.Sublist.refl _
  | succ k _ ih => exact ih.trans (triangleFrozen_succ_sublist T k)

/-- The stateful closed histories are measurable and carry independent
Boltzmann fillings at all frontier positions, including the frozen ones. -/
theorem triangle_fillings_on_stopped_history (T : Triangulation) [Finite T.Dart] (n : ℕ)
    (hsteps : ∀ k < n,
      (triangleLargestPolicy.selected (triangleLargestPolicy.run T k).1
        (triangleLargestPolicy.run T k).2).isSome)
    (B : ℕ → Set Triangulation) (hB : ∀ i, MeasurableSet (B i)) :
    let S := {U : Triangulation | triangleLargestPolicy.SameHistory T U n}
    let H := (triangleLargestPolicy.run T n).1
    MeasurableSet S ∧
      boltzmann T.perimeter {U ∈ S | ∀ i c,
        (triangleLargestPolicy.run U n).1.holes[i]? = some c → ∃ t ∈ B i, U.IsFilling c t} =
      boltzmann T.perimeter S * ∏ i : Fin H.holes.length, boltzmann H.holes[i].length (B i) :=
  ⟨LemmaH2.measurableSet_policyHistory triangleLargestPolicy T n,
    triangleLargestPolicy.boltzmann_fillings_on_history T n hsteps B hB⟩

/-- The locally largest active triangulation contour of the stopped run. -/
noncomputable def triangleActive (T : Triangulation) (n : ℕ) : Option (List T.Dart) :=
  let r := triangleLargestPolicy.run T n
  r.2.bind (getElem? r.1.holes)

private theorem list_eq_pair_of_map_eq_pair {D E : Type*} {f : D → E}
    {L : List D} {a b : E} (h : L.map f = [a, b]) :
    ∃ x y, L = [x, y] ∧ f x = a ∧ f y = b := by
  cases L with
  | nil => simp at h
  | cons x L =>
    cases L with
    | nil => simp at h
    | cons y L =>
      simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at h
      exact ⟨x, y, by rw [h.2.2], h.1, h.2.1⟩

/-- At every actual split of the largest-only triangulation run, the
discarded child remains in the closed frontier through any later horizon. -/
theorem triangleFrozen_has_split_daughter {T : Triangulation} {n N i k : ℕ} (hN : n + 1 ≤ N)
    (hi : (triangleLargestPolicy.run T n).2 = some i) {c : List T.Dart}
    (hc : (triangleLargestPolicy.run T n).1.holes[i]? = some c) {d : T.Dart}
    (hd : getElem? c 0 = some d) (he : event d (after d c) = .split k) :
    ∃ a ∈ triangleFrozen T N, a ∉ triangleFrozen T n ∧
      ∃ b : List T.Dart, triangleActive T (n + 1) = some b ∧
      a.length = min (k + 1) (c.length - k) ∧
      b.length = max (k + 1) (c.length - k) ∧ a.length + b.length = c.length + 1 := by
  let H := (triangleLargestPolicy.run T n).1
  obtain ⟨hil, hc'⟩ := List.getElem?_eq_some_iff.mp hc
  have hdc : d ∈ c := List.mem_iff_getElem?.mpr ⟨0, hd⟩
  change i < H.holes.length at hil
  change getElem H.holes i hil = c at hc'
  let p := H.holes.take i
  let q := H.holes.drop (i + 1)
  have hlen : p.length = i := by simp [p, Nat.min_eq_left hil.le]
  have hH : H.holes = p ++ c :: q := by
    simpa only [List.drop_eq_getElem_cons hil, hc', p, q] using (List.take_append_drop i H.holes).symm
  obtain ⟨R, hR⟩ := reachableRegions T H (triangleLargestPolicy.run_reachable T n)
  have hp := peel_holes_append hR hH hdc
  have hrep := peelHole_lengths hdc
  rw [he] at hrep
  obtain ⟨x, y, hxy, hx, hy⟩ := list_eq_pair_of_map_eq_pair hrep
  rw [hxy] at hp
  have hstate := triangle_run_succ hi hc hd
  change triangleLargestPolicy.run T (n + 1) = (H.peel d, _) at hstate
  have hmem : (H.holes.map List.length)[i]? = some c.length := by
    rw [List.getElem?_map, hc, Option.map_some]
  have hf : (triangleLargestPolicy.run T (n + 1)).1.holes = p ++ x :: y :: q := by
    exact (congrArg (fun z : WithHoles T.toRootedMap × Option ℕ => z.1.holes) hstate).trans
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hp)
  have hix : (triangleLargestPolicy.run T (n + 1)).2 =
      some (if k + 1 < c.length - k then i + 1 else i) := by
    rw [hstate]
    change (match event d (after d c) with
      | .close => none
      | .grow => some i
      | .split j => some (if j + 1 < (H.holes.map List.length)[i]?.getD 0 - j
        then i + 1 else i)) = _
    rw [he, hmem]
    rfl
  change x.length = k + 1 at hx
  change y.length = c.length - k at hy
  have hk : k < c.length := by
    simpa only [length_cons_after hdc] using event_split_lt he
  have hsub := (triangleFrozen_sublist T hN).subset
  have getY : (p ++ x :: y :: q)[i + 1]? = some y := by
    rw [← hlen, List.getElem?_append_right (by omega)]
    simp
  have getX : (p ++ x :: y :: q)[i]? = some x := by
    rw [← hlen, List.getElem?_append_right le_rfl]
    simp
  have hfrozen : triangleFrozen T n = p ++ q := by
    dsimp only [triangleFrozen]
    rw [hi]
    change H.holes.eraseIdx i = _
    rw [hH, ← hlen, List.eraseIdx_append_of_length_le le_rfl, Nat.sub_self,
      List.eraseIdx_cons_zero]
  have hexplore := triangleLargestPolicy.run_reachable T (n + 1)
  obtain ⟨S, hS⟩ := reachableRegions T _ hexplore
  have hn : ((triangleLargestPolicy.run T (n + 1)).1.holes).Nodup :=
    hS.darts_disjoint.imp_of_mem fun {a b} ha _ hab heq => by
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil a
      ((valid_of_reachable hexplore).nonempty a ha)
    exact List.disjoint_left.mp hab he (heq ▸ he)
  change ((triangleLargestPolicy.run T (n + 1)).1.holes).Nodup at hn
  rw [hf] at hn
  have hnew {a : List T.Dart} (ha : a ∈ [x, y]) : a ∉ triangleFrozen T n := by
    rw [hfrozen, List.mem_append]
    rcases (show a = x ∨ a = y by simpa using ha) with rfl | rfl
    · exact fun h => h.elim
        (fun hp => List.disjoint_left.mp hn.disjoint hp (by simp))
        (fun hq => (List.nodup_append'.mp hn).2.1.notMem (by simp [hq]))
    · exact fun h => h.elim
        (fun hp => List.disjoint_left.mp hn.disjoint hp (by simp))
        (fun hq => ((List.nodup_append'.mp hn).2.1.sublist
          (List.sublist_cons_self _ _)).notMem hq)
  by_cases hh : k + 1 < c.length - k
  · have hb : triangleActive T (n + 1) = some y := by
      dsimp only [triangleActive]
      rw [hix, hf, ite_eq_left hh]
      exact getY
    have ha : x ∈ triangleFrozen T (n + 1) := by
      dsimp only [triangleFrozen]
      rw [hix, hf, ite_eq_left hh]
      exact List.mem_eraseIdx_iff_getElem?.mpr ⟨i, by omega, getX⟩
    exact ⟨x, hsub ha, hnew (by simp), y, hb, by simpa [min_eq_left hh.le] using hx,
      by simpa [max_eq_right hh.le] using hy, by omega⟩
  · have hb : triangleActive T (n + 1) = some x := by
      dsimp only [triangleActive]
      rw [hix, hf, ite_eq_right hh]
      exact getX
    have ha : y ∈ triangleFrozen T (n + 1) := by
      dsimp only [triangleFrozen]
      rw [hix, hf, ite_eq_right hh]
      exact List.mem_eraseIdx_iff_getElem?.mpr ⟨i + 1, by omega, getY⟩
    exact ⟨y, hsub ha, hnew (by simp), x, hb, by simpa [min_eq_right (not_lt.mp hh)] using hy,
      by simpa [max_eq_left (not_lt.mp hh)] using hx, by omega⟩

/-- A positive live drop in the actual largest-only triangulation run
matches one frozen contour, with the unit correction for triangulations. -/
theorem triangleFrozen_has_live_drop {T : Triangulation} {n N : ℕ} (hN : n + 1 ≤ N)
    {c b : List T.Dart} (hc : triangleActive T n = some c)
    (hb : triangleActive T (n + 1) = some b) (hdrop : b.length < c.length) :
    ∃ a ∈ triangleFrozen T N, a ∉ triangleFrozen T n ∧ a.length + b.length = c.length + 1 := by
  let P := triangleLargestPolicy
  let H := (P.run T n).1
  obtain ⟨i, hi, hci⟩ := Option.bind_eq_some_iff.mp hc
  change (P.run T n).2 = some i at hi
  change H.holes[i]? = some c at hci
  have hcM : c ∈ H.holes := List.mem_iff_getElem?.mpr ⟨i, hci⟩
  have hnon := (valid_of_reachable (P.run_reachable T n)).nonempty c hcM
  have hpos := List.length_pos_iff.mpr hnon
  let d : T.Dart := getElem c (0 : ℕ) hpos
  have hd : getElem? c 0 = some d := List.getElem?_eq_getElem hpos
  have hsel : P.selected H (P.run T n).2 = some (c, d) := by
    rw [hi]
    simp [Policy.selected, P, triangleLargestPolicy, atPosition, hci, hd]
  have hev : P.observedEvent T n = some (event d (after d c)) := by
    change (P.selected H (P.run T n).2).map _ = _
    rw [hsel]
    rfl
  have hmem : (H.holes.map List.length)[i]? = some c.length := by
    rw [List.getElem?_map, hci, Option.map_some]
  have hchoose : P.choose (P.run T n).2 (H.holes.map List.length) = some (i, 0) := by
    rw [hi]
    rfl
  obtain ⟨hnext, hper⟩ := P.run_config_succ hchoose hmem hpos hev
  obtain ⟨j, hj, hj'⟩ := Option.bind_eq_some_iff.mp hb
  change (P.run T (n + 1)).2 = some j at hj
  change (P.run T (n + 1)).1.holes[j]? = some b at hj'
  have hb' : ((P.run T (n + 1)).1.holes.map List.length)[j]? = some b.length := by
    rw [List.getElem?_map, hj', Option.map_some]
  cases he : event d (after d c) with
  | close =>
    rw [hnext] at hj
    change (match event d (after d c) with
      | .close => none | .grow => some i
      | .split k => some (if k + 1 < (H.holes.map List.length)[i]?.getD 0 - k
        then i + 1 else i)) = some j at hj
    rw [he] at hj
    contradiction
  | grow =>
    rw [hnext] at hj
    change (match event d (after d c) with
      | .close => none | .grow => some i
      | .split k => some (if k + 1 < (H.holes.map List.length)[i]?.getD 0 - k
        then i + 1 else i)) = some j at hj
    simp only [he, Option.some.injEq] at hj
    subst j
    rw [hper, he] at hb'
    change ((H.holes.map List.length).take i ++ [c.length + 1] ++
      (H.holes.map List.length).drop (i + 1))[i]? = some b.length at hb'
    have hil := (List.getElem?_eq_some_iff.mp hmem).1
    have hlen : ((H.holes.map List.length).take i).length = i := by
      simp only [List.length_take, Nat.min_eq_left hil.le]
    rw [List.append_assoc, List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self] at hb'
    change some (c.length + 1) = some b.length at hb'
    have := Option.some.inj hb'
    omega
  | split k =>
    obtain ⟨a, ha, hfresh, b', hb₁, _, _, hsum⟩ := triangleFrozen_has_split_daughter hN hi hci hd he
    exact ⟨a, ha, hfresh, Option.some.inj (hb₁.symm.trans hb) ▸ hsum⟩

/-- The non-cemetery policy index stays in range at every step. -/
theorem triangle_active_index_valid (T : Triangulation) (n i : ℕ)
    (hi : (triangleLargestPolicy.run T n).2 = some i) :
    i < (triangleLargestPolicy.run T n).1.holes.length :=
  triangle_run_valid_index T n i hi

/-- An empty continuing contour is exactly the stopped policy state. -/
theorem triangleActive_none_iff (T : Triangulation) (n : ℕ) :
    triangleActive T n = none ↔ (triangleLargestPolicy.run T n).2 = none := by
  unfold triangleActive
  dsimp only
  cases h : (triangleLargestPolicy.run T n).2 with
  | none => simp
  | some i =>
    have hi := triangle_run_valid_index T n i h
    simp only [Option.bind_some, List.getElem?_eq_getElem hi, reduceCtorEq]

/-- At each live step, the policy peels a dart of the current contour and
takes the head of the stable size sort used in the left-twig. -/
theorem triangleActive_step {T : Triangulation} {n : ℕ} {c : List T.Dart}
    (hc : triangleActive T n = some c) :
    ∃ d ∈ c, triangleLargestPolicy.selected (triangleLargestPolicy.run T n).1
      (triangleLargestPolicy.run T n).2 = some (c, d) ∧
      triangleActive T (n + 1) = (Twigs.newCycles d c).head? := by
  let P := triangleLargestPolicy
  let H := (P.run T n).1
  obtain ⟨i, hi, hci⟩ := Option.bind_eq_some_iff.mp hc
  change (P.run T n).2 = some i at hi
  change H.holes[i]? = some c at hci
  obtain ⟨hil, hc'⟩ := List.getElem?_eq_some_iff.mp hci
  have hcM : c ∈ H.holes := List.mem_iff_getElem?.mpr ⟨i, hci⟩
  have hnon := (valid_of_reachable (P.run_reachable T n)).nonempty c hcM
  have hpos := List.length_pos_iff.mpr hnon
  let d : T.Dart := getElem c (0 : ℕ) hpos
  have hd : getElem? c 0 = some d := List.getElem?_eq_getElem hpos
  have hdc : d ∈ c := List.getElem_mem hpos
  have hsel : P.selected H (P.run T n).2 = some (c, d) := by
    rw [hi]
    simp [Policy.selected, P, triangleLargestPolicy, atPosition, hci, hd]
  refine ⟨d, hdc, hsel, ?_⟩
  let p := H.holes.take i
  let q := H.holes.drop (i + 1)
  have hp : p.length = i := by simp [p, Nat.min_eq_left hil.le]
  have hH : H.holes = p ++ c :: q := by
    simpa only [List.drop_eq_getElem_cons hil, hc', p, q] using (List.take_append_drop i H.holes).symm
  obtain ⟨R, hR⟩ := reachableRegions T H (P.run_reachable T n)
  have hholes := peel_holes_append hR hH hdc
  have hstate := triangle_run_succ hi hci hd
  change P.run T (n + 1) = (H.peel d, _) at hstate
  have hmem : (H.holes.map List.length)[i]? = some c.length := by
    rw [List.getElem?_map, hci, Option.map_some]
  dsimp only [triangleActive, Twigs.newCycles]
  rw [hstate]
  change ((match event d (after d c) with
    | .close => none
    | .grow => some i
    | .split k => some (if k + 1 < (H.holes.map List.length)[i]?.getD 0 - k
      then i + 1 else i)).bind (getElem? (H.peel d).holes)) = _
  rw [hmem, hholes]
  have hrep := peelHole_lengths hdc
  cases he : event d (after d c) with
  | close =>
    simp only [he, childLengths] at hrep
    have hz := List.map_eq_nil_iff.mp hrep
    simp [hz]
  | grow =>
    simp only [he, childLengths] at hrep
    obtain ⟨x, hx⟩ : ∃ x, WithHoles.peelHole d (after d c) = [x] := by
      cases hL : WithHoles.peelHole d (after d c) with
      | nil => simp [hL] at hrep
      | cons x L =>
        have hL' := List.map_eq_nil_iff.mp (List.cons.inj (hL ▸ hrep)).2
        exact ⟨x, by simp [hL']⟩
    rw [hx, ← hp]
    simp
  | split k =>
    rw [he] at hrep
    obtain ⟨x, y, hxy, hx, hy⟩ := list_eq_pair_of_map_eq_pair hrep
    change x.length = k + 1 at hx
    change y.length = c.length - k at hy
    rw [hxy, List.mergeSort_pair, List.append_assoc]
    have h₁ : (p ++ x :: y :: q)[i]? = some x := by
      rw [← hp, List.getElem?_append_right le_rfl]
      simp
    have h₂ : (p ++ x :: y :: q)[i + 1]? = some y := by
      rw [← hp, List.getElem?_append_right (by omega)]
      simp
    by_cases hlt : k + 1 < c.length - k
    · simp [hx, hy, hlt, hlt.not_ge, h₂]
    · simp [hx, hy, hlt, le_of_not_gt hlt, h₁]

end GrowthFragmentationMartingales.C67
