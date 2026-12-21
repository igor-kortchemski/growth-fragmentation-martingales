/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.OrderedPeel

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 GrowthFragmentationMartingales.T68 WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.P66

/-- Tracking a largest daughter commutes with any relabelling of its
darts, including at a tie. -/
theorem pickLargest_map {D E : Type} (f : D → E) (l : List (List D)) :
    EdgePeelingAlgorithm.pickLargest (l.map (List.map f)) =
      (EdgePeelingAlgorithm.pickLargest l).map (List.map f) := by
  unfold EdgePeelingAlgorithm.pickLargest
  rw [List.find?_map]
  congr 2
  funext c
  simp only [Function.comp_apply, List.length_map, List.forall_mem_map]

/-- At the same peel, isomorphic old and new states identify the entire
ordered list of daughters. -/
theorem peelHole_map_of_history_iso {m u : BMap} [Finite m.Dart] (A : EdgePeelingAlgorithm)
    {j N : ℕ} (hj : j + 1 ≤ N) {f : m.Dart → u.Dart}
    (hf : IsIso f (A.explore m N) (A.explore u N))
    {c : List m.Dart} {d : m.Dart} (hc : c ∈ (A.explore m j).holes) (hdc : d ∈ c)
    (hd : A.next m (A.explore m j) = some d) :
    peelHole (A.explore u j).faces (across f d) (after (across f d) (c.map (across f))) =
      (peelHole (A.explore m j).faces d (after d c)).map (List.map (across f)) := by
  let e := A.explore m j
  let t := A.explore u j
  let g := across f
  have he := explore_reachable A m j
  have ht := explore_reachable A u j
  have hF := frontier_of_reachable (perimeter_pos m) he
  have hi := finite_history_prefix_iso A ((Nat.le_succ j).trans hj) hf
  have hS := frontier_of_same hi hF (valid_of_edgeReachable (perimeter_pos u) ht)
    (frontier_chain_of_reachable he)
  have he' := finite_history_prefix_iso A hj hf
  have hn := A.next_eq m u e t f he ht hi
  rw [hd, Option.map_some] at hn
  obtain ⟨l, r, hr⟩ := List.append_of_mem hc
  have hr' : t.holes = l.map (List.map g) ++ c.map g :: r.map (List.map g) := by
    rw [hi.holes, hr, List.map_append, List.map_cons]
  have hx : g d ∈ c.map g := List.mem_map_of_mem hdc
  have hnew := he'.holes
  rw [EdgePeelingAlgorithm.explore, EdgePeelingAlgorithm.explore, hd, hn,
    holes_peel_at hF hr hdc, holes_peel_at hS hr' hx] at hnew
  simp only [List.map_append, List.append_assoc] at hnew
  have ha := List.append_cancel_left hnew
  exact List.append_cancel_right ha

/-- A finite exhaustive reference determines its watched cycles up to a
given history time. The same relabelling is used at every earlier peel. -/
theorem distSeq_map_of_history_iso {m u : BMap} [Finite m.Dart] (A : EdgePeelingAlgorithm)
    (hA : A.IsExhaustive) (pick : List (List m.Dart) → Option (List m.Dart))
    (pick' : List (List u.Dart) → Option (List u.Dart))
    (hmem : ∀ {l c}, pick l = some c → c ∈ l)
    {N : ℕ} {f : m.Dart → u.Dart} (hf : IsIso f (A.explore m N) (A.explore u N))
    (hp : ∀ l, pick' (l.map (List.map (across f))) = (pick l).map (List.map (across f)))
    (i : ℕ) {s : ℕ} {z : Option (List m.Dart)} (hs : A.distSeq m pick i = (s, z)) (hN : s ≤ N) :
    A.distSeq u pick' i = (s, z.map (List.map (across f))) := by
  let g := across f
  have hh (t : ℕ) (ht : t ≤ N) :
      A.next u (A.explore u t) = (A.next m (A.explore m t)).map g :=
    A.next_eq m u _ _ f (explore_reachable A m t) (explore_reachable A u t)
      (finite_history_prefix_iso A ht hf)
  induction i generalizing s z with
  | zero =>
    simp only [EdgePeelingAlgorithm.distSeq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    simp only [EdgePeelingAlgorithm.distSeq, Option.map_some, Prod.mk.injEq, true_and,
      Option.some.injEq]
    have hi := finite_history_prefix_iso A (Nat.zero_le N) hf
    have H := hi.holes
    simp only [EdgePeelingAlgorithm.explore, WithHoles.start, List.map_cons, List.map_nil,
      List.cons.injEq, and_true] at H
    exact H
  | succ i ih =>
    cases he : A.distSeq m pick i with
    | mk r o =>
      cases o with
      | none =>
        rw [EdgePeelingAlgorithm.distSeq, he, EdgePeelingAlgorithm.distStep.eq_def] at hs
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
        rw [EdgePeelingAlgorithm.distSeq, ih he hN, EdgePeelingAlgorithm.distStep.eq_def]
        rfl
      | some c =>
        have hc := distSeq_some_mem_holes A m pick hmem i he
        have hex := exists_peel_on_hole_of_finite A hA m hc
        let j := Nat.find hex
        obtain ⟨hj, d, hdc, hd⟩ := Nat.find_spec hex
        have hfirst (t : ℕ) (ht : r ≤ t) (ht' : t < j) (b : m.Dart) (hb : b ∈ c) :
            A.next m (A.explore m t) ≠ some b :=
          fun hn => (not_lt_of_ge (Nat.find_min' hex ⟨ht, b, hb, hn⟩)) ht'
        have hnext := distSeq_succ_of_first A m pick he hj hd hdc hfirst
        rw [hnext] at hs
        obtain ⟨hs, hz⟩ := Prod.mk.inj hs
        subst s
        subst z
        have hjN : j ≤ N := (Nat.le_succ j).trans hN
        have hcj := mem_holes_of_unpeeled A m hj hc hfirst
        have hdu : A.next u (A.explore u j) = some (g d) := by rw [hh j hjN, hd, Option.map_some]
        have hfirst' (t : ℕ) (ht : r ≤ t) (ht' : t < j) (b : u.Dart) (hb : b ∈ c.map g) :
            A.next u (A.explore u t) ≠ some b := by
          intro h
          have htN := ht'.le.trans hjN
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
          have hct := mem_holes_of_unpeeled A m ht hc
            (fun v hv hv' => hfirst v hv (hv'.trans ht'))
          rw [hh t htN] at h
          cases hnt : A.next m (A.explore m t) with
          | none => simp [hnt] at h
          | some b =>
            have hab : g b = g a := by
              simpa only [hnt, Option.map_some, Option.some.injEq] using h
            have hi := finite_history_prefix_iso A htN hf
            have hv := valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m t)
            obtain ⟨v, hv₀, hv₁⟩ := A.mem_hole m _ b hnt
            have hinj : Set.InjOn g {d | d ∈ (A.explore m t).holes.flatten} := by
              intro x hx y hy hxy
              obtain ⟨c₁, hc₁, hx₁⟩ := List.mem_flatten.mp hx
              obtain ⟨c₂, hc₂, hy₂⟩ := List.mem_flatten.mp hy
              exact m.edge.injective (hi.bijOn.injOn (hv.right_side c₁ hc₁ x hx₁)
                (hv.right_side c₂ hc₂ y hy₂) (u.edge.injective hxy))
            have heq := hinj (List.mem_flatten.mpr ⟨v, hv₀, hv₁⟩)
              (List.mem_flatten.mpr ⟨c, hct, ha⟩) hab
            exact hfirst t ht ht' a ha (heq ▸ hnt)
        have hprev := ih he (hj.trans hjN)
        change A.distSeq u pick' i = (r, some (c.map g)) at hprev
        rw [distSeq_succ_of_first A u pick' hprev hj hdu (List.mem_map_of_mem hdc) hfirst',
          peelHole_map_of_history_iso A hN hf hcj hdc hd, hp]

/-- The first peel of the largest cycle watched at index `i`, with the
state immediately before that peel and the boundary that is peeled. -/
structure LargestPeel (A : EdgePeelingAlgorithm) (m : BMap) (i j : ℕ) where
  start : ℕ
  cycle : List m.Dart
  dart : m.Dart
  start_eq : A.distSeq m EdgePeelingAlgorithm.pickLargest i = (start, some cycle)
  start_le : start ≤ j
  next_eq : A.next m (A.explore m j) = some dart
  dart_mem : dart ∈ cycle
  first : ∀ t, start ≤ t → t < j → ∀ b ∈ cycle, A.next m (A.explore m t) ≠ some b

/-- An explored history up to a first watched peel determines the time
and the selected boundary, even when the remaining fillings differ. -/
noncomputable def LargestPeel.transport {m u : BMap} [Finite m.Dart] {A : EdgePeelingAlgorithm}
    (hA : A.IsExhaustive) {i j : ℕ} (T : LargestPeel A m i j) {f : m.Dart → u.Dart}
    (hf : IsIso f (A.explore m j) (A.explore u j)) : LargestPeel A u i j := by
  let g := across f
  have hn (t : ℕ) (ht : t ≤ j) :
      A.next u (A.explore u t) = (A.next m (A.explore m t)).map g :=
    A.next_eq m u _ _ f (explore_reachable A m t) (explore_reachable A u t)
      (finite_history_prefix_iso A ht hf)
  have hc := distSeq_some_mem_holes A m _ (fun h => List.mem_of_find?_eq_some h) i T.start_eq
  refine ⟨T.start, T.cycle.map g, g T.dart, ?_, T.start_le, ?_, List.mem_map_of_mem T.dart_mem, ?_⟩
  · exact distSeq_map_of_history_iso A hA _ _ (fun h => List.mem_of_find?_eq_some h) hf
      (pickLargest_map g) i T.start_eq T.start_le
  · rw [hn j le_rfl, T.next_eq, Option.map_some]
  · intro t ht htj b hb hnext
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    have hct := mem_holes_of_unpeeled A m ht hc
      (fun r hr hrt => T.first r hr (hrt.trans htj))
    rw [hn t htj.le] at hnext
    cases hs : A.next m (A.explore m t) with
    | none => simp [hs] at hnext
    | some d =>
      have he : g d = g a := by
        simpa only [hs, Option.map_some, Option.some.injEq] using hnext
      obtain ⟨c, hcm, hdc⟩ := A.mem_hole m _ d hs
      have hv := valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m t)
      have hi := finite_history_prefix_iso A htj.le hf
      have he' : d = a := m.edge.injective (hi.bijOn.injOn (hv.right_side c hcm d hdc)
        (hv.right_side T.cycle hct a ha) (u.edge.injective he))
      exact T.first t ht htj a ha (he' ▸ hs)

/-- A finite map has a first watched peel whenever its current largest
cycle is present. -/
theorem exists_largestPeel {A : EdgePeelingAlgorithm} (hA : A.IsExhaustive)
    {m : BMap} [Finite m.Dart] {i r : ℕ} {cy : List m.Dart}
    (hi : A.distSeq m EdgePeelingAlgorithm.pickLargest i = (r, some cy)) :
    ∃ j, Nonempty (LargestPeel A m i j) := by
  have hc := distSeq_some_mem_holes A m _ (fun h => List.mem_of_find?_eq_some h) i hi
  have h := exists_peel_on_hole_of_finite A hA m hc
  obtain ⟨hr, d, hd, hn⟩ := Nat.find_spec h
  exact ⟨Nat.find h, ⟨r, cy, d, hi, hr, hn, hd,
    fun t ht hlt b hb hbad => (not_lt_of_ge (Nat.find_min' h ⟨ht, b, hb, hbad⟩)) hlt⟩⟩

/-- The first watched peel occurs at a unique exploration time. -/
theorem LargestPeel.time_eq {A : EdgePeelingAlgorithm} {m : BMap} {i j j' : ℕ}
    (T : LargestPeel A m i j) (T' : LargestPeel A m i j') : j = j' := by
  obtain ⟨hs, hc⟩ := Prod.mk.inj (T.start_eq.symm.trans T'.start_eq)
  have hcy := Option.some.inj hc
  apply le_antisymm
  · by_contra! h
    exact T.first j' (hs ▸ T'.start_le) h T'.dart (hcy ▸ T'.dart_mem) T'.next_eq
  · by_contra! h
    exact T'.first j (hs.symm ▸ T.start_le) h T.dart (hcy.symm ▸ T.dart_mem) T.next_eq

/-- The time from which a distinguished cycle is watched never decreases. -/
theorem distSeq_time_monotone (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive)
    (m : BMap) [Finite m.Dart] (pick : List (List m.Dart) → Option (List m.Dart))
    (hmem : ∀ {l c}, pick l = some c → c ∈ l) :
    Monotone (fun i => (A.distSeq m pick i).1) := by
  apply monotone_nat_of_le_succ
  intro i
  cases h : A.distSeq m pick i with
  | mk r o =>
    change r ≤ (A.distSeq m pick (i + 1)).1
    cases o with
    | none =>
      rw [EdgePeelingAlgorithm.distSeq, h]
      exact le_rfl
    | some cy =>
      have hc := distSeq_some_mem_holes A m pick hmem i h
      have hex := exists_peel_on_hole_of_finite A hA m hc
      obtain ⟨hr, d, hd, hn⟩ := Nat.find_spec hex
      have hf (t : ℕ) (ht : r ≤ t) (ht' : t < Nat.find hex) (b : m.Dart) (hb : b ∈ cy) :
          A.next m (A.explore m t) ≠ some b :=
        fun hbad => (not_lt_of_ge (Nat.find_min' hex ⟨ht, b, hb, hbad⟩)) ht'
      rw [distSeq_succ_of_first A m pick h hr hn hd hf]
      exact hr.trans (Nat.le_succ _)

/-- All observed perimeters through the current watch are constant on
its old exploration cylinder. -/
theorem LargestPeel.perim_prefix_eq {m u : BMap} [Finite m.Dart] {A : EdgePeelingAlgorithm}
    (hA : A.IsExhaustive) {i j : ℕ} (T : LargestPeel A m i j) {f : m.Dart → u.Dart}
    (hf : IsIso f (A.explore m j) (A.explore u j)) {k : ℕ} (hk : k ≤ i) :
    A.perimLargest u k = A.perimLargest m k := by
  have ht := (distSeq_time_monotone A hA m EdgePeelingAlgorithm.pickLargest
    (fun h => List.mem_of_find?_eq_some h) hk)
  change (A.distSeq m EdgePeelingAlgorithm.pickLargest k).1 ≤
    (A.distSeq m EdgePeelingAlgorithm.pickLargest i).1 at ht
  rw [T.start_eq] at ht
  cases hs : A.distSeq m EdgePeelingAlgorithm.pickLargest k with
  | mk r o =>
    rw [hs] at ht
    have hu := distSeq_map_of_history_iso A hA _ _ (fun h => List.mem_of_find?_eq_some h) hf
      (pickLargest_map (across f)) k hs (ht.trans T.start_le)
    unfold EdgePeelingAlgorithm.perimLargest EdgePeelingAlgorithm.distHalfPerim
    rw [hs, hu]
    cases o <;> simp

end GrowthFragmentationMartingales.P66
