/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.InfiniteWatch
public import GrowthFragmentationMartingales.Proofs.T68.MarkAncestry

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 GrowthFragmentationMartingales.T68 WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.P66

/-- Agreement of the ordered frontiers and the selected darts through
a deterministic exploration time. -/
structure PeelHistoryMap (A : EdgePeelingAlgorithm) {m u : BMap} (g : m.Dart → u.Dart)
    (N : ℕ) : Prop where
  holes : ∀ s ≤ N, (A.explore u s).holes = (A.explore m s).holes.map (List.map g)
  next : ∀ s ≤ N, A.next u (A.explore u s) = (A.next m (A.explore m s)).map g
  inj : ∀ s ≤ N, Set.InjOn g {a | a ∈ (A.explore m s).holes.flatten}
  sourceFrontier : ∀ s ≤ N, Frontier (A.explore m s)
  targetFrontier : ∀ s ≤ N, Frontier (A.explore u s)

/-- A finite reference history gives the same dart map at all earlier
frontiers. -/
theorem peelHistoryMap_of_historyIso {m u : BMap} [Finite m.Dart] (A : EdgePeelingAlgorithm)
    {N : ℕ} {f : m.Dart → u.Dart} (hf : IsIso f (A.explore m N) (A.explore u N)) :
    PeelHistoryMap A (across f) N := by
  let hi (s : ℕ) (hs : s ≤ N) := finite_history_prefix_iso A hs hf
  have hm (s : ℕ) := frontier_of_reachable (perimeter_pos m) (explore_reachable A m s)
  refine ⟨fun s hs => (hi s hs).holes, ?_, ?_, fun s _ => hm s, ?_⟩
  · intro s hs
    exact A.next_eq m u _ _ f (explore_reachable A m s) (explore_reachable A u s) (hi s hs)
  · intro s hs a ha b hb he
    obtain ⟨c, hc, hca⟩ := List.mem_flatten.mp ha
    obtain ⟨d, hd, hdb⟩ := List.mem_flatten.mp hb
    exact m.edge.injective ((hi s hs).bijOn.injOn ((hm s).valid.right_side c hc a hca)
      ((hm s).valid.right_side d hd b hdb) (u.edge.injective he))
  · intro s hs
    exact frontier_of_same (hi s hs) (hm s)
      (valid_of_edgeReachable (perimeter_pos u) (explore_reachable A u s))
      (frontier_chain_of_reachable (explore_reachable A m s))

/-- The selected dart belongs to a given source hole exactly when its
image belongs to the corresponding target hole. -/
theorem PeelHistoryMap.mem_map_iff {A : EdgePeelingAlgorithm} {m u : BMap}
    {g : m.Dart → u.Dart} {N s : ℕ} (H : PeelHistoryMap A g N) (hs : s ≤ N)
    {d : m.Dart} (hd : A.next m (A.explore m s) = some d)
    {c : List m.Dart} (hc : c ∈ (A.explore m s).holes) :
    g d ∈ c.map g ↔ d ∈ c := by
  refine ⟨?_, List.mem_map_of_mem⟩
  intro h
  obtain ⟨b, hb, he⟩ := List.mem_map.mp h
  obtain ⟨v, hv, hdv⟩ := A.mem_hole m _ d hd
  have he' := H.inj s hs (List.mem_flatten.mpr ⟨c, hc, hb⟩)
    (List.mem_flatten.mpr ⟨v, hv, hdv⟩) he
  exact he' ▸ hb

/-- Compare two completions through a common finite reference. The
inverse used on revealed sides is valid at every earlier frontier. -/
theorem exists_peelHistoryMap_of_common_reference {m u v : BMap} [Finite m.Dart]
    (A : EdgePeelingAlgorithm) {N : ℕ} {f : m.Dart → u.Dart} {f' : m.Dart → v.Dart}
    (hf : IsIso f (A.explore m N) (A.explore u N))
    (hf' : IsIso f' (A.explore m N) (A.explore v N)) :
    ∃ g : u.Dart → v.Dart, PeelHistoryMap A g N ∧
      ∀ s ≤ N, ∀ b ∈ (A.explore m s).holes, (b.map (across f)).map g = b.map (across f') := by
  let S : Set m.Dart := {d | m.edge d ∈ (A.explore m N).sides}
  let : Nonempty m.Dart := ⟨m.root⟩
  let g := across f' ∘ Function.invFunOn (across f) S
  let H := peelHistoryMap_of_historyIso A hf
  let H' := peelHistoryMap_of_historyIso A hf'
  have hinj : Set.InjOn (across f) S := by
    intro a ha b hb he
    exact m.edge.injective (hf.bijOn.injOn ha hb (u.edge.injective he))
  have hfaces : Monotone (fun s => (A.explore m s).faces) := by
    apply monotone_nat_of_le_succ
    intro s
    rw [EdgePeelingAlgorithm.explore]
    split
    · exact fun _ ha => Or.inr ha
    · exact le_rfl
  have hd (s : ℕ) (hs : s ≤ N) (b : List m.Dart) (hb : b ∈ (A.explore m s).holes)
      (d : m.Dart) (hd : d ∈ b) : g (across f d) = across f' d := by
    have he := (H.sourceFrontier s hs).valid.right_side b hb d hd
    exact congrArg (across f') (hinj.leftInvOn_invFunOn (show d ∈ S from hfaces hs he))
  have hmap (s : ℕ) (hs : s ≤ N) (b : List m.Dart) (hb : b ∈ (A.explore m s).holes) :
      (b.map (across f)).map g = b.map (across f') := by
    rw [List.map_map]
    exact List.map_congr_left (hd s hs b hb)
  refine ⟨g, ⟨?_, ?_, ?_, H.targetFrontier, H'.targetFrontier⟩, hmap⟩
  · intro s hs
    rw [H.holes s hs, H'.holes s hs, List.map_map]
    exact List.map_congr_left (fun b hb => (hmap s hs b hb).symm)
  · intro s hs
    rw [H.next s hs, H'.next s hs]
    cases hn : A.next m (A.explore m s) with
    | none => rfl
    | some d =>
      obtain ⟨b, hb, hdb⟩ := A.mem_hole m _ d hn
      simp only [Option.map_some, Option.some.injEq]
      exact (hd s hs b hb d hdb).symm
  · intro s hs a ha b hb he
    obtain ⟨c, hc, hca⟩ := List.mem_flatten.mp ha
    obtain ⟨d, hdm, hdb⟩ := List.mem_flatten.mp hb
    rw [H.holes s hs] at hc hdm
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hdm
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp hca
    obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hdb
    rw [hd s hs c₀ hc₀ a₀ ha₀, hd s hs d₀ hd₀ b₀ hb₀] at he
    exact congrArg (across f) (H'.inj s hs (List.mem_flatten.mpr ⟨_, hc₀, ha₀⟩)
      (List.mem_flatten.mpr ⟨_, hd₀, hb₀⟩) he)

/-- A selected frontier mark through a deterministic horizon. The mark
is a property of the boundary in the completed map. -/
structure FrontierMark (A : EdgePeelingAlgorithm) (m : BMap) (mark : List m.Dart → Prop)
    (N : ℕ) where
  hole : ℕ → List m.Dart
  frontier : ∀ s ≤ N, Frontier (A.explore m s)
  mem : ∀ s ≤ N, hole s ∈ (A.explore m s).holes
  marked : ∀ s ≤ N, mark (hole s)
  unique : ∀ s ≤ N, ∀ b ∈ (A.explore m s).holes, mark b → b = hole s

/-- A terminal mark and unique marks at earlier frontiers determine the
same ordered boundary index at every earlier time in matching histories. -/
theorem FrontierMark.map_of_terminal {A : EdgePeelingAlgorithm} {m u : BMap}
    {g : m.Dart → u.Dart} {N : ℕ} (H : PeelHistoryMap A g N)
    {mark : List m.Dart → Prop} {mark' : List u.Dart → Prop}
    (T : FrontierMark A m mark N) (U : FrontierMark A u mark' N)
    (he : (T.hole N).map g = U.hole N) :
    ∀ s ≤ N, (T.hole s).map g = U.hole s := by
  have step (s : ℕ) (hs : s + 1 ≤ N) (hn : (T.hole (s + 1)).map g = U.hole (s + 1)) :
      (T.hole s).map g = U.hole s := by
    have hs' := (Nat.le_succ s).trans hs
    obtain ⟨b, hb, hbU⟩ := List.mem_map.mp ((H.holes s hs') ▸ U.mem s hs')
    have persistT {b : List m.Dart} (hb : b ∈ (A.explore m s).holes)
        (hn : ∀ d ∈ b, A.next m (A.explore m s) ≠ some d) :
        b ∈ (A.explore m (s + 1)).holes :=
      mem_holes_of_unpeeled A m (Nat.le_succ s) hb
        (fun j hj hj' d hd => (show j = s by omega) ▸ hn d hd)
    have persistU {b : List u.Dart} (hb : b ∈ (A.explore u s).holes)
        (hn : ∀ d ∈ b, A.next u (A.explore u s) ≠ some d) :
        b ∈ (A.explore u (s + 1)).holes :=
      mem_holes_of_unpeeled A u (Nat.le_succ s) hb
        (fun j hj hj' d hd => (show j = s by omega) ▸ hn d hd)
    have hinj (r : ℕ) (hr : r ≤ N) : Set.InjOn (List.map g) {v | v ∈ (A.explore m r).holes} := by
      intro c hc d hd heq
      let S : Set m.Dart := {a | a ∈ (A.explore m r).holes.flatten}
      let : Nonempty m.Dart := ⟨m.root⟩
      let inv := Function.invFunOn g S
      have hinv := (H.inj r hr).leftInvOn_invFunOn
      have hmap (z : List m.Dart) (hz : z ∈ (A.explore m r).holes) :
          (z.map g).map inv = z := by
        rw [List.map_map]
        calc
          _ = z.map id :=
            List.map_congr_left (fun x hx => hinv (List.mem_flatten.mpr ⟨z, hz, hx⟩))
          _ = z := List.map_id z
      rw [← hmap c hc, heq, hmap d hd]
    have bothUntouched
        (hT : ∀ d ∈ T.hole s, A.next m (A.explore m s) ≠ some d)
        (hU : ∀ d ∈ U.hole s, A.next u (A.explore u s) ≠ some d) :
        (T.hole s).map g = U.hole s := by
      have ht := T.unique (s + 1) hs (T.hole s) (persistT (T.mem s hs') hT) (T.marked s hs')
      have hu := U.unique (s + 1) hs (U.hole s) (persistU (U.mem s hs') hU) (U.marked s hs')
      rwa [← ht, ← hu] at hn
    cases hd : A.next m (A.explore m s) with
    | none =>
      have hd' := H.next s hs'
      rw [hd, Option.map_none] at hd'
      exact bothUntouched (fun _ _ h => by rw [hd] at h; contradiction)
        (fun _ _ h => by rw [hd'] at h; contradiction)
    | some d =>
      have hd' := H.next s hs'
      rw [hd, Option.map_some] at hd'
      by_cases hT : d ∈ T.hole s
      · by_cases hU : d ∈ b
        · exact congrArg (List.map g) (frontier_hole_eq_of_common_dart
            (H.sourceFrontier s hs') (T.mem s hs') hb hT hU) |>.trans hbU
        · have hb' := persistT hb fun v hv h => hU (Option.some.inj (hd.symm.trans h) ▸ hv)
          have hu : U.hole s = U.hole (s + 1) :=
            U.unique (s + 1) hs (U.hole s)
              (persistU (U.mem s hs') (fun v hv h => hU ((H.mem_map_iff hs' hd hb).mp
                (hbU ▸ (Option.some.inj (hd'.symm.trans h)).symm ▸ hv)))) (U.marked s hs')
          have hbT : T.hole (s + 1) = b := hinj (s + 1) hs (T.mem _ hs) hb'
            (hn.trans (hu.symm.trans hbU.symm))
          have hTb := T.unique s hs' b hb (hbT ▸ T.marked _ hs)
          exact congrArg (List.map g) hTb.symm |>.trans hbU
      · have ht := T.unique (s + 1) hs (T.hole s)
          (persistT (T.mem s hs') (fun v hv h => hT (Option.some.inj (hd.symm.trans h) ▸ hv)))
          (T.marked s hs')
        have hfront : (T.hole s).map g ∈ (A.explore u s).holes := by
          rw [H.holes s hs']
          exact List.mem_map_of_mem (T.mem s hs')
        exact U.unique s hs' _ hfront (by rw [ht, hn]; exact U.marked _ hs)
  have back (d : ℕ) (hd : d ≤ N) : (T.hole (N - d)).map g = U.hole (N - d) := by
    induction d with
    | zero => exact he
    | succ d ih =>
      have heq : N - d = N - (d + 1) + 1 := by omega
      have ih' := ih (by omega)
      rw [heq] at ih'
      exact step _ (by omega) ih'
  intro s hs
  simpa only [Nat.sub_sub_self hs] using back (N - s) (Nat.sub_le ..)

/-- The number of peels of the marked branch completed by time `s`. -/
@[expose] noncomputable def FrontierMark.peels {A : EdgePeelingAlgorithm} {m : BMap} {mark : List m.Dart → Prop}
    {N : ℕ} (T : FrontierMark A m mark N) : ℕ → ℕ
  | 0 => 0
  | s + 1 => T.peels s + if ∃ d ∈ T.hole s, A.next m (A.explore m s) = some d then 1 else 0

/-- If the marked boundary is peeled and the mark is still visible,
its new boundary is a daughter of the peeled hole. -/
theorem FrontierMark.child_after_hit {A : EdgePeelingAlgorithm} {m : BMap}
    {mark : List m.Dart → Prop} {N s : ℕ} (T : FrontierMark A m mark N)
    (hs : s + 1 ≤ N) {d : m.Dart} (hd : d ∈ T.hole s)
    (hn : A.next m (A.explore m s) = some d) :
    T.hole (s + 1) ∈ peelHole (A.explore m s).faces d (after d (T.hole s)) := by
  have hs' := (Nat.le_succ s).trans hs
  have hmem := T.mem (s + 1) hs
  rw [EdgePeelingAlgorithm.explore, hn] at hmem
  obtain ⟨b, hb, hh⟩ := List.mem_flatMap.mp hmem
  by_cases hdb : d ∈ b
  · rw [ite_eq_left hdb] at hh
    rwa [frontier_hole_eq_of_common_dart (T.frontier s hs') hb (T.mem s hs') hdb hd] at hh
  · rw [ite_eq_right hdb, List.mem_singleton] at hh
    have he := T.unique s hs' b hb (hh ▸ T.marked _ hs)
    exact (hdb (he.symm ▸ hd)).elim

/-- All full exploration times through the horizon determine the watched
state at the corresponding index. No future peel is needed to read it. -/
theorem FrontierMark.distSeq_at {A : EdgePeelingAlgorithm} {m : BMap} {mark : List m.Dart → Prop}
    {N : ℕ} (T : FrontierMark A m mark N) {s : ℕ} (hs : s ≤ N) :
    let pick := fun l : List (List m.Dart) => l.find? (fun b => decide (mark b))
    ∃ r ≤ s, A.distSeq m pick (T.peels s) = (r, some (T.hole s)) ∧
      ∀ t, r ≤ t → t < s → ∀ d ∈ T.hole s, A.next m (A.explore m t) ≠ some d := by
  let pick := fun l : List (List m.Dart) => l.find? (fun b => decide (mark b))
  change ∃ r ≤ s, A.distSeq m pick (T.peels s) = (r, some (T.hole s)) ∧ _
  induction s with
  | zero =>
    have H := T.mem 0 hs
    change T.hole 0 ∈ [m.boundary] at H
    exact ⟨0, le_rfl, by rw [List.mem_singleton.mp H]; rfl, by omega⟩
  | succ s ih =>
    have hs' := (Nat.le_succ s).trans hs
    obtain ⟨r, hr, hseq, hfirst⟩ := ih hs'
    by_cases h : ∃ d ∈ T.hole s, A.next m (A.explore m s) = some d
    · obtain ⟨d, hd, hn⟩ := h
      have hnext (b : List m.Dart) (hb : b ∈ peelHole (A.explore m s).faces d (after d (T.hole s))) :
          b ∈ (A.explore m (s + 1)).holes := by
        rw [EdgePeelingAlgorithm.explore, hn]
        exact List.mem_flatMap.mpr ⟨_, T.mem s hs', by simpa only [ite_eq_left hd] using hb⟩
      have hchild := T.child_after_hit hs hd hn
      have hchosen : pick (peelHole (A.explore m s).faces d (after d (T.hole s))) =
          some (T.hole (s + 1)) := by
        unfold pick
        cases hh : (peelHole (A.explore m s).faces d (after d (T.hole s))).find?
            (fun b => decide (mark b)) with
        | none =>
          exact (List.find?_eq_none.mp hh _ hchild (decide_eq_true (T.marked _ hs))).elim
        | some b =>
          exact congrArg some (T.unique _ hs b (hnext _ (List.mem_of_find?_eq_some hh))
            (of_decide_eq_true (List.find?_some (p := fun b => decide (mark b)) hh)))
      refine ⟨s + 1, le_rfl, ?_, by omega⟩
      rw [FrontierMark.peels, ite_eq_left ⟨d, hd, hn⟩,
        distSeq_succ_of_first A m pick hseq hr hn hd hfirst, hchosen]
    · have hstay : T.hole s ∈ (A.explore m (s + 1)).holes :=
        mem_holes_of_unpeeled A m (Nat.le_succ s) (T.mem s hs') (fun j hj hj' d hd hn =>
          h ⟨d, hd, (show j = s by omega) ▸ hn⟩)
      have he := T.unique (s + 1) hs (T.hole s) hstay (T.marked s hs')
      refine ⟨r, hr.trans (Nat.le_succ s), ?_, ?_⟩
      · rw [FrontierMark.peels, ite_eq_right h, Nat.add_zero, ← he]
        exact hseq
      · intro t ht ht' d hd hn
        rw [← he] at hd
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with hh | rfl
        · exact hfirst t ht hh d hd hn
        · exact h ⟨d, hd, hn⟩

/-- The scan of a marked branch counts the same peels in matching
histories. -/
theorem FrontierMark.peels_eq_of_terminal {A : EdgePeelingAlgorithm} {m u : BMap}
    {g : m.Dart → u.Dart} {N : ℕ} (H : PeelHistoryMap A g N)
    {mark : List m.Dart → Prop} {mark' : List u.Dart → Prop}
    (T : FrontierMark A m mark N) (U : FrontierMark A u mark' N)
    (he : (T.hole N).map g = U.hole N) {s : ℕ} (hs : s ≤ N) :
    T.peels s = U.peels s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hs' := (Nat.le_succ s).trans hs
    have hm := T.map_of_terminal H U he s hs'
    have hnext := H.next s hs'
    have hi : (∃ d ∈ T.hole s, A.next m (A.explore m s) = some d) ↔
        (∃ d ∈ U.hole s, A.next u (A.explore u s) = some d) := by
      constructor
      · rintro ⟨d, hd, hn⟩
        exact ⟨g d, hm ▸ List.mem_map_of_mem hd, by rw [hnext, hn, Option.map_some]⟩
      · rintro ⟨b, hb, hn⟩
        rw [hnext] at hn
        cases hd : A.next m (A.explore m s) with
        | none => simp [hd] at hn
        | some d =>
          have he' : g d = b := by simpa only [hd, Option.map_some, Option.some.injEq] using hn
          exact ⟨d, (H.mem_map_iff hs' hd (T.mem s hs')).mp (hm.symm ▸ he'.symm ▸ hb), rfl⟩
    simp only [FrontierMark.peels, ih hs', hi]

/-- Every watch index through the current one is attained at a full
exploration time through the horizon. -/
theorem FrontierMark.peels_attains {A : EdgePeelingAlgorithm} {m : BMap} {mark : List m.Dart → Prop}
    {N : ℕ} (T : FrontierMark A m mark N) {s k : ℕ} (hk : k ≤ T.peels s) :
    ∃ t ≤ s, T.peels t = k := by
  induction s with
  | zero => exact ⟨0, le_rfl, (Nat.eq_zero_of_le_zero hk).symm⟩
  | succ s ih =>
    by_cases h : k ≤ T.peels s
    · obtain ⟨t, ht, he⟩ := ih h
      exact ⟨t, ht.trans (Nat.le_succ s), he⟩
    · have hstep : T.peels (s + 1) ≤ T.peels s + 1 := by
        rw [FrontierMark.peels]
        split <;> omega
      exact ⟨s + 1, le_rfl, by omega⟩

/-- Terminal mark agreement transports the entire observed perimeter
prefix up to the current watched cycle. -/
theorem FrontierMark.perimeter_prefix_eq_of_terminal {A : EdgePeelingAlgorithm} {m u : BMap}
    {g : m.Dart → u.Dart} {N : ℕ} (H : PeelHistoryMap A g N)
    {mark : List m.Dart → Prop} {mark' : List u.Dart → Prop}
    (T : FrontierMark A m mark N) (U : FrontierMark A u mark' N)
    (he : (T.hole N).map g = U.hole N) {k : ℕ} (hk : k ≤ T.peels N) :
    A.distHalfPerim m (fun l => l.find? (fun b => decide (mark b))) k =
      A.distHalfPerim u (fun l => l.find? (fun b => decide (mark' b))) k := by
  obtain ⟨t, ht, rfl⟩ := T.peels_attains hk
  obtain ⟨r, _, hr, _⟩ := T.distSeq_at ht
  obtain ⟨s, _, hs, _⟩ := U.distSeq_at ht
  have hc := T.peels_eq_of_terminal H U he ht
  have hmap := T.map_of_terminal H U he t ht
  unfold EdgePeelingAlgorithm.distHalfPerim
  rw [hr, hc, hs]
  simp [← hmap]

/-- On a finite pointed completion, a visible mark at the horizon
gives unique marked holes through all earlier frontiers. -/
noncomputable def pointedFrontierMark (A : EdgePeelingAlgorithm) (p : PMap)
    [Finite p.map.Dart] {N : ℕ} {c : List p.map.Dart} (hc : c ∈ (A.explore p.map N).holes)
    (hm : p.pt ∈ fillingVertices c) :
    FrontierMark A p.map (fun b => p.pt ∈ fillingVertices b) N := by
  have hex (s : ℕ) (hs : s ≤ N) := exists_pointed_hole_of_terminal A p hs hc hm
  let hole (s : ℕ) := if hs : s ≤ N then (hex s hs).choose else []
  have hprop (s : ℕ) (hs : s ≤ N) : hole s ∈ (A.explore p.map s).holes ∧
      p.pt ∈ fillingVertices (hole s) := by
    simpa only [hole, dite_eq_left hs] using (hex s hs).choose_spec
  exact ⟨hole, fun s _ => frontier_of_reachable (perimeter_pos p.map) (explore_reachable A p.map s),
    fun s hs => (hprop s hs).1, fun s hs => (hprop s hs).2,
    fun s hs _ hb hmb => pointed_hole_unique A p s hb (hprop s hs).1 hmb (hprop s hs).2⟩

/-- A trace on every frontier can be used at any finite horizon. -/
def FrontierMark.restrict {A : EdgePeelingAlgorithm} {m : BMap} {mark : List m.Dart → Prop}
    {N : ℕ} (T : FrontierMark A m mark N) {s : ℕ} (hs : s ≤ N) : FrontierMark A m mark s :=
  ⟨T.hole, fun _ ht => T.frontier _ (ht.trans hs), fun _ ht => T.mem _ (ht.trans hs),
    fun _ ht => T.marked _ (ht.trans hs), fun _ ht => T.unique _ (ht.trans hs)⟩

/-- A branch whose side fillings are finite is peeled at arbitrarily late
exploration times. -/
theorem exists_infinite_mark_peel_after (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive)
    {u : BMap} (hu : HasFiniteApproximants u)
    (H : ∀ j, ∃ c ∈ (A.explore u j).holes, (u.inside c).Infinite ∧
      ∀ b ∈ (A.explore u j).holes, b ≠ c → (u.inside b).Finite) (s : ℕ) :
    ∃ j ≥ s, ∃ c ∈ (A.explore u j).holes, (u.inside c).Infinite ∧
      ∃ d ∈ c, A.next u (A.explore u j) = some d := by
  obtain ⟨c, hc, hi, hside⟩ := H s
  have hex := exists_peel_on_hole_of_finite_compl A hA hu hc
    (finite_compl_inside_of_finite_sides A u hside)
  obtain ⟨hj, d, hd, hn⟩ := Nat.find_spec hex
  have hc' := mem_holes_of_unpeeled A u hj hc
    (fun t ht ht' b hb hbad => (not_lt_of_ge (Nat.find_min' hex ⟨ht, b, hb, hbad⟩)) ht')
  exact ⟨Nat.find hex, hj, c, hc', hi, d, hd, hn⟩

/-- The unique infinite holes at all earlier times form a marked history. -/
@[expose] noncomputable def infiniteFrontierMark (A : EdgePeelingAlgorithm)
    {u : BMap} (hu : HasFiniteApproximants u)
    (H : ∀ j, ∃ c ∈ (A.explore u j).holes, (u.inside c).Infinite ∧
      ∀ b ∈ (A.explore u j).holes, b ≠ c → (u.inside b).Finite) (N : ℕ) :
    FrontierMark A u (fun b => (u.inside b).Infinite) N where
  hole s := (H s).choose
  frontier s _ := by
    obtain ⟨m, hm, f, hf⟩ := exists_finite_explore_same A u hu s
    let : Finite m.Dart := hm
    exact (explore_cutGeometry A s ⟨f, hf⟩ hu).frontier
  mem s _ := (H s).choose_spec.1
  marked s _ := (H s).choose_spec.2.1
  unique s _ b hb hbm := by
    by_contra hi
    exact hbm ((H s).choose_spec.2.2 b hb hi)

end GrowthFragmentationMartingales.P66
