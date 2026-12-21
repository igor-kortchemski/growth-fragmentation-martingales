/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.TurnClockGeometry
public import GrowthFragmentationMartingales.Proofs.T68.WatchedRealization
public import GrowthFragmentationMartingales.Proofs.T68.MarkAncestry

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.T68

set_option backward.isDefEq.respectTransparency false

/-- Dual height of the face on the explored side of a frontier dart. -/
@[expose] noncomputable def boundarySideHeight (m : BMap) (d : m.Dart) : ℕ :=
  faceHeight m.toRootedMap (m.leftFace (m.edge d))

/-- The selected daughter cannot contain any side below the minimum height
of the global peel that creates it. -/
theorem WatchedPeel.layer_daughter_height_ge {m : BMap} (hm : HasFiniteApproximants m)
    {pick : List (List m.Dart) → Option (List m.Dart)} {i : ℕ}
    (T : WatchedPeel layerAlgorithm m pick i) (hpick : ∀ l c, pick l = some c → c ∈ l)
    {a : m.Dart} (ha : a ∈ T.daughter) : boundarySideHeight m T.dart ≤ boundarySideHeight m a := by
  let A := layerAlgorithm
  let e := A.explore m T.time
  have H := T.daughter_mem hpick
  rw [EdgePeelingAlgorithm.explore, T.next_eq] at H
  have hmin := layerAlgorithm_next_min_height_of_approximants m hm T.time T.next_eq
  rcases frontier_dart_before_or_new_face H ha with ⟨c, hc, hac⟩ | ⟨he, hn⟩
  · exact hmin c hc a hac
  · change faceHeight m.toRootedMap (m.leftFace (m.edge T.dart)) ≤
      faceHeight m.toRootedMap (m.leftFace (m.edge a))
    rw [he, faceHeight_discovery (explore_reachable A m T.time) hn hmin]
    exact Nat.le_succ _

/-- A retained daughter has no side more than one layer above the peeled
side. Old sides use the two-height invariant at the global frontier. -/
theorem WatchedPeel.layer_daughter_height_le_succ {m : BMap} (hm : HasFiniteApproximants m)
    {pick : List (List m.Dart) → Option (List m.Dart)} {i : ℕ}
    (T : WatchedPeel layerAlgorithm m pick i) (hpick : ∀ l c, pick l = some c → c ∈ l)
    {a : m.Dart} (ha : a ∈ T.daughter) : boundarySideHeight m a ≤ boundarySideHeight m T.dart + 1 := by
  let A := layerAlgorithm
  have H := T.daughter_mem hpick
  rw [EdgePeelingAlgorithm.explore, T.next_eq] at H
  have hmin := layerAlgorithm_next_min_height_of_approximants m hm T.time T.next_eq
  rcases frontier_dart_before_or_new_face H ha with ⟨c, hc, hac⟩ | ⟨he, hn⟩
  · obtain ⟨r, hr⟩ := layerAlgorithm_cycleLayerBlocks_of_approximants m hm T.time
    have bounds (b : List m.Dart) (hb : b ∈ (A.explore m T.time).holes)
        (d : m.Dart) (hd : d ∈ b) : r ≤ boundarySideHeight m d ∧ boundarySideHeight m d ≤ r+1 := by
      obtain ⟨u, l, hrot, hu, hl⟩ := hr b hb
      rcases List.mem_append.mp (hrot.mem_iff.mp hd) with h | h
      · have he : boundarySideHeight m d = r+1 := hu _ h
        rw [he]
        exact ⟨Nat.le_succ r, le_rfl⟩
      · have he : boundarySideHeight m d = r := hl _ h
        rw [he]
        exact ⟨le_rfl, Nat.le_succ r⟩
    exact (bounds c hc a hac).2.trans (Nat.succ_le_succ
      (bounds T.cycle (T.cycle_mem hpick) T.dart T.dart_mem).1)
  · change faceHeight m.toRootedMap (m.leftFace (m.edge a)) ≤
      faceHeight m.toRootedMap (m.leftFace (m.edge T.dart)) + 1
    rw [he, faceHeight_discovery (explore_reachable A m T.time) hn hmin]

/-- Count the sides still at the starting height on the watched cycle. -/
@[expose] noncomputable def watchedRemaining (m : BMap)
    (pick : List (List m.Dart) → Option (List m.Dart)) (r i : ℕ) : ℕ :=
  (((layerAlgorithm.distSeq m pick i).2).map
    (List.countP (fun a => decide (boundarySideHeight m a = r)))).getD 0

/-- The categorical prefix perimeter equals the actual watched
half-perimeter at each index in an admissible window. -/
theorem watchedPerimeter_eq_of_focused_window {m : BMap} (hm : HasFiniteApproximants m)
    (pick : List (List m.Dart) → Option (List m.Dart)) (hpick : ∀ l c, pick l = some c → c ∈ l)
    {k p : ℕ} {c : List m.Dart} (hc : (layerAlgorithm.distSeq m pick k).2 = some c)
    (hlen : c.length = 2*p) {δ : ℝ} {w : TurnPrefix p} (hw : w ∈ turnWindow δ p)
    (hobs : ∀ i : Fin (2*p), orientedObservation layerAlgorithm m pick (k+i.val) = w i) :
    ∀ i ≤ 2*p, layerAlgorithm.distHalfPerim m pick (k+i) = prefixPerimeter w i := by
  let A := layerAlgorithm
  have H (i : ℕ) (hi : i ≤ 2*p) :
      ∃ b, (A.distSeq m pick (k+i)).2 = some b ∧ b.length = 2 * prefixPerimeter w i := by
    induction i with
    | zero => exact ⟨c, hc, (prefixPerimeter_zero w).symm ▸ hlen⟩
    | succ i ih =>
      have hil : i < 2*p := hi
      obtain ⟨b,hb,hb'⟩ := ih hil.le
      obtain ⟨T,ht⟩ := (orientedObservation_eq_some_iff A m pick _ _).mp
        ((hobs ⟨i,hil⟩).trans (prefixLetter_observed hw ⟨i,hil⟩))
      have he : T.cycle = b :=
        Option.some.inj ((congrArg Prod.snd T.start_eq).symm.trans hb)
      obtain ⟨_,hl⟩ := T.realizes hm hpick (he.symm ▸ hb') (by
        rw [ht]
        exact prefixPerimeter_succ hw hil)
      exact ⟨T.daughter,congrArg Prod.snd T.succ_eq,hl⟩
  intro i hi
  obtain ⟨b,hb,hl⟩ := H i hi
  change (((A.distSeq m pick (k+i)).2).map List.length).getD 0 / 2 = _
  rw [hb]
  change b.length / 2 = _
  omega

/-- A localized prefix of the interleaved layer exploration completes its
turn exactly at the categorical clock. Other holes can be explored at
arbitrary times between the watched peels. The initial cycle is at a
single height, and the conclusion also applies to a turn starting later
than the initial root boundary. -/
theorem global_turn_eq_prefix_first_zero {m : BMap} (hm : HasFiniteApproximants m)
    (pick : List (List m.Dart) → Option (List m.Dart)) (hpick : ∀ l c, pick l = some c → c ∈ l)
    {k r p : ℕ} {c : List m.Dart} (hc : (layerAlgorithm.distSeq m pick k).2 = some c)
    (hlen : c.length = 2*p) (hh : ∀ a ∈ c, boundarySideHeight m a = r)
    {δ : ℝ} {w : TurnPrefix p} (hw : w ∈ turnWindow δ p)
    (hobs : ∀ i : Fin (2*p), orientedObservation layerAlgorithm m pick (k+i.val) = w i) :
    watchedRemaining m pick r (k+prefixTurnTime w) = 0 ∧
      ∀ i < prefixTurnTime w, watchedRemaining m pick r (k+i) ≠ 0 := by
  let A := layerAlgorithm
  let H := boundarySideHeight m
  let low (a : m.Dart) := decide (H a = r)
  let R (i : ℕ) := watchedRemaining m pick r (k+i)
  have Obs (i : ℕ) (hi : i < 2*p) :
      ∃ T : WatchedPeel A m pick (k+i), T.letter = prefixLetter w i :=
    (orientedObservation_eq_some_iff A m pick _ _).mp
      ((hobs ⟨i, hi⟩).trans (prefixLetter_observed hw ⟨i, hi⟩))
  have start (i : ℕ) (hi : i ≤ 2*p) :
      ∃ b, (A.distSeq m pick (k+i)).2 = some b ∧ b.length = 2 * prefixPerimeter w i ∧
        ∀ a ∈ b, r ≤ H a := by
    induction i with
    | zero =>
      exact ⟨c, hc, (prefixPerimeter_zero w).symm ▸ hlen,
        fun a ha => (hh a ha).ge⟩
    | succ i ih =>
      have hil : i < 2*p := Nat.lt_of_succ_le hi
      obtain ⟨b, hb, hlen', hmin⟩ := ih hil.le
      obtain ⟨T, hT⟩ := Obs i hil
      have he : T.cycle = b :=
        Option.some.inj ((congrArg Prod.snd T.start_eq).symm.trans hb)
      have hd : r ≤ H T.dart := hmin _ (he ▸ T.dart_mem)
      obtain ⟨_, hlen''⟩ := T.realizes hm hpick (he.symm ▸ hlen') (by
        rw [hT]; exact prefixPerimeter_succ hw hil)
      have hnext : (A.distSeq m pick (k+(i+1))).2 = some T.daughter :=
        congrArg Prod.snd T.succ_eq
      exact ⟨T.daughter, hnext, hlen'',
        fun a ha => hd.trans (T.layer_daughter_height_ge hm hpick ha)⟩
  apply prefixTurnTime_eq_first_zero hw R
  · change watchedRemaining m pick r k = _
    rw [watchedRemaining, hc]
    exact (List.countP_eq_length.mpr (fun a ha => decide_eq_true (hh a ha))).trans hlen
  · intro i hi hR
    obtain ⟨b, hb, hlb, hmin⟩ := start i hi.le
    obtain ⟨T, hT⟩ := Obs i hi
    have he : T.cycle = b :=
      Option.some.inj ((congrArg Prod.snd T.start_eq).symm.trans hb)
    have hRi : R i = T.cycle.countP low := by
      change ((A.distSeq m pick (k+i)).2.map (List.countP low)).getD 0 = _
      rw [hb, he]
      rfl
    have hRd : R (i+1) = T.daughter.countP low := by
      change ((A.distSeq m pick (k+i+1)).2.map (List.countP low)).getD 0 = _
      rw [T.succ_eq]
      rfl
    have hlive : 0 < T.cycle.countP low := Nat.pos_of_ne_zero (hRi ▸ hR)
    obtain ⟨a, ha, hra⟩ := List.countP_pos_iff.mp hlive
    have hHeight : H T.dart = r := le_antisymm
      ((layerAlgorithm_next_min_height_of_approximants m hm T.time T.next_eq
        _ (T.cycle_mem hpick) a ha).trans (of_decide_eq_true hra).le)
      (hmin _ (he ▸ T.dart_mem))
    obtain ⟨_, hlen'⟩ := T.realizes hm hpick (he.symm ▸ hlb) (by
      rw [hT]; exact prefixPerimeter_succ hw hi)
    have hupdate := T.layer_remaining_update hm hpick
    change (T.daughter.countP (fun a => decide (H a = H T.dart)) : ℝ) =
      min (T.daughter.length : ℝ) (max 0 ((T.cycle.countP (fun a => decide (H a = H T.dart)) : ℝ)
        - T.letter.consumption)) at hupdate
    rw [hHeight, hlen', Nat.cast_mul, Nat.cast_ofNat, hT] at hupdate
    simpa only [hRi, hRd] using hupdate

/-- At the end of a complete localized turn the surviving cycle is
uniformly at the next layer, so its boundary is again at a single height. -/
theorem global_turn_terminal_uniform {m : BMap} (hm : HasFiniteApproximants m)
    (pick : List (List m.Dart) → Option (List m.Dart)) (hpick : ∀ l c, pick l = some c → c ∈ l)
    {k r p : ℕ} {c : List m.Dart} (hc : (layerAlgorithm.distSeq m pick k).2 = some c)
    (hlen : c.length = 2*p) (hh : ∀ a ∈ c, boundarySideHeight m a = r)
    {δ : ℝ} {w : TurnPrefix p} (hw : w ∈ turnWindow δ p)
    (hobs : ∀ i : Fin (2*p), orientedObservation layerAlgorithm m pick (k+i.val) = w i) :
    ∃ b, (layerAlgorithm.distSeq m pick (k+prefixTurnTime w)).2 = some b ∧
      ∀ a ∈ b, boundarySideHeight m a = r+1 := by
  let t := prefixTurnTime w
  obtain ⟨hz, hbefore⟩ := global_turn_eq_prefix_first_zero hm pick hpick hc hlen hh hw hobs
  have ht : 0 < t := by
    by_contra hn
    have ht0 : t = 0 := by omega
    change watchedRemaining m pick r (k+t) = 0 at hz
    rw [ht0, add_zero, watchedRemaining, hc] at hz
    have hcount := List.countP_eq_length.mpr (fun a ha => decide_eq_true (hh a ha))
    change List.countP (fun a => decide (boundarySideHeight m a = r)) c = 0 at hz
    rw [hcount, hlen] at hz
    have := hw.1
    omega
  have htmax : t ≤ 2*p := turnTime_le _ _ _ _
  have Obs (i : ℕ) (hi : i < 2*p) : Nonempty (WatchedPeel layerAlgorithm m pick (k+i)) := by
    obtain ⟨T, _⟩ := (orientedObservation_eq_some_iff layerAlgorithm m pick _ _).mp
      ((hobs ⟨i, hi⟩).trans (prefixLetter_observed hw ⟨i, hi⟩))
    exact ⟨T⟩
  have lower (i : ℕ) (hi : i ≤ 2*p) :
      ∃ b, (layerAlgorithm.distSeq m pick (k+i)).2 = some b ∧
        ∀ a ∈ b, r ≤ boundarySideHeight m a := by
    induction i with
    | zero => exact ⟨c, hc, fun a ha => (hh a ha).ge⟩
    | succ i ih =>
      have hil : i < 2*p := hi
      obtain ⟨b, hb, hmin⟩ := ih hil.le
      obtain ⟨T⟩ := Obs i hil
      have he : T.cycle = b :=
        Option.some.inj ((congrArg Prod.snd T.start_eq).symm.trans hb)
      exact ⟨T.daughter, congrArg Prod.snd T.succ_eq, fun a ha =>
        (hmin _ (he ▸ T.dart_mem)).trans (T.layer_daughter_height_ge hm hpick ha)⟩
  let i := t-1
  have hi : i < t := by omega
  have hit : i+1 = t := by omega
  obtain ⟨T⟩ := Obs i (hi.trans_le htmax)
  obtain ⟨b, hb, hbmin⟩ := lower i (hi.le.trans htmax)
  have he : T.cycle = b :=
    Option.some.inj ((congrArg Prod.snd T.start_eq).symm.trans hb)
  have hdle : boundarySideHeight m T.dart ≤ r := by
    have H := hbefore i hi
    rw [watchedRemaining, hb] at H
    change b.countP (fun a => decide (boundarySideHeight m a = r)) ≠ 0 at H
    obtain ⟨a, ha, hr⟩ := List.countP_pos_iff.mp (Nat.pos_of_ne_zero H)
    exact (layerAlgorithm_next_min_height_of_approximants m hm T.time T.next_eq _
      (T.cycle_mem hpick) a (he.symm ▸ ha)).trans (of_decide_eq_true hr).le
  have hde : boundarySideHeight m T.dart = r := le_antisymm hdle (hbmin _ (he ▸ T.dart_mem))
  have hs : (layerAlgorithm.distSeq m pick (k+t)).2 = some T.daughter := by
    rw [← hit]
    exact congrArg Prod.snd T.succ_eq
  refine ⟨T.daughter, hs, fun a ha => ?_⟩
  have hu := T.layer_daughter_height_le_succ hm hpick ha
  have hl := T.layer_daughter_height_ge hm hpick ha
  rw [hde] at hu hl
  change watchedRemaining m pick r (k+t) = 0 at hz
  rw [watchedRemaining, hs] at hz
  have hn : boundarySideHeight m a ≠ r := fun h =>
    (Nat.ne_of_gt (List.countP_pos_iff.mpr ⟨a, ha, decide_eq_true h⟩)) hz
  omega

end GrowthFragmentationMartingales.T68
