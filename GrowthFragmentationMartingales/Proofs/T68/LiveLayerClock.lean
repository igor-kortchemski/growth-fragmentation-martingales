/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.ChainBridge
public import GrowthFragmentationMartingales.Proofs.T68.LayerWatchMesh
public import GrowthFragmentationMartingales.Proofs.T68.HeightClock

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles K4InverseSampling
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68

theorem layerWatchStart_monotone (m : BMap) (pick : List (List m.Dart) → Option (List m.Dart)) :
    Monotone (layerWatchStart m pick) :=
  monotone_nat_of_le_succ (fun _ => Nat.le_add_right _ _)

theorem layerTurnDuration_pos_of_live {m : BMap} (hm : HasFiniteApproximants m)
    (pick : List (List m.Dart) → Option (List m.Dart)) (hpick : ∀ l c, pick l = some c → c ∈ l)
    (r : ℕ) {c : List m.Dart}
    (hc : (layerAlgorithm.distSeq m pick (layerWatchStart m pick r)).2 = some c) :
    0 < layerTurnDuration m pick r (layerWatchStart m pick r) := by
  let k := layerWatchStart m pick r
  change (layerAlgorithm.distSeq m pick k).2 = some c at hc
  have hh := (layerWatchStart_spec hm pick hpick r).1 c hc
  obtain ⟨d,_,hz,hmin,_⟩ := exists_turn_completion_le_length hm pick hpick hc hh
  rw [layerTurnDuration_eq hz hmin]
  by_contra! h
  have hd : d = 0 := by omega
  have hcount : watchedRemaining m pick r (k+0) = c.length := by
    simp only [Nat.add_zero,watchedRemaining,hc,Option.map_some,Option.getD_some]
    exact List.countP_eq_length.mpr (fun b hb => decide_eq_true (hh b hb))
  cases hseq : layerAlgorithm.distSeq m pick k with
  | mk t b =>
    have he : b = some c := (congrArg Prod.snd hseq).symm.trans hc
    subst b
    have H := distSeq_mem_at_start layerAlgorithm m pick hpick k hseq
    have hn := (valid_of_edgeReachable (perimeter_pos m)
      (explore_reachable layerAlgorithm m t)).nonempty c H
    exact hn (List.length_eq_zero_iff.mp (hcount.symm.trans (hd ▸ hz)))

/-- The layer containing a watched peeling index. After the last layer
of an absorbed watch, the height is extended by the peeling index so the
cemetery state can be sampled at every later height. -/
@[expose] noncomputable def layerWatchHeight (m : BMap)
    (pick : List (List m.Dart) → Option (List m.Dart)) (k : ℕ) : ℕ :=
  if h : ∃ r, k < layerWatchStart m pick (r+1) then Nat.find h else k

private theorem layerWatchHeight_le_index {m : BMap} (hm : HasFiniteApproximants m)
    (pick : List (List m.Dart) → Option (List m.Dart)) (hpick : ∀ l c, pick l = some c → c ∈ l)
    (k : ℕ) : layerWatchHeight m pick k ≤ k := by
  let M := layerWatchStart m pick
  have hz (r : ℕ) (h : (layerAlgorithm.distSeq m pick (M r)).2 = none) : M (r+1) = M r := by
    have H : watchedRemaining m pick r (M r + 0) = 0 := by simp [watchedRemaining,h]
    change M r + layerTurnDuration m pick r (M r) = M r
    rw [layerTurnDuration_eq H (by simp),Nat.add_zero]
  have hplateau (r : ℕ) (h : (layerAlgorithm.distSeq m pick (M r)).2 = none) :
      ∀ s ≥ r, M s = M r := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => rfl
    | succ i hir ih => exact (hz i (ih.symm ▸ h)).trans ih
  unfold layerWatchHeight
  split
  · rename_i h
    let r := Nat.find h
    have hr : k < M (r+1) := Nat.find_spec h
    have hmle : M r ≤ k := by
      cases hr' : r with
      | zero => simp [M,layerWatchStart]
      | succ t =>
        exact le_of_not_gt (Nat.find_min h (show t < r by omega))
    have hlive (s : ℕ) (hs : s ≤ r) : (layerAlgorithm.distSeq m pick (M s)).2 ≠ none := by
      intro hn
      have hh := hplateau s hn (r+1) (hs.trans (Nat.le_succ r))
      have hs' := layerWatchStart_monotone m pick hs
      exact (not_lt_of_ge (hh ▸ hs'.trans hmle)) hr
    have H (s : ℕ) (hs : s ≤ r) : s ≤ M s := by
      induction s with
      | zero => exact Nat.zero_le _
      | succ s ih =>
        have hs' := (Nat.le_succ s).trans hs
        have hprev := ih hs'
        cases hc : (layerAlgorithm.distSeq m pick (M s)).2 with
        | none => exact (hlive s hs' hc).elim
        | some c =>
          have hpos := layerTurnDuration_pos_of_live hm pick hpick s hc
          change 0 < layerTurnDuration m pick s (M s) at hpos
          change s+1 ≤ M s + layerTurnDuration m pick s (M s)
          omega
    exact (H r le_rfl).trans hmle
  · exact le_rfl

theorem layerWatchHeight_monotone {m : BMap} (hm : HasFiniteApproximants m)
    (pick : List (List m.Dart) → Option (List m.Dart)) (hpick : ∀ l c, pick l = some c → c ∈ l) :
    Monotone (layerWatchHeight m pick) := by
  intro i j hij
  let M := layerWatchStart m pick
  by_cases hj : ∃ r, j < M (r+1)
  · have hi : ∃ r, i < M (r+1) := ⟨_,hij.trans_lt (Nat.find_spec hj)⟩
    change (if h : ∃ r, i < M (r+1) then Nat.find h else i) ≤
      (if h : ∃ r, j < M (r+1) then Nat.find h else j)
    rw [dite_eq_left hi,dite_eq_left hj]
    exact Nat.find_min' hi (hij.trans_lt (Nat.find_spec hj))
  · change layerWatchHeight m pick i ≤ (if h : ∃ r, j < M (r+1) then Nat.find h else j)
    rw [dite_eq_right hj]
    exact (layerWatchHeight_le_index hm pick hpick i).trans hij

/-- At every live peeling index the height clock lies in its unique turn
interval. -/
theorem layerWatchHeight_live {m : BMap} (hm : HasFiniteApproximants m)
    (pick : List (List m.Dart) → Option (List m.Dart)) (hpick : ∀ l c, pick l = some c → c ∈ l)
    {k : ℕ} (hk : (layerAlgorithm.distSeq m pick k).2 ≠ none) :
    layerWatchStart m pick (layerWatchHeight m pick k) ≤ k ∧
      k < layerWatchStart m pick (layerWatchHeight m pick k + 1) := by
  let M := layerWatchStart m pick
  have hex : ∃ r, k < M (r+1) := by
    by_contra! h
    have H (s : ℕ) : s ≤ M s := by
      induction s with
      | zero => exact Nat.zero_le _
      | succ s ih =>
        have hs : M s ≤ k := by
          cases s with
          | zero => simp [M,layerWatchStart]
          | succ b => exact h b
        cases hc : (layerAlgorithm.distSeq m pick (M s)).2 with
        | none => exact (hk (P66.distSeq_none_of_le layerAlgorithm m pick hs hc)).elim
        | some c =>
          have hpos := layerTurnDuration_pos_of_live hm pick hpick s hc
          change 0 < layerTurnDuration m pick s (M s) at hpos
          change s+1 ≤ M s + layerTurnDuration m pick s (M s)
          omega
    exact (Nat.not_succ_le_self k) ((H (k+1)).trans (h k))
  change M (if h : ∃ r, k < M (r+1) then Nat.find h else k) ≤ k ∧
    k < M ((if h : ∃ r, k < M (r+1) then Nat.find h else k) + 1)
  rw [dite_eq_left hex]
  refine ⟨?_,Nat.find_spec hex⟩
  generalize he : Nat.find hex = r
  cases r with
  | zero => simp [M,layerWatchStart]
  | succ r =>
    exact le_of_not_gt (Nat.find_min hex (by omega))

theorem layerWatchHeight_ge_iff_of_live {m : BMap} (hm : HasFiniteApproximants m)
    (pick : List (List m.Dart) → Option (List m.Dart)) (hpick : ∀ l c, pick l = some c → c ∈ l)
    {k : ℕ} (hk : (layerAlgorithm.distSeq m pick k).2 ≠ none) (r : ℕ) :
    r ≤ layerWatchHeight m pick k ↔ layerWatchStart m pick r ≤ k := by
  have h := layerWatchHeight_live hm pick hpick hk
  have hmon := layerWatchStart_monotone m pick
  refine ⟨fun hr => (hmon hr).trans h.1,fun hr => ?_⟩
  by_contra! hlt
  exact (not_le_of_gt h.2) ((hmon hlt).trans hr)

/-- Inverse sampling of the peeling size by the actual layer clock is
exactly evaluation at the layer boundary, including the cemetery case. -/
theorem sampledPath_layerWatchHeight {m : BMap} (hm : HasFiniteApproximants m)
    (pick : List (List m.Dart) → Option (List m.Dart)) (hpick : ∀ l c, pick l = some c → c ∈ l)
    (u : ℕ → ℝ) (hu : ∀ i, (layerAlgorithm.distSeq m pick i).2 = none → u i = 0)
    (c t : ℝ≥0) :
    sampledPath c (layerWatchHeight m pick) u t = u (layerWatchStart m pick ⌊c*t⌋₊) := by
  let r := ⌊c*t⌋₊
  let k := layerWatchStart m pick r
  let h := layerWatchHeight m pick
  let A := layerAlgorithm
  change (if ∃ j, (r : ℝ≥0) ≤ (h j : ℝ≥0) then
    u (firstGE (fun j => (h j : ℝ≥0)) r) else 0) = u k
  by_cases hdead : (A.distSeq m pick k).2 = none
  · rw [hu k hdead]
    split
    · rename_i hex
      let i := firstGE (fun j => (h j : ℝ≥0)) r
      apply hu i
      by_contra hi
      have hir : r ≤ h i := by exact_mod_cast firstGE_spec hex
      have hki := (layerWatchHeight_ge_iff_of_live hm pick hpick hi r).mp hir
      exact hi (P66.distSeq_none_of_le A m pick hki hdead)
    · rfl
  · have hk : (r : ℝ≥0) ≤ (h k : ℝ≥0) := by
      exact_mod_cast (layerWatchHeight_ge_iff_of_live hm pick hpick hdead r).mpr le_rfl
    have hex : ∃ j, (r : ℝ≥0) ≤ (h j : ℝ≥0) := ⟨k,hk⟩
    rw [ite_eq_left hex]
    let i := firstGE (fun j => (h j : ℝ≥0)) r
    suffices i = k by rw [show firstGE (fun j => (h j : ℝ≥0)) r = k from this]
    have hik : i ≤ k := firstGE_le hex hk
    have hi : (A.distSeq m pick i).2 ≠ none :=
      fun h => hdead (P66.distSeq_none_of_le A m pick hik h)
    have hir : r ≤ h i := by exact_mod_cast firstGE_spec hex
    exact le_antisymm hik ((layerWatchHeight_ge_iff_of_live hm pick hpick hi r).mp hir)

end GrowthFragmentationMartingales.T68
