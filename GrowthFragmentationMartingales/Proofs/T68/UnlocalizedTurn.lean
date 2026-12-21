/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.LayerChoiceReplay
public import GrowthFragmentationMartingales.Proofs.T68.GlobalTurn

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.T68

/-- Until a turn completes, every watched peel consumes at least one
side at the starting height. There is no perimeter localization assumption.
If the watch dies, the remaining-side count becomes zero. -/
theorem watchedRemaining_succ_of_lower {m : BMap} (hm : HasFiniteApproximants m)
    (pick : List (List m.Dart) → Option (List m.Dart)) (hpick : ∀ l c, pick l = some c → c ∈ l)
    {r i : ℕ}
    (hlower : ∀ c, (layerAlgorithm.distSeq m pick i).2 = some c →
      ∀ a ∈ c, r ≤ boundarySideHeight m a) :
    (∀ c, (layerAlgorithm.distSeq m pick (i+1)).2 = some c →
      ∀ a ∈ c, r ≤ boundarySideHeight m a) ∧
    (0 < watchedRemaining m pick r i →
      watchedRemaining m pick r (i+1) < watchedRemaining m pick r i ∧
      (watchedRemaining m pick r (i+1) = 0 →
        ∀ c, (layerAlgorithm.distSeq m pick (i+1)).2 = some c →
          ∀ a ∈ c, boundarySideHeight m a = r+1)) := by
  let A := layerAlgorithm
  cases hs : A.distSeq m pick i with
  | mk t opt =>
    change layerAlgorithm.distSeq m pick i = (t,opt) at hs
    cases opt with
    | none =>
      have he : layerAlgorithm.distSeq m pick (i+1) = (t, none) := by
        rw [EdgePeelingAlgorithm.distSeq, hs, EdgePeelingAlgorithm.distStep.eq_def]
      simp [he, watchedRemaining, hs]
    | some c =>
      have hc := distSeq_mem_at_start A m pick hpick i hs
      let ex := exists_global_peel_on_hole hm hc
      let j := Nat.find ex
      obtain ⟨htj, d, hdc, hd⟩ := Nat.find_spec ex
      have hfirst (s : ℕ) (hts : t ≤ s) (hsj : s < j) (a : m.Dart) (ha : a ∈ c) :
          A.next m (A.explore m s) ≠ some a :=
        fun h => Nat.find_min ex hsj ⟨hts, a, ha, h⟩
      have hn := distSeq_succ_of_first A m pick hs htj hd hdc hfirst
      cases hchild : pick (peelHole (A.explore m j).faces d (after d c)) with
      | none =>
        rw [hchild] at hn
        change layerAlgorithm.distSeq m pick (i+1) = (j+1, none) at hn
        simp [watchedRemaining, hn]
      | some b =>
        let T : WatchedPeel A m pick i := ⟨t,j,c,d,b,hs,htj,hd,hdc,hfirst,hchild⟩
        have hstep : layerAlgorithm.distSeq m pick (i+1) = (j+1, some b) := T.succ_eq
        have hmin : ∀ a ∈ c, boundarySideHeight m d ≤ boundarySideHeight m a :=
          layerAlgorithm_next_min_height_of_approximants m hm j hd c (T.cycle_mem hpick)
        have hrd : r ≤ boundarySideHeight m d := hlower c (congrArg Prod.snd hs) d hdc
        refine ⟨?_, ?_⟩
        · intro z hz a ha
          rw [hstep] at hz
          have he : b = z := Option.some.inj hz
          subst z
          exact hrd.trans (T.layer_daughter_height_ge hm hpick ha)
        · intro hpos
          have hpos' : 0 < c.countP (fun a => decide (boundarySideHeight m a = r)) := by
            simpa only [watchedRemaining, hs, Option.map_some, Option.getD_some] using hpos
          obtain ⟨a, ha, har⟩ := List.countP_pos_iff.mp hpos'
          have hde : boundarySideHeight m d = r :=
            le_antisymm ((hmin a ha).trans (of_decide_eq_true har).le) hrd
          have H := T.layer_remaining_update hm hpick
          change (b.countP (fun a => decide (boundarySideHeight m a = boundarySideHeight m d)) : ℝ) =
            min (b.length : ℝ) (max 0 ((c.countP
              (fun a => decide (boundarySideHeight m a = boundarySideHeight m d)) : ℝ) -
              T.letter.consumption)) at H
          rw [hde] at H
          have hb := H.trans_le (min_le_right _ _)
          have h1 := OrientedStep.one_le_consumption T.letter
          have hc : (0 : ℝ) < c.countP (fun a => decide (boundarySideHeight m a = r)) := by
            exact_mod_cast hpos'
          have hlt : (b.countP (fun a => decide (boundarySideHeight m a = r)) : ℝ) <
              c.countP (fun a => decide (boundarySideHeight m a = r)) :=
            hb.trans_lt (max_lt hc (by linarith))
          refine ⟨?_, ?_⟩
          · have hlt' : b.countP (fun a => decide (boundarySideHeight m a = r)) <
                c.countP (fun a => decide (boundarySideHeight m a = r)) := by exact_mod_cast hlt
            simpa only [watchedRemaining, hs, hstep, Option.map_some, Option.getD_some] using hlt'
          intro hzero z hz a ha
          have hzcount : b.countP (fun a => decide (boundarySideHeight m a = r)) = 0 := by
            simpa only [watchedRemaining, hstep, Option.map_some, Option.getD_some] using hzero
          rw [hstep] at hz
          have he : b = z := Option.some.inj hz
          subst z
          have hu := T.layer_daughter_height_le_succ hm hpick ha
          have hl := T.layer_daughter_height_ge hm hpick ha
          rw [hde] at hu hl
          have hne : boundarySideHeight m a ≠ r := fun h =>
            (Nat.ne_of_gt (List.countP_pos_iff.mpr ⟨a, ha, decide_eq_true h⟩)) hzcount
          omega

/-- The first zero of the remaining-side count exists no later than
the starting number of sides, even if the perimeter leaves the window. -/
theorem exists_turn_completion_le_length {m : BMap} (hm : HasFiniteApproximants m)
    (pick : List (List m.Dart) → Option (List m.Dart)) (hpick : ∀ l c, pick l = some c → c ∈ l)
    {r k : ℕ} {c : List m.Dart}
    (hc : (layerAlgorithm.distSeq m pick k).2 = some c)
    (hh : ∀ a ∈ c, boundarySideHeight m a = r) :
    ∃ n ≤ c.length, watchedRemaining m pick r (k+n) = 0 ∧
      (∀ i < n, watchedRemaining m pick r (k+i) ≠ 0) ∧
      ∀ b, (layerAlgorithm.distSeq m pick (k+n)).2 = some b →
        ∀ a ∈ b, boundarySideHeight m a = r+1 := by
  let R (i : ℕ) := watchedRemaining m pick r (k+i)
  have hlo (i : ℕ) :
      ∀ b, (layerAlgorithm.distSeq m pick (k+i)).2 = some b →
        ∀ a ∈ b, r ≤ boundarySideHeight m a := by
    induction i with
    | zero =>
      intro b hb a ha
      have he := Option.some.inj (hc.symm.trans hb)
      exact (hh a (he.symm ▸ ha)).ge
    | succ i ih => exact (watchedRemaining_succ_of_lower hm pick hpick ih).1
  have hstart : R 0 = c.length := by
    change watchedRemaining m pick r k = _
    rw [watchedRemaining, hc]
    exact List.countP_eq_length.mpr (fun a ha => decide_eq_true (hh a ha))
  have hex : ∃ n ≤ c.length, R n = 0 := by
    by_contra hn
    have H (i : ℕ) (hi : i ≤ c.length) : R i + i ≤ c.length := by
      induction i with
      | zero => simp [hstart]
      | succ i ih =>
        have hpos : 0 < R i := Nat.pos_of_ne_zero (fun h => hn ⟨i, by omega, h⟩)
        have hlt : R (i+1) < R i :=
          ((watchedRemaining_succ_of_lower hm pick hpick (hlo i)).2 hpos).1
        have := ih (by omega)
        omega
    exact hn ⟨c.length, le_rfl, by have := H c.length le_rfl; omega⟩
  have he : ∃ n, R n = 0 := by obtain ⟨n, _, hn⟩ := hex; exact ⟨n, hn⟩
  let n := Nat.find he
  refine ⟨n, by obtain ⟨i, hi, hz⟩ := hex; exact (Nat.find_min' he hz).trans hi,
    Nat.find_spec he, fun i hi => Nat.find_min he hi, ?_⟩
  have hcpos : 0 < c.length := by
    let t := (layerAlgorithm.distSeq m pick k).1
    have ht : layerAlgorithm.distSeq m pick k = (t, some c) := Prod.ext rfl hc
    exact List.length_pos_iff.mpr ((valid_of_edgeReachable (perimeter_pos m)
      (explore_reachable layerAlgorithm m t)).nonempty c
        (distSeq_mem_at_start layerAlgorithm m pick hpick k ht))
  have hn : n ≠ 0 := by
    intro h
    have hz : R n = 0 := Nat.find_spec he
    rw [h, hstart] at hz
    exact hcpos.ne' hz
  let i := n-1
  have hi : i < n := by omega
  have hs : i+1 = n := by omega
  have hp : 0 < R i := Nat.pos_of_ne_zero (Nat.find_min he hi)
  have H := ((watchedRemaining_succ_of_lower hm pick hpick (hlo i)).2 hp).2
  rw [Nat.add_assoc, hs] at H
  exact H (Nat.find_spec he)

end GrowthFragmentationMartingales.T68
