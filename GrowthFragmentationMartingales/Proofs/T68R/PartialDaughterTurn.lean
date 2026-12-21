/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.GlobalBirth
public import GrowthFragmentationMartingales.Proofs.T68.UnlocalizedTurn

public section

open PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.T68R

open T68

/-- A watch starting from a mixed frontier reaches a uniform layer
within the number of its sides at the lower height. -/
theorem exists_partial_turn_completion {m : BMap} (hm : HasFiniteApproximants m)
    (pick : List (List m.Dart) → Option (List m.Dart))
    (hpick : ∀ l c, pick l = some c → c ∈ l)
    {r k : ℕ} {c : List m.Dart} (hc : (layerAlgorithm.distSeq m pick k).2 = some c)
    (hh : ∀ a ∈ c, r ≤ boundarySideHeight m a ∧ boundarySideHeight m a ≤ r + 1) :
    ∃ n ≤ c.countP (fun a => decide (boundarySideHeight m a = r)),
      watchedRemaining m pick r (k + n) = 0 ∧
      (∀ i < n, watchedRemaining m pick r (k + i) ≠ 0) ∧
      ∀ b, (layerAlgorithm.distSeq m pick (k + n)).2 = some b →
        ∀ a ∈ b, boundarySideHeight m a = r + 1 := by
  let R (i : ℕ) := watchedRemaining m pick r (k + i)
  have hlo (i : ℕ) :
      ∀ b, (layerAlgorithm.distSeq m pick (k + i)).2 = some b →
        ∀ a ∈ b, r ≤ boundarySideHeight m a := by
    induction i with
    | zero =>
      intro b hb a ha
      have he := Option.some.inj (hc.symm.trans hb)
      exact (hh a (he.symm ▸ ha)).1
    | succ i ih => exact (watchedRemaining_succ_of_lower hm pick hpick ih).1
  have hstart : R 0 = c.countP (fun a => decide (boundarySideHeight m a = r)) := by
    change watchedRemaining m pick r k = _
    rw [watchedRemaining, hc]
    rfl
  have hex : ∃ n ≤ R 0, R n = 0 := by
    by_contra hn
    have H (i : ℕ) (hi : i ≤ R 0) : R i + i ≤ R 0 := by
      induction i with
      | zero => simp
      | succ i ih =>
        have hpos : 0 < R i := Nat.pos_of_ne_zero (fun h => hn ⟨i, by omega, h⟩)
        have hlt : R (i + 1) < R i :=
          ((watchedRemaining_succ_of_lower hm pick hpick (hlo i)).2 hpos).1
        have := ih (by omega)
        omega
    exact hn ⟨R 0, le_rfl, by have := H (R 0) le_rfl; omega⟩
  have he : ∃ n, R n = 0 := by obtain ⟨n, _, hn⟩ := hex; exact ⟨n, hn⟩
  let n := Nat.find he
  refine ⟨n, ?_, Nat.find_spec he, fun i hi => Nat.find_min he hi, ?_⟩
  · rw [← hstart]
    obtain ⟨i, hi, hz⟩ := hex
    exact (Nat.find_min' he hz).trans hi
  by_cases hn : n = 0
  · intro b hb a ha
    rw [hn, Nat.add_zero, hc] at hb
    have heq : c = b := Option.some.inj hb
    subst b
    have hc0 : c.countP (fun a => decide (boundarySideHeight m a = r)) = 0 := by
      have hz : R n = 0 := Nat.find_spec he
      rwa [hn, hstart] at hz
    have hne : boundarySideHeight m a ≠ r := fun h =>
      (Nat.ne_of_gt (List.countP_pos_iff.mpr ⟨a, ha, decide_eq_true h⟩)) hc0
    obtain ⟨hl, hu⟩ := hh a ha
    omega
  · let i := n - 1
    have hi : i < n := by omega
    have hs : i + 1 = n := by omega
    have hp : 0 < R i := Nat.pos_of_ne_zero (Nat.find_min he hi)
    have H := ((watchedRemaining_succ_of_lower hm pick hpick (hlo i)).2 hp).2
    rw [Nat.add_assoc, hs] at H
    exact H (Nat.find_spec he)

/-- A live watch through a peel enters a uniform layer after at most
one partial turn, measured from the actual peel height. -/
theorem watchedPeel_exists_partial_turn {m : BMap} (hm : HasFiniteApproximants m)
    {pick : List (List m.Dart) → Option (List m.Dart)}
    (hpick : ∀ l c, pick l = some c → c ∈ l)
    {i : ℕ} (W : WatchedPeel layerAlgorithm m pick i) :
    let r := boundarySideHeight m W.dart
    ∃ n ≤ W.daughter.countP (fun a => decide (boundarySideHeight m a = r)),
      watchedRemaining m pick r (i + 1 + n) = 0 ∧
      (∀ j < n, watchedRemaining m pick r (i + 1 + j) ≠ 0) ∧
      ∀ b, (layerAlgorithm.distSeq m pick (i + 1 + n)).2 = some b →
        ∀ a ∈ b, boundarySideHeight m a = r + 1 := by
  exact exists_partial_turn_completion hm pick hpick (congrArg Prod.snd W.succ_eq)
    (fun _ ha => ⟨W.layer_daughter_height_ge hm hpick ha, W.layer_daughter_height_le_succ hm hpick ha⟩)

end GrowthFragmentationMartingales.T68R
