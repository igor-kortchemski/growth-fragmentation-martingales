/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.SwitchHistory

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N21

open N6

/-- Slot membership read from the stopped mother and her restart. -/
@[expose] def switchActive (s : ℝ≥0) (before after : Path) : SwitchSlot → Prop
  | .tagged => ∃ k, negJumpTime before k = (s : ℝ≥0∞)
  | .early k => negJumpTime before k < (s : ℝ≥0∞)
  | .late k => negJumpTime after k ≠ ⊤

/-- Earlier births and the tagged birth have the same age and size in the
physical prefix, with their new ranks determined by that prefix. -/
theorem exists_equiv_switchPrefix {α x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    (i : JumpCutIndex) (d : KilledDriver) (h : jumpCut i d.1.1 < d.2)
    (hf : jumpPowerSum (motherPath α x d) q ⊤ ≠ ⊤) :
    let H := jumpCutHistory i d.1
    let s := switchAge α x H
    let f := motherPath α x d
    let before := (switchPrefix α hx H).1
    ∃ e : {j : ℕ // negJumpTime before j ≠ ⊤} ≃ {j : ℕ // negJumpTime f j ≤ (s : ℝ≥0∞)},
      ∀ j, negJumpTime f (e j) = negJumpTime before j ∧ negJumpSize f (e j) = negJumpSize before j := by
  let H := jumpCutHistory i d.1
  let s := switchAge α x H
  let f := motherPath α x d
  let before := (switchPrefix α hx H).1
  have hh := switchPrefix_jumpCutHistory (α := α) hx i d h
  change before = fun t => f (min t s) at hh
  change ∃ e : {j : ℕ // negJumpTime before j ≠ ⊤} ≃
      {j : ℕ // negJumpTime f j ≤ (s : ℝ≥0∞)},
      ∀ j, negJumpTime f (e j) = negJumpTime before j ∧ negJumpSize f (e j) = negJumpSize before j
  rw [hh]
  exact exists_equiv_prefix_ranks hq hf (hh ▸ (switchPrefix α hx H).2)

/-- A realized switch slot is detectable from the two pieces alone. -/
theorem switchSelected_iff_active {α x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    (i : JumpCutIndex) (d : KilledDriver) (h : jumpCut i d.1.1 < d.2)
    (hf : jumpPowerSum (motherPath α x d) q ⊤ ≠ ⊤) (k : SwitchSlot) :
    let H := jumpCutHistory i d.1
    let s := switchAge α x H
    let before := (switchPrefix α hx H).1
    let after := motherPath α (switchMass x H) (jumpRestart i d)
    switchSelected s before after (negJumpTime (motherPath α x d)) k ↔
      switchActive s before after k := by
  let H := jumpCutHistory i d.1
  let s := switchAge α x H
  let f := motherPath α x d
  let before := (switchPrefix α hx H).1
  let after := motherPath α (switchMass x H) (jumpRestart i d)
  have hmass : f s = switchMass x H := motherPath_switchAge hx i d h
  have hlive : 0 < f s := by
    rw [hmass, switchMass]
    exact mul_pos hx (Real.exp_pos _)
  have hafter : restartedMother α x s d = after := by
    unfold restartedMother
    change motherPath α (f s) (motherRestartDriver α x (switchAge α x (jumpCutHistory i d.1)) d) = _
    rw [motherRestartDriver_eq_jumpRestart hx, hmass]
  obtain ⟨e, he⟩ := exists_equiv_switchPrefix (α := α) hx hq i d h hf
  change switchSelected s before after (negJumpTime f) k ↔ switchActive s before after k
  cases k with
  | tagged =>
    change ((s : ℝ≥0∞) ≠ ⊤ ∧ ∃ k, negJumpTime f k = (s : ℝ≥0∞)) ↔
      ∃ k, negJumpTime before k = (s : ℝ≥0∞)
    constructor
    · rintro ⟨_, k, hk⟩
      let v : {k : ℕ // negJumpTime f k ≤ (s : ℝ≥0∞)} := ⟨k, hk.le⟩
      have hh := (he (e.symm v)).1
      rw [e.apply_symm_apply] at hh
      exact ⟨e.symm v, hh.symm.trans hk⟩
    · rintro ⟨k, hk⟩
      let v : {k : ℕ // negJumpTime before k ≠ ⊤} := ⟨k, hk.trans_ne ENNReal.coe_ne_top⟩
      exact ⟨ENNReal.coe_ne_top, e v, (he v).1.trans hk⟩
  | early k =>
    let b := negJumpTime before k
    change ((if b < (s : ℝ≥0∞) then b else ⊤) ≠ ⊤ ∧
      ∃ k, negJumpTime f k = (if b < (s : ℝ≥0∞) then b else ⊤)) ↔ b < (s : ℝ≥0∞)
    by_cases hk : b < (s : ℝ≥0∞)
    · rw [ite_eq_left hk]
      exact ⟨fun _ => hk, fun _ => ⟨ne_top_of_lt hk, e ⟨k, ne_top_of_lt hk⟩, (he ⟨k, ne_top_of_lt hk⟩).1⟩⟩
    · simp [hk]
  | late k =>
    change (((s : ℝ≥0∞) + negJumpTime after k) ≠ ⊤ ∧
      ∃ j, negJumpTime f j = (s : ℝ≥0∞) + negJumpTime after k) ↔ negJumpTime after k ≠ ⊤
    rw [ENNReal.add_ne_top]
    refine ⟨fun h => h.1.2, fun hk => ⟨⟨ENNReal.coe_ne_top, hk⟩, ?_⟩⟩
    have hj : negJumpTime (restartedMother α x s d) k ≠ ⊤ := hafter.symm ▸ hk
    have hsel := (futureRank_selected_of_realized hx hq d hlive hf hj).1
    exact ⟨futureRank α x s d k, (futureRank_spec hsel).trans
      (congrArg (fun g : Path => (s : ℝ≥0∞) + negJumpTime g k) hafter)⟩

end GrowthFragmentationMartingales.N21
