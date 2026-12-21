/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.SwitchPopulation

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

open N6

/-- At the tagged birth the selected fresh slot is exactly the original
tagged subtree row. -/
theorem selectSwitchRows_tagged {E : Type*} (e : E) (D : ℕ → E)
    (f before after : Path) {s : ℝ≥0} {j : ℕ} (hj : negJumpTime f j = (s : ℝ≥0∞)) :
    selectSwitchRows e s before after (negJumpTime f) D .tagged = D j := by
  have hsel : switchSelected s before after (negJumpTime f) .tagged :=
    ⟨ENNReal.coe_ne_top, j, hj⟩
  have h : alignedRank (negJumpTime f) (s : ℝ≥0∞) = j := by
    have hh := alignedRank_spec ⟨j, hj⟩
    exact rank_eq_of_time_eq (hh.trans_ne ENNReal.coe_ne_top) (hh.trans hj.symm)
  unfold selectSwitchRows maskSwitchRows
  rw [ite_eq_left hsel]
  exact congrArg D h

/-- Strictly earlier prefix births select the corresponding original daughter
subtree. -/
theorem selectSwitchRows_early {E : Type*} (e : E) (D : ℕ → E)
    (f before after : Path) {s : ℝ≥0} {j k : ℕ}
    (hk : negJumpTime before k < (s : ℝ≥0∞)) (hj : negJumpTime f j = negJumpTime before k) :
    selectSwitchRows e s before after (negJumpTime f) D (.early k) = D j := by
  have ht : switchTarget s before after (.early k) = negJumpTime before k := by
    change (if negJumpTime before k < (s : ℝ≥0∞) then negJumpTime before k else ⊤) = _
    rw [ite_eq_left hk]
  have hsel : switchSelected s before after (negJumpTime f) (.early k) :=
    ⟨ht.trans_ne (ne_top_of_lt hk), j, hj.trans ht.symm⟩
  have he := alignedRank_spec hsel.2
  have h : alignedRank (negJumpTime f) (switchTarget s before after (.early k)) = j :=
    rank_eq_of_time_eq (he.trans_ne hsel.1) (he.trans (ht.trans hj.symm))
  unfold selectSwitchRows maskSwitchRows
  rw [ite_eq_left hsel]
  exact congrArg D h

/-- At a realized late rank the switch row is the original daughter row
reindexed for the restarted mother. -/
theorem selectSwitchRows_late {E : Type*} (e : E) (D : ℕ → E)
    {α x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q) {s : ℝ≥0}
    (d : KilledDriver) (before : Path) (hl : 0 < motherPath α x d s)
    (hf : jumpPowerSum (motherPath α x d) q ⊤ ≠ ⊤) {j : ℕ}
    (hj : negJumpTime (restartedMother α x s d) j ≠ ⊤) :
    selectSwitchRows e s before (restartedMother α x s d) (negJumpTime (motherPath α x d)) D
        (.late j) = D (futureRank α x s d j) := by
  have hsel := (futureRank_selected_of_realized hx hq d hl hf hj).1
  have htarget : negJumpTime (motherPath α x d) (futureRank α x s d j) =
      switchTarget s before (restartedMother α x s d) (.late j) := futureRank_spec hsel
  have hh : switchSelected s before (restartedMother α x s d) (negJumpTime (motherPath α x d))
      (.late j) := ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, hj⟩, _, htarget⟩
  unfold selectSwitchRows maskSwitchRows
  rw [ite_eq_left hh]
  exact congrArg D (rank_eq_of_time_eq ((alignedRank_spec hh.2).trans_ne hh.1)
    ((alignedRank_spec hh.2).trans htarget.symm))

/-- Reading back the assembled mother in the switch test gives the frozen
P7 side family at the switch label. -/
theorem sideFamily_eq_switchTrees_restart {α x q : ℝ} (Y : DrivingArray)
    {ℓ : ℕ → ℕ} {n j : ℕ} (D₀ : DrivingArray) (i : JumpCutIndex) (hq : 0 ≤ q) :
    let ξ := fun v => (Y v).1.1
    let ζ := fun v => (Y v).2
    let u := leafAncestor ℓ n
    let z := initialSize α x ξ ζ u
    let d := Y u
    let H := jumpCutHistory i d.1
    let s := switchAge α z H
    let R := jumpRestart i d
    let f := motherPath α z d
    let after := motherPath α (switchMass z H) R
    let D (k : ℕ) (v : Ulam) := Y (v ++ k :: u)
    labelDaughter α x ξ ζ ℓ n j = some (ℓ n) →
    birthTime α x ξ ζ u ≠ ⊤ → negJumpTime f (ℓ n) = (s : ℝ≥0∞) →
    (hz : 0 < z) → jumpCut i d.1.1 < d.2 → jumpPowerSum f q ⊤ ≠ ⊤ →
    sideFamily α x ξ ζ ℓ n j =
      arrayPop α (switchMass z H) (switchTrees R
        (selectSwitchRows D₀ s (switchPrefix α hz H).1 after (negJumpTime f) D)).1 := by
  let ξ := fun v => (Y v).1.1
  let ζ := fun v => (Y v).2
  let u := leafAncestor ℓ n
  let z := initialSize α x ξ ζ u
  let d := Y u
  let H := jumpCutHistory i d.1
  let s := switchAge α z H
  let R := jumpRestart i d
  let f := motherPath α z d
  let after := motherPath α (switchMass z H) R
  let D (k : ℕ) (v : Ulam) := Y (v ++ k :: u)
  dsimp only
  intro hj hb hs hz hl hf
  have hm : f s = switchMass z H := motherPath_switchAge hz i d hl
  have hpos : 0 < f s := by
    rw [hm, switchMass]
    exact mul_pos hz (Real.exp_pos _)
  have he := sideFamily_eq_pop_of_switch Y hq hj hb (hs.trans_ne ENNReal.coe_ne_top) hz
  change negJumpTime f (ℓ n) = (s : ℝ≥0∞) at hs
  have ht : (negJumpTime f (ℓ n)).toNNReal = s := by rw [hs, ENNReal.toNNReal_coe]
  have hcell : cell α x ξ ζ u = f := by
    unfold f motherPath
    simpa only [List.nil_append, cell, ξ, ζ, z, d] using cell_subtree α x ξ ζ u []
  have hsize : labelJumpSize α x ξ ζ ℓ n j = f s := by
    change labelDaughter α x ξ ζ ℓ n j = some (ℓ n) at hj
    rw [labelJumpSize, hj]
    change (if ℓ n = ℓ n then cell α x ξ ζ u (negJumpTime (cell α x ξ ζ u) (ℓ n)).toNNReal
      else _) = _
    rw [ite_eq_left rfl, hcell, ht]
  have hR : motherRestartDriver α z s d = R := motherRestartDriver_eq_jumpRestart hz i d
  have hafter : restartedMother α z s d = after := by
    unfold restartedMother
    change motherPath α (f s) (motherRestartDriver α z s d) = _
    rw [hm, hR]
  change sideFamily α x ξ ζ ℓ n j = arrayPop α (switchMass z H)
    (switchTrees R (selectSwitchRows D₀ s (switchPrefix α hz H).1 after (negJumpTime f) D)).1
  have hpos' : 0 < f (negJumpTime f (ℓ n)).toNNReal := ht.symm ▸ hpos
  have hpop := he hpos' hf
  change sideFamily α x ξ ζ ℓ n j = arrayPop α (labelJumpSize α x ξ ζ ℓ n j)
    (assembleDrivers (motherRestartDriver α z (negJumpTime f (ℓ n)).toNNReal d)
      (fun k => D (futureRank α z (negJumpTime f (ℓ n)).toNNReal d k))) at hpop
  rw [hpop, ht, hR, hsize, hm, switchTrees]
  apply arrayPop_assembleDrivers_congr
  intro k hk
  have hk' : negJumpTime (restartedMother α z s d) k ≠ ⊤ := by
    rw [hafter]
    exact hk
  rw [← hafter]
  exact (selectSwitchRows_late D₀ D hz hq d _ hpos hf hk').symm

end GrowthFragmentationMartingales.N21
