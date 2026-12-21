/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.LabelSwitchLaw

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

open N6

/-- At the chosen cut, the prefix index reproduces the frozen jump size and
population for every label in the current generation. -/
theorem prefixSidePopulation_eq_sideFamily {α x q : ℝ} (Y : DrivingArray)
    {ℓ : ℕ → ℕ} {n r : ℕ} (D₀ : DrivingArray) (i : JumpCutIndex) (hq : 0 ≤ q) :
    let ξ := fun v => (Y v).1.1
    let ζ := fun v => (Y v).2
    let u := leafAncestor ℓ n
    let z := initialSize α x ξ ζ u
    let d := Y u
    let H := jumpCutHistory i d.1
    let s := switchAge α z H
    let f := motherPath α z d
    let D (k : ℕ) (v : Ulam) := Y (v ++ k :: u)
    birthTime α x ξ ζ u ≠ ⊤ → negJumpTime f (ℓ n) = (s : ℝ≥0∞) →
    (hz : 0 < z) → jumpCut i d.1.1 < d.2 → jumpPowerSum f q ⊤ ≠ ⊤ →
    let before := (switchPrefix α hz H).1
    let U := originalSwitchTrees α hz D₀ i d D
    prefixLabelJumpSize s before r = labelJumpSize α x ξ ζ ℓ n r ∧
      prefixSidePopulation α s before r (sideRows (U.1, U.2.2)) = sideFamily α x ξ ζ ℓ n r := by
  classical
  let ξ := fun v => (Y v).1.1
  let ζ := fun v => (Y v).2
  let u := leafAncestor ℓ n
  let z := initialSize α x ξ ζ u
  let d := Y u
  let H := jumpCutHistory i d.1
  let s := switchAge α z H
  let f := motherPath α z d
  let D (k : ℕ) (v : Ulam) := Y (v ++ k :: u)
  dsimp only
  intro hb hs hz hl hf
  let before := (switchPrefix α hz H).1
  let after := motherPath α (switchMass z H) (jumpRestart i d)
  let V := selectSwitchRows D₀ s before after (negJumpTime f) D
  let U := originalSwitchTrees α hz D₀ i d D
  have hcell : cell α x ξ ζ u = f := by
    unfold f motherPath
    simpa only [List.nil_append, cell, ξ, ζ, z, d] using cell_subtree α x ξ ζ u []
  change prefixLabelJumpSize s before r = labelJumpSize α x ξ ζ ℓ n r ∧
    prefixSidePopulation α s before r (sideRows (U.1, U.2.2)) = sideFamily α x ξ ζ ℓ n r
  cases hj : labelDaughter α x ξ ζ ℓ n r with
  | none =>
    have hz' : prefixSideIndex s before r = 0 :=
      (prefixSideIndex_eq_zero_iff_labelDaughter_eq_none d i hz hq hl hcell hs hf).mpr hj
    constructor
    · rw [labelJumpSize, hj, prefixLabelJumpSize, hz']
    · rw [prefixSidePopulation, ite_eq_left hz']
      funext t
      rw [sideFamily, hj]
      rfl
  | some j =>
    obtain ⟨k, hk, ht, hm⟩ := prefixSideIndex_of_labelDaughter d i hz hq hl hcell hs hf hj
    change prefixSideIndex s before r = k + 1 at hk
    change negJumpTime before k = negJumpTime f j at ht
    have hz' : prefixLabelJumpSize s before r = labelJumpSize α x ξ ζ ℓ n r := by
      rw [prefixLabelJumpSize, hk]
      exact hm
    refine ⟨hz', ?_⟩
    rw [prefixSidePopulation, ite_eq_right (hk.trans_ne (Nat.succ_ne_zero k)), hz',
      prefixSideRow, hk]
    have hfin : negJumpTime before k ≠ ⊤ := (prefixSideIndex_eq_succ_iff.mp hk).1
    by_cases hcut : negJumpTime before k = (s : ℝ≥0∞)
    · have htag : j = ℓ n := rank_eq_of_time_eq (ht.symm.trans_ne hfin)
        (ht.symm.trans (hcut.trans hs.symm))
      have hside := sideFamily_eq_switchTrees_restart Y D₀ i hq (hj.trans (congrArg some htag))
        hb hs hz hl hf
      have hmass : labelJumpSize α x ξ ζ ℓ n r = switchMass z H := by
        rw [← hz', prefixLabelJumpSize, hk]
        change prefixSideSize s before k = _
        rw [prefixSideSize, ite_eq_left hcut]
        exact switchPrefix_apply_switchAge hz H
      change arrayPop α (labelJumpSize α x ξ ζ ℓ n r)
          (sideRows (U.1, U.2.2) (if negJumpTime before k = (s : ℝ≥0∞) then 0 else k + 1)) = _
      rw [ite_eq_left hcut, hmass]
      exact hside.symm
    · have hlt : negJumpTime before k < (s : ℝ≥0∞) :=
        lt_of_le_of_ne (negJumpTime_switchPrefix_le hz H hfin) hcut
      have htag : j ≠ ℓ n := fun he => hcut (ht.trans (he ▸ hs))
      have hb' : birthTime α x ξ ζ (j :: u) ≠ ⊤ := by
        change birthTime α x ξ ζ u + negJumpTime (cell α x ξ ζ u) j ≠ ⊤
        rw [hcell, ENNReal.add_ne_top]
        exact ⟨hb, ht.symm.trans_ne hfin⟩
      change arrayPop α (labelJumpSize α x ξ ζ ℓ n r)
          (sideRows (U.1, U.2.2) (if negJumpTime before k = (s : ℝ≥0∞) then 0 else k + 1)) = _
      rw [ite_eq_right hcut]
      have hrow : sideRows (U.1, U.2.2) (k + 1) = D j :=
        selectSwitchRows_early D₀ D f before after hlt ht.symm
      rw [hrow]
      exact (sideFamily_eq_pop_of_nonswitch hj htag hb').symm

end GrowthFragmentationMartingales.N21
