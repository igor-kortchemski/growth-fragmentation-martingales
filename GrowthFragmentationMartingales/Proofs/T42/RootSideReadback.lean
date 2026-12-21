/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.LabelReadback
public import GrowthFragmentationMartingales.Proofs.T42.TreeSampling

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

open N6

/-- Only the tagged slot can read the original row of the chosen daughter. -/
theorem selectSwitchRows_eq_of_agree_off_tag {A : Type*} (D₀ : A)
    {s : ℝ≥0} {before after : Path} {time : ℕ → ℝ≥0∞}
    {j : ℕ} (ht : time j = (s : ℝ≥0∞))
    {D D' : ℕ → A} (hD : ∀ k, k ≠ j → D k = D' k)
    {slot : SwitchSlot} (hslot : slot ≠ .tagged) :
    selectSwitchRows D₀ s before after time D slot =
      selectSwitchRows D₀ s before after time D' slot := by
  classical
  unfold selectSwitchRows maskSwitchRows
  split_ifs with hs
  swap
  · rfl
  have ha := alignedRank_spec hs.2
  apply hD
  intro he
  rw [he, ht] at ha
  cases slot with
  | tagged => exact hslot rfl
  | early k =>
    simp only [switchTarget] at ha
    split_ifs at ha with hk
    · exact (ne_of_lt hk) ha.symm
    · exact hs.1 (by simp [switchTarget, hk])
  | late k =>
    have hp : 0 < negJumpTime after k := by
      by_cases hk : negJumpTime after k = ⊤
      · simp [hk]
      · obtain ⟨t, hrank⟩ := negJumpTime_ne_top_iff.mp hk
        rw [negJumpTime_of_rank hrank]
        apply ENNReal.coe_pos.mpr
        apply pos_of_ne_zero
        rintro rfl
        have h := hrank.1
        rw [negJump_zero] at h
        exact (lt_irrefl _ h)
    change (s : ℝ≥0∞) = (s : ℝ≥0∞) + negJumpTime after k at ha
    exact (ne_of_lt (ENNReal.lt_add_right ENNReal.coe_ne_top hp.ne')) ha

/-- Reading the first labels at the stopped prefix is invariant under
replacement of the selected daughter's samples and of the future tag. -/
theorem rootSide_eq_of_agree_off_tag {α x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    (D₀ : DrivingArray) (i : JumpCutIndex) {Y Y' : DrivingArray} {j : ℕ}
    (hroot : Y [] = Y' []) (hrows : ∀ k, k ≠ j → ∀ u, Y (u ++ [k]) = Y' (u ++ [k]))
    (ht : negJumpTime (motherPath α x (Y [])) j =
      (switchAge α x (jumpCutHistory i (Y []).1) : ℝ≥0∞))
    (hl : jumpCut i (Y []).1.1 < (Y []).2)
    (hf : jumpPowerSum (motherPath α x (Y [])) q ⊤ ≠ ⊤) (ℓ ℓ' : ℕ → ℕ) (r : ℕ) :
    (sideFamily α x (fun u => (Y u).1.1) (fun u => (Y u).2) (prependTag j ℓ) 0 r,
      labelJumpSize α x (fun u => (Y u).1.1) (fun u => (Y u).2) (prependTag j ℓ) 0 r) =
    (sideFamily α x (fun u => (Y' u).1.1) (fun u => (Y' u).2) (prependTag j ℓ') 0 r,
      labelJumpSize α x (fun u => (Y' u).1.1) (fun u => (Y' u).2) (prependTag j ℓ') 0 r) := by
  let d := Y []
  let H := jumpCutHistory i d.1
  let before := (switchPrefix α hx H).1
  let s := switchAge α x H
  let R := jumpRestart i d
  let after := motherPath α (switchMass x H) R
  let time := negJumpTime (motherPath α x d)
  let A (k : ℕ) (u : Ulam) := Y (u ++ [k])
  let A' (k : ℕ) (u : Ulam) := Y' (u ++ [k])
  let V := selectSwitchRows D₀ s before after time A
  let V' := selectSwitchRows D₀ s before after time A'
  have he (k : SwitchSlot) (hk : k ≠ .tagged) : V k = V' k :=
    selectSwitchRows_eq_of_agree_off_tag D₀ ht (fun k hk => funext (hrows k hk)) hk
  have hLate : (fun k => V (.late k)) = fun k => V' (.late k) :=
    funext fun k => he (.late k) (by intro h; cases h)
  have hEarly : (fun k => V (.early k)) = fun k => V' (.early k) :=
    funext fun k => he (.early k) (by intro h; cases h)
  have hSide : sideRows ((switchTrees R V).1, (switchTrees R V).2.2) =
      sideRows ((switchTrees R V').1, (switchTrees R V').2.2) := by
    change sideRows (assembleDrivers R (fun k => V (.late k)), fun k => V (.early k)) =
      sideRows (assembleDrivers R (fun k => V' (.late k)), fun k => V' (.early k))
    rw [hLate, hEarly]
  have h := prefixSidePopulation_eq_sideFamily Y (ℓ := prependTag j ℓ) (n := 0) (r := r)
    D₀ i hq ENNReal.zero_ne_top ht hx hl hf
  have h' := prefixSidePopulation_eq_sideFamily Y' (ℓ := prependTag j ℓ') (n := 0) (r := r)
    D₀ i hq ENNReal.zero_ne_top (hroot ▸ ht) hx (hroot ▸ hl) (hroot ▸ hf)
  dsimp only [leafAncestor_zero, initialSize, prependTag] at h h'
  rw [← hroot] at h'
  exact Prod.ext (h.2.symm.trans ((congrArg (prefixSidePopulation α s before r) hSide).trans h'.2))
    (h.1.symm.trans h'.1)

end GrowthFragmentationMartingales.N21
