/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.RankSwitchCut
public import GrowthFragmentationMartingales.Proofs.P41.DaughterWeights
public import GrowthFragmentationMartingales.Proofs.T42.SegmentKernel

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N21

open N6

/-- The selected daughter's birth mass is observable at the stopped history. -/
@[expose] noncomputable def switchBirthSize {x : ℝ} (α : ℝ) (hx : 0 < x)
    (H : ℝ≥0 × DLoc) : ℝ :=
  negJump (switchPrefix α hx H).1 (switchAge α x H)

theorem measurable_switchBirthSize {x : ℝ} (α : ℝ) (hx : 0 < x) :
    Measurable (switchBirthSize α hx) := by
  let V (H : ℝ≥0 × DLoc) := (switchPrefix α hx H, switchAge α x H)
  have hV : Measurable V := (measurable_switchPrefix α hx).prodMk (measurable_switchAge α x)
  have hval := DLoc.measurable_eval₂.comp hV
  have hleft := (BGW.StableTrees.measurable_leftLim_of_cadlag DLoc.measurable_eval₂
    fun f => f.2).comp hV
  exact (hleft.sub hval).ite ((measurableSet_lt measurable_const hval).inter
    (measurableSet_lt hval hleft)) measurable_const

theorem switchBirthSize_jumpCutHistory {α x : ℝ} (hx : 0 < x)
    (i : JumpCutIndex) (d : KilledDriver) (h : jumpCut i d.1.1 < d.2) :
    switchBirthSize α hx (jumpCutHistory i d.1) =
      negJump (motherPath α x d) (switchAge α x (jumpCutHistory i d.1)) := by
  have hp := switchPrefix_jumpCutHistory (α := α) hx i d h
  have hc := (switchPrefix α hx (jumpCutHistory i d.1)).2
  rw [hp] at hc
  rw [switchBirthSize, hp, negJump_stop hc, ite_eq_left le_rfl]

theorem switchBirthSize_eq_negJumpSize {α x : ℝ} (hx : 0 < x)
    (i : JumpCutIndex) (d : KilledDriver) (h : jumpCut i d.1.1 < d.2) {j : ℕ}
    (hj : negJumpTime (motherPath α x d) j = (switchAge α x (jumpCutHistory i d.1) : ℝ≥0∞)) :
    switchBirthSize α hx (jumpCutHistory i d.1) = negJumpSize (motherPath α x d) j := by
  obtain ⟨t, ht⟩ := negJumpTime_ne_top_iff.mp (hj.trans_ne ENNReal.coe_ne_top)
  have he : t = switchAge α x (jumpCutHistory i d.1) :=
    ENNReal.coe_inj.mp ((negJumpTime_of_rank ht).symm.trans hj)
  rw [switchBirthSize_jumpCutHistory hx i d h, negJumpSize_of_rank ht, he]

/-- The same power weight as the ranked daughter selection, evaluated on the
stopped history. -/
@[expose] noncomputable def switchBirthWeight {x : ℝ} (α q : ℝ) (hx : 0 < x)
    (H : ℝ≥0 × DLoc) : ℝ≥0∞ :=
  N20.birthWeight q (switchBirthSize α hx H)

theorem measurable_switchBirthWeight {x : ℝ} (α q : ℝ) (hx : 0 < x) :
    Measurable (switchBirthWeight α q hx) :=
  (N20.measurable_birthWeight q).comp (measurable_switchBirthSize α hx)

theorem switchBirthWeight_eq_daughterBirthWeight {α q x : ℝ} (hx : 0 < x)
    (i : JumpCutIndex) (d : KilledDriver) (h : jumpCut i d.1.1 < d.2) {j : ℕ}
    (hj : negJumpTime (motherPath α x d) j = (switchAge α x (jumpCutHistory i d.1) : ℝ≥0∞)) :
    switchBirthWeight α q hx (jumpCutHistory i d.1) = N20.daughterBirthWeight α q x d j :=
  congrArg (N20.birthWeight q) (switchBirthSize_eq_negJumpSize hx i d h hj)

/-- Segment from the stopped mother, with the tagged daughter's starting mass. -/
@[expose] noncomputable def switchBirthSegment {x : ℝ} (α : ℝ) (hx : 0 < x)
    (H : ℝ≥0 × DLoc) : TagSegment :=
  ((switchAge α x H, N4.preJumpPath (switchPrefix α hx H).1 (switchAge α x H)),
    switchBirthSize α hx H)

theorem measurable_switchBirthSegment {x : ℝ} (α : ℝ) (hx : 0 < x) :
    Measurable (switchBirthSegment α hx) := by
  have hs := measurable_switchAge α x
  have hpre : Measurable (fun H => N4.preJumpPath (switchPrefix α hx H).1 (switchAge α x H)) :=
    Measurable.of_eval fun t => ((DLoc.measurable_eval t).comp
      (measurable_switchPrefix α hx)).ite (measurableSet_lt measurable_const hs) measurable_const
  exact (hs.prodMk hpre).prodMk (measurable_switchBirthSize α hx)

theorem switchBirthSegment_eq_birthSegment {α x : ℝ} (hx : 0 < x)
    (i : JumpCutIndex) (d : KilledDriver) (h : jumpCut i d.1.1 < d.2) {j : ℕ}
    (hj : negJumpTime (motherPath α x d) j = (switchAge α x (jumpCutHistory i d.1) : ℝ≥0∞)) :
    switchBirthSegment α hx (jumpCutHistory i d.1) = birthSegment α x d j := by
  let H := jumpCutHistory i d.1
  let s := switchAge α x H
  have hs : (negJumpTime (motherPath α x d) j).toNNReal = s := by
    rw [hj, ENNReal.toNNReal_coe]
  have hp := switchPrefix_jumpCutHistory (α := α) hx i d h
  have hpre : N4.preJumpPath (switchPrefix α hx H).1 s = N4.preJumpPath (motherPath α x d) s := by
    funext t
    change (if t < s then (switchPrefix α hx H).1 t else 0) =
      (if t < s then motherPath α x d t else 0)
    by_cases ht : t < s
    · rw [ite_eq_left ht, ite_eq_left ht]
      exact (congrFun hp t).trans (congrArg (motherPath α x d) (min_eq_left ht.le))
    · rw [ite_eq_right ht, ite_eq_right ht]
  unfold switchBirthSegment birthSegment
  change ((s, N4.preJumpPath (switchPrefix α hx H).1 s), switchBirthSize α hx H) =
    (((negJumpTime (motherPath α x d) j).toNNReal, N4.preJumpPath (motherPath α x d)
      (negJumpTime (motherPath α x d) j).toNNReal), negJumpSize (motherPath α x d) j)
  rw [hs, hpre, switchBirthSize_eq_negJumpSize hx i d h hj]

end GrowthFragmentationMartingales.N21
