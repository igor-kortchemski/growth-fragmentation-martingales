/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.RestartLaw
public import GrowthFragmentationMartingales.Proofs.T42.SwitchRows

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)
open PlanarMapsGrowthFragmentations (clock lifetime)
open PlanarMapsGrowthFragmentations.CellMeasurable (measurable_clock)
open PlanarMapsGrowthFragmentations.LampertiPath

namespace GrowthFragmentationMartingales.N21

open N5 N6

/-- The measured physical switch age and post-switch mass from the stopped
driver. -/
@[expose] noncomputable def switchAge (α x : ℝ) (H : ℝ≥0 × DLoc) : ℝ≥0 :=
  eventTime α x H.2.1 H.1

theorem measurable_switchAge (α x : ℝ) : Measurable (switchAge α x) :=
  (((measurable_clock (fun f : DLoc => f.2) DLoc.measurable_eval (-α)).comp
    (measurable_snd.prodMk measurable_fst)).ennreal_toNNReal).div_const _

@[expose] noncomputable def switchMass (x : ℝ) (H : ℝ≥0 × DLoc) : ℝ :=
  x * Real.exp (H.2.1 H.1)

theorem measurable_switchMass (x : ℝ) : Measurable (switchMass x) :=
  (DLoc.measurable_eval₂.comp (measurable_snd.prodMk measurable_fst)).exp.const_mul x

/-- Physical mother path stopped just after the switch. -/
@[expose] noncomputable def switchPrefix (α : ℝ) {x : ℝ} (hx : 0 < x)
    (H : ℝ≥0 × DLoc) : DLoc :=
  ⟨fun t => cellProcess α x H.2.1 ⊤ (min t (switchAge α x H)),
    isCadlag_cellProcess_stop H.2.2 hx (by
      rw [switchAge, cellProcess_eventTime H.2.2 hx ENNReal.coe_lt_top]
      exact mul_pos hx (Real.exp_pos _))⟩

theorem measurable_switchPrefix (α : ℝ) {x : ℝ} (hx : 0 < x) :
    Measurable (switchPrefix α hx) :=
  measurable_dloc_of_eval fun _t =>
    measurable_cellProcess_eval measurable_const measurable_snd measurable_const
      (measurable_const.min (measurable_switchAge α x)) α

theorem switchAge_jumpCutHistory (α x : ℝ) (i : JumpCutIndex) (f : DLoc) :
    switchAge α x (jumpCutHistory i f) = eventTime α x f.1 (jumpCut i f.1).toNNReal := by
  simp only [switchAge, jumpCutHistory, eventTime, clock_driverPrefix f le_rfl]

theorem switchMass_jumpCutHistory (x : ℝ) (i : JumpCutIndex) (f : DLoc) :
    switchMass x (jumpCutHistory i f) = x * Real.exp (f.1 (jumpCut i f.1).toNNReal) := by
  change x * Real.exp (f.1 (min (jumpCut i f.1).toNNReal (jumpCut i f.1).toNNReal)) = _
  rw [min_self]

theorem switchPrefix_jumpCutHistory {α x : ℝ} (hx : 0 < x) (i : JumpCutIndex)
    (d : KilledDriver) (h : jumpCut i d.1.1 < d.2) :
    (switchPrefix α hx (jumpCutHistory i d.1)).1 =
      fun t => motherPath α x d (min t (switchAge α x (jumpCutHistory i d.1))) := by
  let a := (jumpCut i d.1.1).toNNReal
  let s := eventTime α x d.1.1 a
  have ha : (a : ℝ≥0∞) < d.2 := by rw [ENNReal.coe_toNNReal (ne_top_of_lt h)]
                                   exact h
  have he : eventTime α x (driverPrefix a d.1).1 a = s := by
    rw [eventTime, clock_driverPrefix d.1 le_rfl]
    rfl
  funext t
  change cellProcess α x (driverPrefix a d.1).1 ⊤
    (min t (switchAge α x (jumpCutHistory i d.1))) =
      cellProcess α x d.1.1 d.2 (min t (switchAge α x (jumpCutHistory i d.1)))
  rw [switchAge_jumpCutHistory]
  change cellProcess α x (driverPrefix a d.1).1 ⊤ (min t s) = cellProcess α x d.1.1 d.2 (min t s)
  rcases lt_or_ge t s with hlt | hge
  · rw [min_eq_left hlt.le]
    apply (cellProcess_eq_prefix hx d.1 ?_ ha).symm
    rw [← clockScale_eventTime d.1.2 hx]
    exact ENNReal.coe_lt_coe.mpr (mul_lt_mul_of_pos_left hlt (clockScale_pos hx))
  · rw [min_eq_right hge, ← he, cellProcess_eventTime (driverPrefix a d.1).2 hx ENNReal.coe_lt_top,
      he, cellProcess_eventTime d.1.2 hx ha]
    change x * Real.exp (d.1.1 (min a a)) = _
    rw [min_self]

/-- At a living driver cut the physical restart uses the same centered
driver and residual lifetime as the jump-time restart. -/
theorem motherRestartDriver_eq_jumpRestart {α x : ℝ} (hx : 0 < x) (i : JumpCutIndex)
    (d : KilledDriver) :
    motherRestartDriver α x (switchAge α x (jumpCutHistory i d.1)) d = jumpRestart i d := by
  rw [switchAge_jumpCutHistory]
  let a := (jumpCut i d.1.1).toNNReal
  have hc := clockScale_eventTime (α := α) d.1.2 hx a
  have hlt : ((clockScale α x * eventTime α x d.1.1 a : ℝ≥0) : ℝ≥0∞) < lifetime (-α) d.1.1 :=
    hc ▸ clock_lt_lifetime d.1.2 a
  have he := congrArg ENNReal.toNNReal hc
  rw [ENNReal.toNNReal_coe] at he
  unfold motherRestartDriver jumpRestart clockCut
  rw [ite_eq_left hlt, ENNReal.toNNReal_coe, he, inverseClock_clock d.1.2]

theorem motherPath_switchAge {α x : ℝ} (hx : 0 < x) (i : JumpCutIndex)
    (d : KilledDriver) (h : jumpCut i d.1.1 < d.2) :
    motherPath α x d (switchAge α x (jumpCutHistory i d.1)) = switchMass x (jumpCutHistory i d.1) := by
  rw [switchAge_jumpCutHistory, switchMass_jumpCutHistory, motherPath]
  apply cellProcess_eventTime d.1.2 hx
  rwa [ENNReal.coe_toNNReal (ne_top_of_lt h)]

end GrowthFragmentationMartingales.N21
