/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.WeightedCuts
public import Mathlib.Probability.Kernel.WithDensity

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)
open PlanarMapsGrowthFragmentations.CellMeasurable (measurable_clock)

namespace GrowthFragmentationMartingales.N21

open N5 N6

/-- Stopped driver history includes the driver's cut age. -/
abbrev SwitchHistory := ℝ≥0 × DLoc

/-- State of the tagged chain at the start of a segment. -/
abbrev PositiveMass := {x : ℝ // 0 < x}

theorem measurable_switchAge_joint (α : ℝ) :
    Measurable (fun p : PositiveMass × SwitchHistory => switchAge α p.1.1 p.2) := by
  let scale (x : PositiveMass) := clockScale α x.1
  have hm : Measurable scale :=
    measurable_real_toNNReal.comp (measurable_subtype_coe.pow_const α)
  exact ((((measurable_clock (fun f : DLoc => f.2) DLoc.measurable_eval (-α)).comp
    (measurable_snd.snd.prodMk measurable_snd.fst)).ennreal_toNNReal).div (hm.comp measurable_fst))

theorem measurable_switchPrefix_joint (α : ℝ) :
    Measurable (fun p : PositiveMass × SwitchHistory => switchPrefix α p.1.2 p.2) :=
  measurable_dloc_of_eval fun _ =>
    measurable_cellProcess_eval (measurable_subtype_coe.comp measurable_fst) measurable_snd.snd
      measurable_const (measurable_const.min (measurable_switchAge_joint α)) α

theorem measurable_switchBirthSize_joint (α : ℝ) :
    Measurable (fun p : PositiveMass × SwitchHistory => switchBirthSize α p.1.2 p.2) := by
  let V (p : PositiveMass × SwitchHistory) := (switchPrefix α p.1.2 p.2, switchAge α p.1.1 p.2)
  have hV : Measurable V := (measurable_switchPrefix_joint α).prodMk (measurable_switchAge_joint α)
  have hval := DLoc.measurable_eval₂.comp hV
  have hleft := (BGW.StableTrees.measurable_leftLim_of_cadlag DLoc.measurable_eval₂
    fun f => f.2).comp hV
  exact (hleft.sub hval).ite ((measurableSet_lt measurable_const hval).inter
    (measurableSet_lt hval hleft)) measurable_const

theorem measurable_switchBirthSegment_joint (α : ℝ) :
    Measurable (fun p : PositiveMass × SwitchHistory => switchBirthSegment α p.1.2 p.2) := by
  have hs := measurable_switchAge_joint α
  have hf := measurable_switchPrefix_joint α
  have hpre : Measurable (fun p : PositiveMass × SwitchHistory =>
      N4.preJumpPath (switchPrefix α p.1.2 p.2).1 (switchAge α p.1.1 p.2)) :=
    Measurable.of_eval fun t => ((DLoc.measurable_eval t).comp hf).ite
      (measurableSet_lt measurable_const hs) measurable_const
  exact (hs.prodMk hpre).prodMk (measurable_switchBirthSize_joint α)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}

/-- The sum of the stopped-history laws over first live representatives.
It depends on the ordinary driver and cut enumeration. -/
@[expose] noncomputable def cutHistoryMeasure (hξ : IsDriver c ξ ζ μ) (e : ℕ → JumpCutIndex) :
    Measure SwitchHistory :=
  Measure.sum fun n : ℕ =>
    (μ.restrict {w | firstLiveJump e n (N4.driverPath hξ w, ζ w)}).map
      (fun w => jumpCutHistory (e n) (N4.driverPath hξ w))

theorem sFinite_cutHistoryMeasure (hξ : IsDriver c ξ ζ μ) (e : ℕ → JumpCutIndex) :
    SFinite (cutHistoryMeasure hξ e) := by
  let := hξ.isProbabilityMeasure
  unfold cutHistoryMeasure
  infer_instance

/-- Finite jump-power sum under the ordinary driver law at any positive
starting size. -/
theorem ae_driver_motherJumpPowerSum_ne_top (hξ : IsDriver c ξ ζ μ)
    {α x q : ℝ} (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) :
    ∀ᵐ w ∂μ, jumpPowerSum (motherPath α x (N4.driverPath hξ w, ζ w)) q ⊤ ≠ ⊤ := by
  have hm : Measurable (fun w => N5.driverJumpPowerSum q (ξ w) (ζ w) ⊤) :=
    (N5.measurable_driverJumpPowerSum q ⊤).comp
      (hξ.measurable_lifetime.prodMk (N4.measurable_driverPath hξ))
  have hmean := N5.lintegral_driverJumpPowerSum_top hξ hq hneg
  filter_upwards [ae_lt_top hm (by rw [hmean]; exact ENNReal.one_ne_top)] with w hw
  change jumpPowerSum (cellProcess α x (ξ w) (ζ w)) q ⊤ ≠ ⊤
  rw [N5.jumpPowerSum_top_eq_driver (hξ.cadlag w) hx]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw.ne

/-- Birth weights normalize the measured stopped histories at a root. -/
theorem lintegral_cutHistoryMeasure_birthWeight (hξ : IsDriver c ξ ζ μ)
    (e : ℕ → JumpCutIndex) (he : Function.Surjective e)
    {α x q : ℝ} (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) :
    (∫⁻ H, switchBirthWeight α q hx H ∂cutHistoryMeasure hξ e) = ENNReal.ofReal (x ^ q) := by
  let d (w : Ω) : KilledDriver := (N4.driverPath hξ w, ζ w)
  have hd : Measurable d := (N4.measurable_driverPath hξ).prodMk hξ.measurable_lifetime
  have hfin := ae_driver_motherJumpPowerSum_ne_top (α := α) hξ hx hq hneg
  rw [cutHistoryMeasure, lintegral_sum_measure]
  have hmap (n : ℕ) := lintegral_map (μ := μ.restrict {w | firstLiveJump e n (d w)})
    (measurable_switchBirthWeight α q hx) ((measurable_jumpCutHistory (e n)).comp hd.fst)
  have hcut := lintegral_daughterBirthWeight_eq_switchCuts hx hq.1 e he hd hfin
    (F := fun _ _ => 1) (fun _ => measurable_const)
  simp only [mul_one] at hcut
  calc
    _ = ∑' n, ∫⁻ w in {w | firstLiveJump e n (d w)}, switchBirthWeight α q hx
      (jumpCutHistory (e n) (d w).1) ∂μ := tsum_congr hmap
    _ = _ := hcut.symm.trans (N20.lintegral_tsum_daughterBirthWeight hξ hq hneg hx)

/-- The normalized history transition, with the current positive mass as
its state. -/
noncomputable def switchHistoryKernel (hξ : IsDriver c ξ ζ μ) (e : ℕ → JumpCutIndex)
    (α q : ℝ) : Kernel PositiveMass SwitchHistory :=
  let := sFinite_cutHistoryMeasure hξ e
  (Kernel.const PositiveMass (cutHistoryMeasure hξ e)).withDensity
    (fun x H => (ENNReal.ofReal (x.1 ^ q))⁻¹ * switchBirthWeight α q x.2 H)

theorem measurable_switchHistoryDensity (α q : ℝ) :
    Measurable (fun p : PositiveMass × SwitchHistory =>
      (ENNReal.ofReal (p.1.1 ^ q))⁻¹ * switchBirthWeight α q p.1.2 p.2) :=
  ((((measurable_subtype_coe.comp measurable_fst).pow_const q).ennreal_ofReal).inv).mul
    ((N20.measurable_birthWeight q).comp (measurable_switchBirthSize_joint α))

theorem switchHistoryKernel_apply (hξ : IsDriver c ξ ζ μ) (e : ℕ → JumpCutIndex)
    (α q : ℝ) (x : PositiveMass) :
    switchHistoryKernel hξ e α q x = (cutHistoryMeasure hξ e).withDensity
      (fun H => (ENNReal.ofReal (x.1 ^ q))⁻¹ * switchBirthWeight α q x.2 H) := by
  let := sFinite_cutHistoryMeasure hξ e
  rw [switchHistoryKernel, Kernel.withDensity_apply _ (measurable_switchHistoryDensity α q),
    Kernel.const_apply]

theorem isMarkovKernel_switchHistoryKernel (hξ : IsDriver c ξ ζ μ)
    (e : ℕ → JumpCutIndex) (he : Function.Surjective e)
    {α q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) :
    IsMarkovKernel (switchHistoryKernel hξ e α q) := by
  let := sFinite_cutHistoryMeasure hξ e
  constructor
  intro x
  constructor
  rw [switchHistoryKernel_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_const_mul _ (measurable_switchBirthWeight α q x.2),
    lintegral_cutHistoryMeasure_birthWeight hξ e he x.2 hq hneg]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos x.2 q)).ne'
    ENNReal.ofReal_ne_top

/-- The probability transition is supported by histories with a positive
tagged birth mass. -/
theorem ae_switchHistoryKernel_birthSize_pos (hξ : IsDriver c ξ ζ μ)
    (e : ℕ → JumpCutIndex) (α q : ℝ) (x : PositiveMass) :
    ∀ᵐ H ∂switchHistoryKernel hξ e α q x, 0 < switchBirthSize α x.2 H := by
  let U := {H | ¬0 < switchBirthSize α x.2 H}
  have hU : MeasurableSet U :=
    (measurableSet_lt measurable_const (measurable_switchBirthSize α x.2)).compl
  rw [ae_iff, switchHistoryKernel_apply, withDensity_apply _ hU]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [ae_restrict_mem hU] with H hH
  change ¬0 < switchBirthSize α x.2 H at hH
  rw [switchBirthWeight, N20.birthWeight, ite_eq_right hH, mul_zero]

end GrowthFragmentationMartingales.N21
