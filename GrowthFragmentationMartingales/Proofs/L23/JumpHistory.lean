/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P22.JumpMoments
public import GrowthFragmentationMartingales.Proofs.Jumps.Predictable
public import GrowthFragmentationMartingales.Proofs.L32.CellMarkov
public import Mathlib.MeasureTheory.Function.FactorsThrough

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod
open PlanarMapsGrowthFragmentations.Xi (jumpTimes signedJump)

namespace GrowthFragmentationMartingales.N19

open N4 (preJumpPath)
open N5

private theorem isCadlag_history {y : Path} (hy : IsCadlag y) (s : ℝ≥0) :
    IsCadlag (preJumpPath y s) := by
  constructor
  · intro t
    by_cases ht : t < s
    · refine (hy.isRightContinuous t).congr_of_eventuallyEq ?_ (by simp [preJumpPath, ht])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht)] with u hu
      simp only [preJumpPath, mem_Iio.mp hu, ite_true]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := Ioi t)] with u hu
      simp [preJumpPath, ht, not_lt_of_ge ((le_of_not_gt ht).trans (mem_Ioi.mp hu).le)]
  · intro t
    by_cases ht : t ≤ s
    · obtain ⟨l, hl⟩ := hy.tendsto_nhdsLT t
      refine ⟨l, hl.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin (s := Iio t)] with u hu
      simp [preJumpPath, (mem_Iio.mp hu).trans_le ht]
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (lt_of_not_ge ht))] with u hu
      simp [preJumpPath, not_lt_of_ge (mem_Ioi.mp hu).le]

private theorem leftLim_history {y : Path} (hy : IsCadlag y) {r s : ℝ≥0} (hr : 0 < r)
    (hrs : r ≤ s) : Function.leftLim (preJumpPath y s) r = Function.leftLim y r := by
  let : (𝓝[<] r).NeBot := nhdsWithin_Iio_neBot' ⟨0, hr⟩ le_rfl
  refine tendsto_nhds_unique ((isCadlag_history hy s).tendsto_nhdsLT_leftLim r)
    ((hy.tendsto_nhdsLT_leftLim r).congr' ?_)
  filter_upwards [self_mem_nhdsWithin (s := Iio r)] with u hu
  simp [preJumpPath, (mem_Iio.mp hu).trans_le hrs]

private theorem jumpSum_history (q : ℝ) {y : Path} (hy : IsCadlag y) (s : ℝ≥0) :
    driverJumpPowerSum q (preJumpPath y s) s ⊤ = driverJumpPowerSum q y s ⊤ := by
  classical
  let W (f : Path) (r : ℝ≥0) := if (r : ℝ≥0∞) < s then
    ENNReal.ofReal (Real.exp (q * Function.leftLim f r)) * negativeMarkPower q (signedJump f r)
    else 0
  simp only [driverJumpPowerSum, le_top, and_true]
  change (∑' r : jumpTimes (preJumpPath y s), W (preJumpPath y s) r.1) =
    ∑' r : jumpTimes y, W y r.1
  rw [tsum_subtype (jumpTimes (preJumpPath y s)), tsum_subtype (jumpTimes y)]
  apply tsum_congr
  intro r
  by_cases hr : 0 < r ∧ r < s
  · have hl := leftLim_history hy hr.1 hr.2.le
    have hj : signedJump (preJumpPath y s) r = signedJump y r := by
      simp [signedJump, preJumpPath, hr.2, hl]
    simp [jumpTimes, Set.indicator, hr.1, hj, W, hr.2, hl]
  · by_cases hr0 : 0 < r
    · have hnot : ¬r < s := fun hrs => hr ⟨hr0, hrs⟩
      simp [Set.indicator, W, hnot]
    · simp [jumpTimes, hr0]

/-- The sum of jump powers strictly before a time is a measurable function of the time and
the strict history. This version can be used as a test in killed predictable compensation. -/
theorem exists_measurable_jumpSum_history (q : ℝ) :
    ∃ B : ℝ≥0 × Path → ℝ≥0∞, Measurable B ∧ ∀ (y : Path) (s : ℝ≥0), IsCadlag y →
      B (s, preJumpPath y s) = driverJumpPowerSum q y s ⊤ := by
  let J (p : ℝ≥0 × DLoc) := (p.1, preJumpPath p.2.1 p.1)
  let : MeasurableSpace (ℝ≥0 × DLoc) := MeasurableSpace.comap J inferInstance
  have hJ : Measurable J := Measurable.of_comap_le le_rfl
  let Z (p : ℝ≥0 × DLoc) : DLoc := ⟨(J p).2, isCadlag_history p.2.2 p.1⟩
  have hZ : Measurable Z := by
    refine Measurable.of_comap_le ((MeasurableSpace.comap_mono (g := Z) N6.dloc_le_comap).trans ?_)
    rw [MeasurableSpace.comap_comp]
    exact hJ.snd.comap_le
  have hG : Measurable (fun p : ℝ≥0 × DLoc => driverJumpPowerSum q (Z p).1 p.1 ⊤) :=
    (measurable_driverJumpPowerSum q ⊤).comp
      ((measurable_coe_nnreal_ennreal.comp hJ.fst).prodMk hZ)
  obtain ⟨B, hB, he⟩ := hG.exists_eq_measurable_comp
  exact ⟨B, hB, fun y s hy => (congrFun he (s, ⟨y, hy⟩)).symm.trans (jumpSum_history q hy s)⟩

end GrowthFragmentationMartingales.N19
