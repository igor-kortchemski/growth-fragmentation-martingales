/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.DriverStopping

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N17

/-- The infimum of times at which the path is strictly above the level. -/
@[expose] noncomputable def upperPassage (a : ℝ) (y : Path) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : a < y s), (s : ℝ≥0∞)

/-- A cut before a finite horizon has a crossing witness before that horizon. -/
theorem upperPassage_lt_iff {a : ℝ} {y : Path} {t : ℝ≥0} :
    upperPassage a y < (t : ℝ≥0∞) ↔ ∃ s < t, a < y s := by
  simp only [upperPassage, iInf_lt_iff, ENNReal.coe_lt_coe]
  aesop

/-- A strict crossing gives an upper bound on the first-passage time. -/
theorem upperPassage_le_of_lt {a : ℝ} {y : Path} {t : ℝ≥0} (ht : a < y t) :
    upperPassage a y ≤ (t : ℝ≥0∞) :=
  iInf_le_of_le t (iInf_le _ ht)

private theorem exists_Ico_of_rightContinuous {y : Path} (hy : IsCadlag y)
    {s : ℝ≥0} {U : Set ℝ} (hU : U ∈ 𝓝 (y s)) :
    ∃ b > s, ∀ r ∈ Ico s b, y r ∈ U :=
  (nhdsGE_basis_of_exists_gt (exists_gt s)).mem_iff.mp
    ((continuousWithinAt_Ioi_iff_Ici.mp (hy.isRightContinuous s)).tendsto hU)

private theorem upperPassage_lt_iff_rat {a : ℝ} {y : Path} (hy : IsCadlag y) {t : ℝ≥0} :
    upperPassage a y < (t : ℝ≥0∞) ↔
      ∃ q : ℚ, Real.toNNReal q < t ∧ a < y (Real.toNNReal q) := by
  rw [upperPassage_lt_iff]
  constructor
  · rintro ⟨s, hst, hs⟩
    obtain ⟨b, hb, hcross⟩ := exists_Ico_of_rightContinuous hy (Ioi_mem_nhds hs)
    obtain ⟨q, _, hsq, hq⟩ := (NNReal.lt_iff_exists_rat_btwn s (min b t)).mp
      (lt_min hb hst)
    exact ⟨q, hq.trans_le (min_le_right _ _),
      hcross _ ⟨hsq.le, hq.trans_le (min_le_left _ _)⟩⟩
  · rintro ⟨q, hq, hcross⟩
    exact ⟨Real.toNNReal q, hq, hcross⟩

/-- First passage is jointly measurable for a measurable level and a càdlàg process. -/
theorem measurable_upperPassage {Ω : Type*} [MeasurableSpace Ω] {a : Ω → ℝ}
    {y : Ω → Path} (ha : Measurable a) (hm : ∀ s, Measurable fun w => y w s)
    (hy : ∀ w, IsCadlag (y w)) : Measurable fun w => upperPassage (a w) (y w) := by
  apply measurable_of_Iio
  intro t
  have hfinite (s : ℝ≥0) : MeasurableSet {w | upperPassage (a w) (y w) < (s : ℝ≥0∞)} := by
    have he : {w | upperPassage (a w) (y w) < (s : ℝ≥0∞)} =
        ⋃ q : ℚ, ⋃ (_ : Real.toNNReal q < s), {w | a w < y w (Real.toNNReal q)} := by
      ext w
      simpa only [mem_ofPred_eq, mem_iUnion, exists_prop] using upperPassage_lt_iff_rat (hy w)
    rw [he]
    exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => measurableSet_lt ha (hm _)
  by_cases ht : t = ⊤
  · have he : (fun w => upperPassage (a w) (y w)) ⁻¹' Iio t =
        ⋃ n : ℕ, {w | upperPassage (a w) (y w) < (n : ℝ≥0∞)} := by
      ext w
      simp only [mem_preimage, mem_Iio, ht, mem_iUnion, mem_ofPred_eq]
      exact ⟨fun h => ENNReal.exists_nat_gt h.ne,
        fun ⟨n, hn⟩ => hn.trans (ENNReal.natCast_lt_top n)⟩
    rw [he]
    exact MeasurableSet.iUnion fun n => by exact_mod_cast hfinite (n : ℝ≥0)
  · rw [← ENNReal.coe_toNNReal ht]
    exact hfinite _

/-- The crossing of a fixed level is a stopped cut in the sense used by driver restart. -/
theorem beforeCut_upperPassage {Ω : Type*} [MeasurableSpace Ω] {y : Ω → Path}
    (hy : ∀ w, IsCadlag (y w)) (a : ℝ) :
    N6.BeforeCut y (fun w => upperPassage a (y w)) univ := by
  intro t
  let B : Set (Iic t → ℝ) := ⋃ q : {q : ℚ // Real.toNNReal q < t},
    {p | a < p ⟨Real.toNNReal q.val, q.property.le⟩}
  refine ⟨B, MeasurableSet.iUnion fun q => measurableSet_lt measurable_const (measurable_pi_apply _), ?_⟩
  ext w
  simp only [univ_inter, mem_ofPred_eq, upperPassage_lt_iff_rat (hy w),
    mem_preimage, B, mem_iUnion, N6.driverPast, Subtype.exists]
  simp only [exists_prop]

/-- Every time strictly before first passage has value at most the level. -/
theorem le_level_before_upperPassage {a : ℝ} {y : Path} {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < upperPassage a y) : y t ≤ a := by
  exact le_of_not_gt fun h => ht.not_ge (iInf_le_of_le t (iInf_le _ h))

/-- The passage is finite on a path tending to infinity. -/
theorem upperPassage_lt_top {a : ℝ} {y : Path} (hy : Tendsto y atTop atTop) :
    upperPassage a y < ⊤ := by
  obtain ⟨s, hs⟩ := (hy.eventually_gt_atTop a).exists
  exact (iInf_le_of_le s (iInf_le _ hs)).trans_lt ENNReal.coe_lt_top

/-- Right continuity gives a nonnegative overshoot at a finite first passage. -/
theorem level_le_at_upperPassage {a : ℝ} {y : Path} (hy : IsCadlag y)
    (ht : upperPassage a y < ⊤) : a ≤ y (upperPassage a y).toNNReal := by
  let t := (upperPassage a y).toNNReal
  have ht' : (t : ℝ≥0∞) = upperPassage a y := ENNReal.coe_toNNReal ht.ne
  by_contra! h
  obtain ⟨b, hb, hbelow⟩ := exists_Ico_of_rightContinuous hy (Iio_mem_nhds h)
  obtain ⟨s, hsb, hs⟩ := upperPassage_lt_iff.mp (ht' ▸ ENNReal.coe_lt_coe.mpr hb)
  have hts : t ≤ s :=
    ENNReal.coe_le_coe.mp (ht'.trans_le (iInf_le_of_le s (iInf_le _ hs)))
  exact (hbelow s ⟨hts, hsb⟩).not_ge hs.le

/-- The overshoot is jointly measurable in the level and the driver sample. -/
theorem measurable_upperOvershoot {Ω : Type*} [MeasurableSpace Ω] {c : Characteristics}
    {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞} (hy : IsDriver c y ζ μ)
    {a : Ω → ℝ} (ha : Measurable a) :
    Measurable fun w => y w (upperPassage (a w) (y w)).toNNReal - a w := by
  have ht := ENNReal.measurable_toNNReal.comp (measurable_upperPassage ha hy.measurable hy.cadlag)
  exact (DLoc.measurable_eval₂.comp ((N4.measurable_driverPath hy).prodMk ht)).sub ha

/-- A level below the terminal height of a cycle is reached by the end of that cycle. -/
theorem upperPassage_le_cycle_end {L r : ℝ} {y : Path}
    (hfin : upperPassage L y < ⊤) (hr : r < y (upperPassage L y).toNNReal) :
    upperPassage r y ≤ upperPassage L y := by
  rw [← ENNReal.coe_toNNReal hfin.ne]
  exact iInf_le_of_le (upperPassage L y).toNNReal (iInf_le _ hr)

/-- A level at or above the terminal height cannot be crossed before the cycle ends. -/
theorem cycle_end_le_upperPassage {L r : ℝ} {y : Path} (hy : IsCadlag y)
    (hfin : upperPassage L y < ⊤) (hr : y (upperPassage L y).toNNReal ≤ r) :
    upperPassage L y ≤ upperPassage r y := by
  have hL : L ≤ r := (level_le_at_upperPassage hy hfin).trans hr
  apply le_iInf
  intro t
  apply le_iInf
  intro ht
  exact le_of_not_gt fun h => ht.not_ge ((le_level_before_upperPassage h).trans hL)

end GrowthFragmentationMartingales.N17
