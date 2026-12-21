/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.Equilibrium
public import Mathlib.MeasureTheory.Measure.Portmanteau

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N17

/-- The equilibrium excess is nonnegative. Finiteness of the triggering passage
on the cycle window already follows from the window and the zero initial value. -/
theorem equilibriumOvershootLaw_Iio_zero {Ω : Type*} [MeasurableSpace Ω]
    {c : Characteristics} {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) : equilibriumOvershootLaw μ y (Iio 0) = 0 := by
  have hm := measurable_cycleExcess hy
  rw [equilibriumOvershootLaw, Measure.map_apply hm measurableSet_Iio,
    equilibriumCycleLaw, Measure.smul_apply, Measure.restrict_apply (hm measurableSet_Iio)]
  have he : cycleExcess y ⁻¹' Iio 0 ∩ cycleWindow y = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have ha : p.2 < cycleHeight y p.1 := hp.2.2
    have hfin : upperPassage p.1.2 (y p.1.1) < ⊤ := by
      by_contra! h
      exact (not_lt_of_ge hp.2.1) (by simpa [cycleHeight, top_le_iff.mp h, hy.zero] using ha)
    have ht := (upperPassage_le_cycle_end hfin ha).trans_lt hfin
    have hn : 0 ≤ cycleExcess y p :=
      sub_nonneg.mpr (level_le_at_upperPassage (hy.cadlag p.1.1) ht)
    exact (not_lt_of_ge hn) hp.1
  simp [he]

private theorem weak_of_Iic_ne_zero {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {P : ι → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}
    (h : ∀ x : ℝ, x ≠ 0 → Tendsto (fun n => (P n : Measure ℝ).real (Iic x)) l
      (𝓝 ((Q : Measure ℝ).real (Iic x)))) : Tendsto P l (𝓝 Q) := by
  let S := ({(0 : ℝ)} : Set ℝ)ᶜ
  have hd : Dense S := dense_compl_singleton 0
  refine (isPiSystem_Ioc_mem S S).tendsto_probabilityMeasure_of_tendsto_of_mem ?_ ?_ ?_
  · rintro _ ⟨a, _, b, _, _, rfl⟩
    exact measurableSet_Ioc
  · intro U hU x hx
    obtain ⟨a, b, ⟨ha, hb⟩, hsub⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hx)
    obtain ⟨a', ha', haa', hax⟩ := hd.exists_between ha
    obtain ⟨b', hb', hxb, hbb'⟩ := hd.exists_between hb
    exact ⟨Ioc a' b', ⟨a', ha', b', hb', hax.trans hxb, rfl⟩,
      Filter.mem_of_superset (Ioo_mem_nhds hax hxb) Ioo_subset_Ioc_self,
      fun _ hy => hsub ⟨haa'.trans hy.1, hy.2.trans_lt hbb'⟩⟩
  · rintro _ ⟨a, ha, b, hb, hab, rfl⟩
    have he (M : ProbabilityMeasure ℝ) :
        (M : Measure ℝ).real (Ioc a b) =
          (M : Measure ℝ).real (Iic b) - (M : Measure ℝ).real (Iic a) := by
      rw [← Iic_sdiff_Iic]
      exact measureReal_sdiff (Iic_subset_Iic.mpr hab.le) measurableSet_Iic (measure_ne_top _ _)
    apply NNReal.tendsto_coe.1
    change Tendsto (fun i => (P i : Measure ℝ).real (Ioc a b)) l
      (𝓝 ((Q : Measure ℝ).real (Ioc a b)))
    simpa only [he] using (h b hb).sub (h a ha)

/-- The probability law of the unscaled excess above a fixed log barrier. -/
noncomputable def driverOvershootProbability {Ω : Type*} [MeasurableSpace Ω]
    {c : Characteristics} {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) (r : ℝ) : ProbabilityMeasure ℝ :=
  ⟨μ.map (fun w => y w (upperPassage r (y w)).toNNReal - r),
    (Measure.isProbabilityMeasure_map_iff
      (measurable_upperOvershoot hy measurable_const).aemeasurable).mpr hy.isProbabilityMeasure⟩

/-- The probability measure corresponding to the equilibrium overshoot marginal. -/
noncomputable def equilibriumOvershootProbability {c c' : Characteristics} {ωp : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) : ProbabilityMeasure ℝ :=
  ⟨equilibriumOvershootLaw μ y, (equilibriumCycleLaw_isProbability hc hs hy hlat).2⟩

/-- The first-passage excess from the initial driver converges weakly to the
overshoot marginal of equilibrium cycle sampling. -/
theorem tendsto_overshoot_probabilityMeasure {c c' : Characteristics} {ωp : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) :
    Tendsto (driverOvershootProbability hy) atTop
      (𝓝 (equilibriumOvershootProbability hc hs hy hlat)) := by
  let _ := hy.isProbabilityMeasure
  let Q := equilibriumOvershootLaw μ y
  let _ : IsProbabilityMeasure Q := (equilibriumCycleLaw_isProbability hc hs hy hlat).2
  let P (r : ℝ) := μ.map (fun w => y w (upperPassage r (y w)).toNNReal - r)
  have hPm (r : ℝ) : Measurable (fun w => y w (upperPassage r (y w)).toNNReal - r) :=
    measurable_upperOvershoot hy measurable_const
  have hP (r : ℝ) : IsProbabilityMeasure (P r) :=
    (Measure.isProbabilityMeasure_map_iff (hPm r).aemeasurable).mpr inferInstance
  have hdrift := shifted_driver_tendsto_atTop hc hs hy
  apply weak_of_Iic_ne_zero
  intro z hz
  change Tendsto (fun r => (P r).real (Iic z)) atTop (𝓝 (Q.real (Iic z)))
  rcases lt_or_gt_of_ne hz with hz | hz
  · have hq : Q.real (Iic z) = 0 := by
      rw [measureReal_def, measure_mono_null (Iic_subset_Iio.mpr hz) (equilibriumOvershootLaw_Iio_zero hy)]
      rfl
    have hp (r : ℝ) : (P r).real (Iic z) = 0 := by
      rw [measureReal_def, Measure.map_apply (hPm r) measurableSet_Iic]
      have hzero : μ ((fun w => y w (upperPassage r (y w)).toNNReal - r) ⁻¹' Iic z) = 0 := by
        apply measure_eq_zero_iff_ae_notMem.mpr
        filter_upwards [hdrift] with w hw
        intro h
        have hn := level_le_at_upperPassage (hy.cadlag w) (upperPassage_lt_top (a := r) hw.2)
        change y w (upperPassage r (y w)).toNNReal - r ≤ z at h
        linarith
      rw [hzero, ENNReal.toReal_zero]
    simp_rw [hp, hq]
    exact tendsto_const_nhds
  · have hq : Q.real (Iic z) = 1 - Q.real (Ioi z) := by
      rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ]
    rw [hq]
    have ht := tendsto_driverOvershootTail hc hs hy hlat hz
    rw [← equilibriumOvershootLaw_tail hc hs hy hlat z] at ht
    apply (tendsto_const_nhds.sub ht).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    let _ := hP r
    rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
      driverOvershootTail, ite_eq_left hr]
    congr 1
    exact (congrArg ENNReal.toReal (Measure.map_apply (hPm r) measurableSet_Ioi)).symm

end GrowthFragmentationMartingales.N17
