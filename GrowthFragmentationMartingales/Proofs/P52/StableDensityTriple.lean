/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.StableTriple

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.StableTrees BGW.Probability.Stable BGW.Probability.Levy

namespace GrowthFragmentationMartingales.P52

@[expose] noncomputable def stableBranch (θ : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity fun y => ENNReal.ofReal (y ^ (-1 - θ))

theorem integrable_stableBranch_iff {θ : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} :
    Integrable f (stableBranch θ) ↔
      IntegrableOn (fun y => (y ^ (-1 - θ) : ℝ) • f y) (Ioi 0) := by
  rw [stableBranch, integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (le_of_lt (show 0 < y from hy)) _)]

theorem integral_stableBranch {θ : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : ℝ → E) :
    (∫ y, f y ∂stableBranch θ) = ∫ y in Ioi (0 : ℝ), (y ^ (-1 - θ) : ℝ) • f y := by
  rw [stableBranch, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (le_of_lt (show 0 < y from hy)) _)]

theorem integrableOn_stableBranch_tail {θ q d : ℝ} (hθ : 0 < θ) (hq : q < θ) (hd : 0 < d) :
    IntegrableOn (fun y : ℝ => 1 + |y| ^ q) {y | d < |y|} (stableBranch θ) := by
  let E := {y : ℝ | d < |y|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const continuous_abs.measurable
  apply (integrable_indicator_iff hE).mp
  rw [integrable_stableBranch_iff]
  have hb : IntegrableOn (fun y : ℝ => y ^ (-1 - θ) + y ^ (q - 1 - θ)) (Ioi d) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hd).add (integrableOn_Ioi_rpow_of_lt (by linarith) hd)
  have he : Integrable ((Ioi d).indicator (fun y : ℝ => y ^ (-1 - θ) + y ^ (q - 1 - θ))) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hb
  refine (he.mono_measure Measure.restrict_le_self).congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
  have hy' : 0 < y := hy
  by_cases h : d < y
  · have h' : y ∈ E := by change d < |y|; rwa [abs_of_pos hy']
    rw [indicator_of_mem (show y ∈ Ioi d from h), indicator_of_mem h', smul_eq_mul, abs_of_pos hy', mul_add, mul_one,
      ← Real.rpow_add hy', show -1 - θ + q = q - 1 - θ by ring]
  · have h' : y ∉ E := by change ¬d < |y|; rwa [abs_of_pos hy']
    rw [indicator_of_notMem (show y ∉ Ioi d from h), indicator_of_notMem h', smul_zero]

theorem integrable_stableBranch_minSq {θ : ℝ} (hθ : 0 < θ) (hθ₂ : θ < 2) :
    Integrable (fun y : ℝ => min 1 (y ^ 2)) (stableBranch θ) := by
  rw [integrable_stableBranch_iff, ← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  have h₀ : IntegrableOn (fun y : ℝ => y ^ (1 - θ)) (Ioc 0 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo, intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
    linarith
  refine ⟨h₀.congr_fun ?_ measurableSet_Ioc,
    (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - θ < -1) zero_lt_one).congr_fun ?_ measurableSet_Ioi⟩
  · intro y hy
    change y ^ (1 - θ) = y ^ (-1 - θ) * min 1 (y ^ 2)
    rw [min_eq_right (by nlinarith [hy.1, hy.2]), ← Real.rpow_two, ← Real.rpow_add hy.1]
    congr 1
    ring
  · intro y hy
    change y ^ (-1 - θ) = y ^ (-1 - θ) * min 1 (y ^ 2)
    rw [min_eq_left (by nlinarith [show 1 < y from hy]), mul_one]

@[expose] noncomputable def stableIntensityPlus (θ h : ℝ) : ℝ :=
  KappaTheta.densityConstant θ * Real.sin (Real.pi * (θ - h))

@[expose] noncomputable def stableIntensityMinus (θ h : ℝ) : ℝ :=
  KappaTheta.densityConstant θ * Real.sin (Real.pi * h)

theorem stableIntensity_nonneg {θ h : ℝ} (hθ : 0 < θ)
    (hh : h ∈ Icc (0 : ℝ) 1) (hg : θ - h ∈ Icc (0 : ℝ) 1) :
    0 ≤ stableIntensityPlus θ h ∧ 0 ≤ stableIntensityMinus θ h := by
  have hd : 0 ≤ KappaTheta.densityConstant θ :=
    div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le Real.pi_pos.le
  have hs {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : 0 ≤ Real.sin (Real.pi * r) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hr.1)
      (by simpa using mul_le_mul_of_nonneg_left hr.2 Real.pi_pos.le)
  exact ⟨mul_nonneg hd (hs hg), mul_nonneg hd (hs hh)⟩

/-- Stable jump intensity in the two-sided density normalization. -/
@[expose] noncomputable def stableDensityMeasure (θ h : ℝ) : Measure ℝ :=
  ENNReal.ofReal (stableIntensityPlus θ h) • stableBranch θ +
    ENNReal.ofReal (stableIntensityMinus θ h) • ((stableBranch θ).map fun y => -y)

/-- The drift for the closed-unit linear cutoff, including its limit at index one. -/
@[expose] noncomputable def stableDensityDrift (θ h : ℝ) : ℝ :=
  if θ = 1 then Real.cos (Real.pi * h) else
    (stableIntensityMinus θ h - stableIntensityPlus θ h) / (θ - 1)

/-- The candidate Lévy triple of the normalized two-sided stable law. -/
@[expose] noncomputable def stableDensityTriple (θ h : ℝ) : RealLevyTriple :=
  ⟨stableDensityDrift θ h, 0, stableDensityMeasure θ h⟩

theorem integrable_stableDensityMeasure_tail {θ h q d : ℝ} (hθ : 0 < θ) (hq : q < θ) (hd : 0 < d) :
    IntegrableOn (fun y : ℝ => 1 + |y| ^ q) {y | d < |y|} (stableDensityMeasure θ h) := by
  let E := {y : ℝ | d < |y|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const continuous_abs.measurable
  have hb : Integrable (E.indicator (fun y : ℝ => 1 + |y| ^ q)) (stableBranch θ) :=
    (integrable_indicator_iff hE).mpr (integrableOn_stableBranch_tail hθ hq hd)
  have hn : Integrable (E.indicator (fun y : ℝ => 1 + |y| ^ q)) ((stableBranch θ).map fun y => -y) := by
    apply (integrable_map_measure ((by fun_prop : Measurable (fun y : ℝ => 1 + |y| ^ q)).indicator
      hE).aestronglyMeasurable measurable_neg.aemeasurable).mpr
    refine hb.congr (ae_of_all _ fun y => ?_)
    change _ = E.indicator _ (-y)
    by_cases hy : y ∈ E
    · have hy' : -y ∈ E := by simpa only [E, mem_ofPred_eq, abs_neg] using hy
      rw [indicator_of_mem hy, indicator_of_mem hy', abs_neg]
    · have hy' : -y ∉ E := by simpa only [E, mem_ofPred_eq, abs_neg] using hy
      rw [indicator_of_notMem hy, indicator_of_notMem hy']
  exact (integrable_indicator_iff hE).mp ((hb.smul_measure ENNReal.ofReal_ne_top).add_measure
    (hn.smul_measure ENNReal.ofReal_ne_top))

theorem stableBranch_singleton (θ x : ℝ) : stableBranch θ {x} = 0 := by
  rw [stableBranch, withDensity_apply _ (measurableSet_singleton _), Measure.restrict_restrict
    (measurableSet_singleton _), Measure.restrict_eq_zero.mpr (measure_mono_null inter_subset_left
      (measure_singleton x)), lintegral_zero_measure]

theorem isValid_stableDensityTriple {θ h : ℝ} (hθ : 0 < θ) (hθ₂ : θ < 2) :
    IsValidRealLevyTriple (stableDensityTriple θ h) := by
  have hp := integrable_stableBranch_minSq hθ hθ₂
  have hn : Integrable (fun y : ℝ => min 1 (y ^ 2)) ((stableBranch θ).map fun y => -y) := by
    apply (integrable_map_measure (by fun_prop) measurable_neg.aemeasurable).mpr
    change Integrable (fun y : ℝ => min 1 ((-y) ^ 2)) (stableBranch θ)
    simpa only [neg_sq] using hp
  have hs (r : ℝ) : (stableDensityMeasure θ h) {r} = 0 := by
    have hpre : (fun y : ℝ => -y) ⁻¹' ({r} : Set ℝ) = {-r} := by
      ext y
      exact neg_eq_iff_eq_neg
    unfold stableDensityMeasure
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.map_apply measurable_neg
      (measurableSet_singleton _), hpre, stableBranch_singleton, stableBranch_singleton]
    simp
  exact ⟨hs _, hs _, hs _, (hp.smul_measure ENNReal.ofReal_ne_top).add_measure
    (hn.smul_measure ENNReal.ofReal_ne_top)⟩

theorem stableDensityTriple_eq_supercritical {θ h : ℝ} (hθ : 1 < θ) (hθ₂ : θ < 2)
    (hh : h ∈ Icc (0 : ℝ) 1) (hg : θ - h ∈ Icc (0 : ℝ) 1) :
    stableDensityTriple θ h = stableTripleSupercritical θ h := by
  have hw := stableTripleSupercritical_density_weights hθ hθ₂ h
  have hn := stableIntensity_nonneg (by linarith) hh hg
  have hl := (levyConst_pos hθ hθ₂).le
  have hwp : 0 ≤ stableWeightPlus θ h := by
    have hprod : 0 ≤ stableWeightPlus θ h * levyConst θ := hw.1 ▸ hn.1
    exact nonneg_of_mul_nonneg_left hprod (levyConst_pos hθ hθ₂)
  have hwm : 0 ≤ stableWeightMinus θ h := by
    have hprod : 0 ≤ stableWeightMinus θ h * levyConst θ := hw.2 ▸ hn.2
    exact nonneg_of_mul_nonneg_left hprod (levyConst_pos hθ hθ₂)
  have hM : stableLevyMeasure θ = ENNReal.ofReal (levyConst θ) • stableBranch θ := by
    rw [stableLevyMeasure, stableBranch, ← withDensity_smul _ (by fun_prop)]
    congr 1
    funext y
    rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul hl]
  unfold stableDensityTriple stableTripleSupercritical
  congr 1
  · simp only [stableDensityDrift, stableIntensityPlus, stableIntensityMinus, hθ.ne', ite_false, stableLevyTriple, hθ, hθ₂, and_self, ite_true]
    rw [← hw.1, ← hw.2]
    ring
  · simp only [stableDensityMeasure, stableIntensityPlus, stableIntensityMinus, stableLevyTriple, hθ, hθ₂, and_self, ite_true]
    rw [hM, Measure.map_smul _ measurable_neg.aemeasurable, smul_smul, smul_smul, ← ENNReal.ofReal_mul hwp,
      ← ENNReal.ofReal_mul hwm, hw.1, hw.2]

end GrowthFragmentationMartingales.P52
