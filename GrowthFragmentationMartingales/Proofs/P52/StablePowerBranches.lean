/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.StableDensityTriple
public import GrowthFragmentationMartingales.Proofs.P52.StableGeneratorLimit
public import GrowthFragmentationMartingales.Proofs.P52.StablePowerSubcritical
public import GrowthFragmentationMartingales.Proofs.P52.StableOneCutoff

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open BGW.Probability.Levy

namespace GrowthFragmentationMartingales.P52

private theorem stableBranch_reflect_minSq {θ : ℝ} (hθ : 0 < θ) (hθ₂ : θ < 2) :
    Integrable (fun y : ℝ => min 1 (y ^ 2)) ((stableBranch θ).map fun y => -y) := by
  apply (integrable_map_measure (by fun_prop) measurable_neg.aemeasurable).mpr
  change Integrable (fun y : ℝ => min 1 ((-y) ^ 2)) (stableBranch θ)
  simpa only [neg_sq] using integrable_stableBranch_minSq hθ hθ₂

private theorem stableBranch_reflect_tail {θ q d : ℝ} (hθ : 0 < θ) (hq : q < θ) (hd : 0 < d) :
    IntegrableOn (fun y : ℝ => 1 + |y| ^ q) {y | d < |y|} ((stableBranch θ).map fun y => -y) := by
  let E := {y : ℝ | d < |y|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const continuous_abs.measurable
  apply (integrable_indicator_iff hE).mp
  apply (integrable_map_measure ((by fun_prop : Measurable (fun y : ℝ => 1 + |y| ^ q)).indicator
    hE).aestronglyMeasurable measurable_neg.aemeasurable).mpr
  refine ((integrable_indicator_iff hE).mpr (integrableOn_stableBranch_tail hθ hq hd)).congr ?_
  refine ae_of_all _ fun y => ?_
  change E.indicator _ y = E.indicator _ (-y)
  by_cases hy : y ∈ E
  · have hy' : -y ∈ E := by simpa only [E, mem_ofPred_eq, abs_neg] using hy
    rw [indicator_of_mem hy, indicator_of_mem hy', abs_neg]
  · have hy' : -y ∉ E := by simpa only [E, mem_ofPred_eq, abs_neg] using hy
    rw [indicator_of_notMem hy, indicator_of_notMem hy']

theorem integrable_compensatedKilledPower_branch {θ q x : ℝ} (hθ : 0 < θ) (hθ₂ : θ < 2)
    (hq : q ∈ Ioo (0 : ℝ) 1) (hqθ : q < θ) (hx : 0 < x) :
    Integrable (compensatedKilledPower q x) (stableBranch θ) ∧
      Integrable (fun y => compensatedKilledPower q x (-y)) (stableBranch θ) := by
  refine ⟨integrable_compensatedKilledPower_of_tail hq hx (integrable_stableBranch_minSq hθ hθ₂)
    (fun _ => integrableOn_stableBranch_tail hθ hqθ), ?_⟩
  have hi := integrable_compensatedKilledPower_of_tail hq hx (stableBranch_reflect_minSq hθ hθ₂)
    (fun _ => stableBranch_reflect_tail hθ hqθ)
  exact hi.comp_aemeasurable measurable_neg.aemeasurable

theorem integral_compensatedKilledPower_density {θ h q x : ℝ}
    (hθ : 0 < θ) (hθ₂ : θ < 2) (hh : h ∈ Icc (0 : ℝ) 1) (hg : θ - h ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) (hqθ : q < θ) (hx : 0 < x) :
    (∫ y, compensatedKilledPower q x y ∂stableDensityMeasure θ h) =
      stableIntensityPlus θ h * (∫ y, compensatedKilledPower q x y ∂stableBranch θ) +
      stableIntensityMinus θ h * (∫ y, compensatedKilledPower q x (-y) ∂stableBranch θ) := by
  obtain ⟨hi, hj⟩ := integrable_compensatedKilledPower_branch hθ hθ₂ hq hqθ hx
  have hj' : Integrable (compensatedKilledPower q x) ((stableBranch θ).map fun y => -y) :=
    integrable_compensatedKilledPower_of_tail hq hx (stableBranch_reflect_minSq hθ hθ₂)
      (fun _ => stableBranch_reflect_tail hθ hqθ)
  obtain ⟨hp, hm⟩ := stableIntensity_nonneg hθ hh hg
  rw [stableDensityMeasure, integral_add_measure (hi.smul_measure ENNReal.ofReal_ne_top)
    (hj'.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_map measurable_neg.aemeasurable hj'.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hm, smul_eq_mul, smul_eq_mul]

/-- Rescaling a power-density integral from the jump size to the jump-to-size ratio. -/
theorem integral_stableBranch_rescale (θ : ℝ) (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    (∫ y, f y ∂stableBranch θ) = x ^ (-θ) * ∫ z, f (x * z) ∂stableBranch θ := by
  simp only [integral_stableBranch, smul_eq_mul]
  have hs := integral_comp_mul_left_Ioi' (fun y => y ^ (-1 - θ) * f y) 0 hx
  rw [mul_zero, smul_eq_mul] at hs
  rw [← hs]
  have he (z : ℝ) (hz : z ∈ Ioi 0) : (x * z) ^ (-1 - θ) * f (x * z) =
      x ^ (-1 - θ) * (z ^ (-1 - θ) * f (x * z)) := by
    rw [Real.mul_rpow hx.le (le_of_lt (show 0 < z from hz)), mul_assoc]
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul, ← mul_assoc,
    show x * x ^ (-1 - θ) = x ^ (-θ) by
      calc
        _ = x ^ (1 : ℝ) * x ^ (-1 - θ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hx, show 1 + (-1 - θ) = -θ by ring]]

theorem integral_Ioi_translate_one (f : ℝ → ℝ) :
    (∫ y in Ioi (0 : ℝ), f (1 + y)) = ∫ y in Ioi (1 : ℝ), f y := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have he (y : ℝ) : (Ioi (0 : ℝ)).indicator (fun z => f (1 + z)) y =
      (Ioi (1 : ℝ)).indicator f (y + 1) := by
    by_cases h : y ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem h, indicator_of_mem (show y + 1 ∈ Ioi (1 : ℝ) by
        have h' : 0 < y := h
        change 1 < y + 1
        linarith), add_comm]
    · rw [indicator_of_notMem h, indicator_of_notMem (show y + 1 ∉ Ioi (1 : ℝ) by
        have h' : ¬0 < y := h
        change ¬1 < y + 1
        exact fun hh => h' (by linarith))]
  simp_rw [he]
  exact integral_add_right_eq_self _ 1

/-- The linear compensation can be switched on or off before rescaling by the
current size. -/
@[expose] noncomputable def stableBranchPower (q x s l y : ℝ) : ℝ :=
  killedPower q (x + s * y) - killedPower q x - (q * x ^ (q - 1)) * (s * (l * y))

theorem stableBranchPower_scale (q s l z : ℝ) {x : ℝ} (hx : 0 < x) :
    stableBranchPower q x s l (x * z) = x ^ q * stableBranchPower q 1 s l z := by
  unfold stableBranchPower killedPower
  have hh : max 0 (x + s * (x * z)) = x * max 0 (1 + s * z) := by
    rw [mul_max_of_nonneg _ _ hx.le, mul_zero]
    congr 1
    ring
  rw [hh, Real.mul_rpow hx.le (le_max_left _ _), max_eq_right hx.le, max_eq_right zero_le_one,
    Real.one_rpow, Real.one_rpow]
  have hmul : x ^ (q - 1) * x = x ^ q := by
    conv_lhs => arg 2; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx, sub_add_cancel]
  linear_combination -(q * s * l * z) * hmul

theorem integral_stableBranchPower_scale (θ q s l : ℝ) {x : ℝ} (hx : 0 < x) :
    (∫ y, stableBranchPower q x s l y ∂stableBranch θ) =
      x ^ (q - θ) * ∫ y, stableBranchPower q 1 s l y ∂stableBranch θ := by
  rw [integral_stableBranch_rescale θ _ hx]
  simp_rw [stableBranchPower_scale q s l _ hx]
  rw [integral_const_mul, ← mul_assoc, ← Real.rpow_add hx, show -θ + q = q - θ by ring]

theorem integral_stableBranchPower_positive (θ q l : ℝ) :
    (∫ y, stableBranchPower q 1 1 l y ∂stableBranch θ) =
      ∫ x in Ioi (1 : ℝ), (x ^ q - 1 - q * (l * (x - 1))) * (x - 1) ^ (-θ - 1) := by
  rw [integral_stableBranch, ← integral_Ioi_translate_one]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  unfold stableBranchPower killedPower
  simp only [one_mul, max_eq_right zero_le_one, Real.one_rpow, mul_one, add_sub_cancel_left, smul_eq_mul]
  rw [max_eq_right (by linarith [show 0 < y from hy]), show -1 - θ = -θ - 1 by ring, mul_comm]

theorem stableBranchPower_neg_on_Ioo {q l y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    stableBranchPower q 1 (-1) l y = (1 - y) ^ q - 1 + q * (l * y) := by
  unfold stableBranchPower killedPower
  simp only [neg_one_mul, max_eq_right zero_le_one, Real.one_rpow, mul_one, ← sub_eq_add_neg]
  rw [max_eq_right (by linarith [hy.2])]
  ring

theorem stableBranchPower_neg_on_Ioi {q l y : ℝ} (hq : 0 < q) (hy : y ∈ Ioi (1 : ℝ)) :
    stableBranchPower q 1 (-1) l y = -1 + q * (l * y) := by
  unfold stableBranchPower killedPower
  simp only [neg_one_mul, max_eq_right zero_le_one, Real.one_rpow, mul_one, ← sub_eq_add_neg]
  rw [max_eq_left (by linarith [show 1 < y from hy]), Real.zero_rpow hq.ne']
  ring

end GrowthFragmentationMartingales.P52
