/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.StableScaledPower

public section

open MeasureTheory Set
open BGW.Probability.Levy

namespace GrowthFragmentationMartingales.P52

private theorem compensated_pair (q x : ℝ) {y : ℝ} (hy : 0 < y) :
    compensatedKilledPower q x y + compensatedKilledPower q x (-y) =
      stableBranchPower q x 1 0 y + stableBranchPower q x (-1) 0 y := by
  unfold compensatedKilledPower stableBranchPower
  by_cases h : y ≤ 1
  · have hp : y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, h⟩
    have hm : -y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [indicator_of_mem hp, indicator_of_mem hm, one_mul, neg_one_mul]
    ring
  · have hp : y ∉ Icc (-1 : ℝ) 1 := fun hh => h hh.2
    have hm : -y ∉ Icc (-1 : ℝ) 1 := fun hh => h (by linarith [hh.1])
    rw [indicator_of_notMem hp, indicator_of_notMem hm, one_mul, neg_one_mul]
    ring

private theorem integral_compensated_pair_scale {q x : ℝ} (hx : 0 < x) :
    (∫ y, compensatedKilledPower q x y + compensatedKilledPower q x (-y) ∂stableBranch 1) =
      x ^ (q - 1) * ∫ y, compensatedKilledPower q 1 y + compensatedKilledPower q 1 (-y) ∂stableBranch 1 := by
  rw [integral_stableBranch_rescale 1 _ hx]
  have hae : ∀ᵐ y ∂stableBranch 1, y ∈ Ioi (0 : ℝ) :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  have he : (fun y => compensatedKilledPower q x (x * y) + compensatedKilledPower q x (-(x * y))) =ᵐ[stableBranch 1]
      fun y => x ^ q * (compensatedKilledPower q 1 y + compensatedKilledPower q 1 (-y)) := by
    filter_upwards [hae] with y hy
    rw [compensated_pair q x (mul_pos hx hy), compensated_pair q 1 hy,
      stableBranchPower_scale q 1 0 y hx, stableBranchPower_scale q (-1) 0 y hx, mul_add]
  rw [integral_congr_ae he, integral_const_mul, ← mul_assoc, ← Real.rpow_add hx,
    show -(1 : ℝ) + q = q - 1 by ring]

private theorem integral_compensated_plus_one {q : ℝ} (hq : q < 1) :
    (∫ y, compensatedKilledPower q 1 y ∂stableBranch 1) =
      ∫ t in Ioo (0 : ℝ) 1, stablePositiveBeta 1 q t := by
  rw [integral_stableBranch, ← integral_stable_power_positive_at_one hq,
    ← integral_Ioi_translate_one]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy' : 0 < y := hy
  unfold compensatedKilledPower killedPower
  simp only [max_eq_right (show 0 ≤ 1 + y by linarith), max_eq_right zero_le_one,
    Real.one_rpow, smul_eq_mul, mul_one, add_sub_cancel_left,
    show -1 - 1 = (-2 : ℝ) by norm_num]
  by_cases h : y ≤ 1
  · rw [indicator_of_mem (show y ∈ Icc (-1 : ℝ) 1 from ⟨by linarith, h⟩),
      ite_eq_left (show 1 + y ≤ 2 by linarith), mul_comm]
  · rw [indicator_of_notMem (show y ∉ Icc (-1 : ℝ) 1 from fun hh => h hh.2),
      ite_eq_right (show ¬1 + y ≤ 2 from fun hh => h (by linarith)), mul_comm]

private theorem integral_compensated_minus_one {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    (∫ y, compensatedKilledPower q 1 (-y) ∂stableBranch 1) =
      (∫ t in Ioo (0 : ℝ) 1, stableNegativeBeta 1 q t) - 1 := by
  have hi := integrable_stableBranch_iff.mp
    (integrable_compensatedKilledPower_branch zero_lt_one one_lt_two hq hq.2 zero_lt_one).2
  rw [integral_stableBranch, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hi.mono_set (fun _ hy => hy.1)) (hi.mono_set (Ioi_subset_Ioi zero_le_one)),
    integral_Ioc_eq_integral_Ioo]
  have hsmall (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      y ^ (-1 - 1 : ℝ) • compensatedKilledPower q 1 (-y) = stableNegativeBeta 1 q y := by
    unfold compensatedKilledPower killedPower stableNegativeBeta
    rw [indicator_of_mem (show -y ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [hy.2], by linarith [hy.1]⟩)]
    simp only [smul_eq_mul, mul_one,
      max_eq_right zero_le_one, Real.one_rpow, ← sub_eq_add_neg, max_eq_right (sub_nonneg.mpr hy.2.le)]
    ring
  have hlarge (y : ℝ) (hy : y ∈ Ioi (1 : ℝ)) :
      y ^ (-1 - 1 : ℝ) • compensatedKilledPower q 1 (-y) = -(y ^ (-2 : ℝ)) := by
    have hy' : 1 < y := hy
    unfold compensatedKilledPower killedPower
    rw [indicator_of_notMem (show -y ∉ Icc (-1 : ℝ) 1 from fun hh => by linarith [hh.1])]
    simp only [smul_eq_mul, sub_zero, ← sub_eq_add_neg,
      max_eq_left (sub_nonpos.mpr hy'.le), Real.zero_rpow hq.1.ne', max_eq_right zero_le_one,
      Real.one_rpow, zero_sub, mul_neg, mul_one, show -1 - 1 = (-2 : ℝ) by norm_num]
  rw [setIntegral_congr_fun measurableSet_Ioo hsmall, setIntegral_congr_fun measurableSet_Ioi hlarge,
    integral_neg, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one, Real.one_rpow]
  norm_num [sub_eq_add_neg]

/-- At index one, the opposite linear compensations cancel before the power integral
is rescaled. The index-one drift contributes the remaining linear term. -/
theorem stableDensity_power_generator_one {h q x : ℝ} (hh : h ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) (hx : 0 < x) :
    (stableDensityTriple 1 h).b * (q * x ^ (q - 1)) +
      (∫ y, compensatedKilledPower q x y ∂(stableDensityTriple 1 h).Pi) =
      stableKilledExponent 1 h q * x ^ (q - 1) := by
  have hg : 1 - h ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hh.2], by linarith [hh.1]⟩
  have hd : stableIntensityPlus 1 h = stableIntensityMinus 1 h := by
    rw [stableIntensityPlus, stableIntensityMinus, mul_sub, mul_one, Real.sin_pi_sub]
  have hm : stableIntensityMinus 1 h = Real.sin (Real.pi * h) / Real.pi := by
    unfold stableIntensityMinus KappaTheta.densityConstant
    norm_num [Real.Gamma_add_one]
    ring
  obtain ⟨hp, hn⟩ := integrable_compensatedKilledPower_branch zero_lt_one one_lt_two hq hq.2 hx
  obtain ⟨hp₁, hn₁⟩ := integrable_compensatedKilledPower_branch zero_lt_one one_lt_two hq hq.2 zero_lt_one
  change stableDensityDrift 1 h * _ + (∫ y, _ ∂stableDensityMeasure 1 h) = _
  rw [integral_compensatedKilledPower_density zero_lt_one one_lt_two hh hg hq hq.2 hx,
    hd, ← mul_add, ← integral_add hp hn, integral_compensated_pair_scale hx,
    integral_add hp₁ hn₁, integral_compensated_plus_one hq.2, integral_compensated_minus_one hq,
    stableDensityDrift, ite_eq_left rfl, hm,
    show stableKilledExponent 1 h q = stablePowerIntegralAtOne h q from
      (stablePowerIntegralAtOne_eq_gamma (by linarith [hq.1]) hq.2).symm]
  unfold stablePowerIntegralAtOne
  ring

end GrowthFragmentationMartingales.P52
