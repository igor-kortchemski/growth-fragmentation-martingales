/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.StablePowerBranches
public import GrowthFragmentationMartingales.Proofs.P52.KilledCharacteristics

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Probability.Levy

namespace GrowthFragmentationMartingales.P52

private noncomputable def branchAdj (θ y : ℝ) : ℝ :=
  if 1 < θ then (Ioi (1 : ℝ)).indicator (fun z => -z) y
  else (Iic (1 : ℝ)).indicator id y

private theorem branchAdj_pos (θ : ℝ) (y : ℝ) :
    branchAdj θ y = (if y ≤ 1 then y else 0) - (if 1 < θ then y else 0) := by
  by_cases h : 1 < θ <;> by_cases hy' : y ≤ 1
  · rw [branchAdj, ite_eq_left h, ite_eq_left hy', ite_eq_left h,
      indicator_of_notMem (show y ∉ Ioi (1 : ℝ) from not_lt.mpr hy'), sub_self]
  · rw [branchAdj, ite_eq_left h, ite_eq_right hy', ite_eq_left h,
      indicator_of_mem (show y ∈ Ioi (1 : ℝ) from lt_of_not_ge hy'), zero_sub]
  · rw [branchAdj, ite_eq_right h, ite_eq_left hy', ite_eq_right h,
      indicator_of_mem (show y ∈ Iic (1 : ℝ) from hy'), sub_zero, id_eq]
  · rw [branchAdj, ite_eq_right h, ite_eq_right hy', ite_eq_right h,
      indicator_of_notMem (show y ∉ Iic (1 : ℝ) from hy'), sub_zero]

private theorem branchAdj_integral {θ : ℝ} (hne : θ ≠ 1) :
    Integrable (branchAdj θ) (stableBranch θ) ∧
      (∫ y, branchAdj θ y ∂stableBranch θ) = -(1 / (θ - 1)) := by
  rw [integrable_stableBranch_iff, integral_stableBranch]
  by_cases h : 1 < θ
  · have he (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :
        (y ^ (-1 - θ) : ℝ) • branchAdj θ y = (Ioi (1 : ℝ)).indicator (fun z => -z ^ (-θ)) y := by
      have hy' : 0 < y := hy
      rw [branchAdj, ite_eq_left h, smul_eq_mul]
      by_cases hy1 : y ∈ Ioi (1 : ℝ)
      · rw [indicator_of_mem hy1, indicator_of_mem hy1, mul_neg]
        congr 1
        conv_lhs => arg 2; rw [← Real.rpow_one y]
        rw [← Real.rpow_add hy', show -1 - θ + 1 = -θ by ring]
      · rw [indicator_of_notMem hy1, indicator_of_notMem hy1, mul_zero]
    have hi := (integrableOn_Ioi_rpow_of_lt (by linarith : -θ < -1) zero_lt_one).neg
    refine ⟨((integrable_indicator_iff measurableSet_Ioi).mpr hi).integrableOn.congr_fun
      (fun y hy => (he y hy).symm) measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi he]
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi zero_le_one), integral_neg,
      integral_Ioi_rpow_of_lt (by linarith : -θ < -1) zero_lt_one, Real.one_rpow]
    rw [show -θ + 1 = -(θ - 1) by ring, div_neg, neg_neg, neg_div]
  · have hlt : θ < 1 := lt_of_le_of_ne (le_of_not_gt h) hne
    have he (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :
        (y ^ (-1 - θ) : ℝ) • branchAdj θ y = (Iic (1 : ℝ)).indicator (fun z => z ^ (-θ)) y := by
      have hy' : 0 < y := hy
      rw [branchAdj, ite_eq_right h, smul_eq_mul]
      by_cases hy1 : y ∈ Iic (1 : ℝ)
      · rw [indicator_of_mem hy1, indicator_of_mem hy1, id_eq]
        conv_lhs => arg 2; rw [← Real.rpow_one y]
        rw [← Real.rpow_add hy', show -1 - θ + 1 = -θ by ring]
      · rw [indicator_of_notMem hy1, indicator_of_notMem hy1, mul_zero]
    have hi : IntegrableOn (fun y : ℝ => y ^ (-θ)) (Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo,
        intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
      linarith
    have hr : (volume.restrict (Ioi (0 : ℝ))).restrict (Iic 1) = volume.restrict (Ioc 0 1) := by
      rw [Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
    refine ⟨?_, ?_⟩
    · apply IntegrableOn.congr_fun _ (fun y hy => (he y hy).symm) measurableSet_Ioi
      apply (integrable_indicator_iff measurableSet_Iic).mpr
      change Integrable _ ((volume.restrict (Ioi 0)).restrict (Iic 1))
      rwa [hr]
    · rw [setIntegral_congr_fun measurableSet_Ioi he, integral_indicator measurableSet_Iic, hr,
        ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith)),
        Real.one_rpow, Real.zero_rpow (by linarith : -θ + 1 ≠ 0), sub_zero,
        show -θ + 1 = -(θ - 1) by ring, div_neg]

private theorem branchPower_comp_correction {θ q x : ℝ}
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (fun y => stableBranchPower q x s (if 1 < θ then 1 else 0) y) =ᵐ[stableBranch θ]
      fun y => compensatedKilledPower q x (s * y) + (q * x ^ (q - 1) * s) * branchAdj θ y := by
  have ha : ∀ᵐ y ∂stableBranch θ, y ∈ Ioi (0 : ℝ) :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [ha] with y hy
  rw [branchAdj_pos θ y]
  unfold stableBranchPower compensatedKilledPower
  by_cases hy1 : y ≤ 1
  · have hm : s * y ∈ Icc (-1 : ℝ) 1 := by
      rcases hs with rfl | rfl <;> simp only [one_mul, neg_one_mul, mem_Icc] <;> constructor <;> linarith [show 0 < y from hy]
    rw [indicator_of_mem hm, ite_eq_left hy1]
    split_ifs <;> ring
  · have hm : s * y ∉ Icc (-1 : ℝ) 1 := by
      rcases hs with rfl | rfl <;> simp only [one_mul, neg_one_mul, mem_Icc] <;> intro hh <;> linarith [hh.1, hh.2]
    rw [indicator_of_notMem hm, ite_eq_right hy1]
    split_ifs <;> ring

private theorem integral_branchPower_unit {θ q : ℝ} (hθ : 0 < θ) (hθ₂ : θ < 2)
    (hne : θ ≠ 1) (hq : q ∈ Ioo (0 : ℝ) 1) (hqθ : q < θ)
    (hn : Integrable (fun y => stableBranchPower q 1 (-1) (if 1 < θ then 1 else 0) y)
      (stableBranch θ)) :
    let l : ℝ := if 1 < θ then 1 else 0
    (∫ y, stableBranchPower q 1 1 l y ∂stableBranch θ) = KappaTheta.gammaBeta (θ - q) (-θ) ∧
      (∫ y, stableBranchPower q 1 (-1) l y ∂stableBranch θ) = KappaTheta.gammaBeta (1 + q) (-θ) := by
  dsimp only
  constructor
  · rw [integral_stableBranchPower_positive]
    by_cases h : 1 < θ
    · simpa only [ite_eq_left h, one_mul] using integral_stable_power_positive h hθ₂ hqθ
    · simpa only [ite_eq_right h, zero_mul, mul_zero, sub_zero] using
        integral_stable_power_positive_subcritical hθ (lt_of_le_of_ne (le_of_not_gt h) hne) hqθ
  · have hi := (integrable_stableBranch_iff.mp hn)
    rw [integral_stableBranch, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hi.mono_set (fun _ hy => hy.1)) (hi.mono_set (Ioi_subset_Ioi zero_le_one)),
      integral_Ioc_eq_integral_Ioo]
    rw [setIntegral_congr_fun measurableSet_Ioo (fun y hy => by
      rw [stableBranchPower_neg_on_Ioo hy, smul_eq_mul]),
      setIntegral_congr_fun measurableSet_Ioi (fun y hy => by
        rw [stableBranchPower_neg_on_Ioi hq.1 hy, smul_eq_mul, mul_comm])]
    simp_rw [show -1 - θ = -θ - 1 by ring]
    by_cases h : 1 < θ
    · simp only [ite_eq_left h, one_mul]
      rw [integral_stable_power_exit h]
      exact integral_stable_power_negative h hθ₂ (by linarith [hq.1])
    · simp only [ite_eq_right h, zero_mul, mul_zero, add_zero]
      simp only [neg_one_mul]
      rw [integral_neg,
        integral_Ioi_rpow_of_lt (by linarith : -θ - 1 < -1) zero_lt_one, Real.one_rpow,
        show -θ - 1 + 1 = -θ by ring, div_neg, neg_neg, neg_div, ← sub_eq_add_neg]
      exact integral_stable_power_negative_subcritical hθ (lt_of_le_of_ne (le_of_not_gt h) hne)
        (by linarith [hq.1])

/-- Away from index one, the unit-cutoff drift cancels the linear correction to the
homogeneous power kernel, leaving the Gamma power generator. -/
theorem stableDensity_power_generator_ne_one {θ h q x : ℝ}
    (hθ : 0 < θ) (hθ₂ : θ < 2) (hne : θ ≠ 1)
    (hh : h ∈ Icc (0 : ℝ) 1) (hg : θ - h ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) (hqθ : q < θ) (hx : 0 < x) :
    (stableDensityTriple θ h).b * (q * x ^ (q - 1)) +
      (∫ y, compensatedKilledPower q x y ∂(stableDensityTriple θ h).Pi) =
      stableKilledExponent θ h q * x ^ (q - θ) := by
  let l : ℝ := if 1 < θ then 1 else 0
  obtain ⟨ha, ha'⟩ := branchAdj_integral hne
  have hp (z : ℝ) (hz : 0 < z) := integrable_compensatedKilledPower_branch hθ hθ₂ hq hqθ hz
  have hint (z s : ℝ) (hz : 0 < z) (hs : s = 1 ∨ s = -1) :
      Integrable (fun y => compensatedKilledPower q z (s * y)) (stableBranch θ) := by
    rcases hs with rfl | rfl
    · simpa only [one_mul] using (hp z hz).1
    · simpa only [neg_one_mul] using (hp z hz).2
  have he (s : ℝ) (hs : s = 1 ∨ s = -1) :
      (∫ y, compensatedKilledPower q x (s * y) ∂stableBranch θ) =
        x ^ (q - θ) * (∫ y, stableBranchPower q 1 s l y ∂stableBranch θ) +
          (q * x ^ (q - 1) * s) / (θ - 1) := by
    have h := integral_congr_ae (branchPower_comp_correction (θ := θ) (q := q) (x := x) hs)
    rw [integral_add (hint x s hx hs) (ha.const_mul _), integral_const_mul, ha',
      integral_stableBranchPower_scale θ q s l hx] at h
    linarith only [h, show (q * x ^ (q - 1) * s) / (θ - 1) =
      -((q * x ^ (q - 1) * s) * -(1 / (θ - 1))) by ring]
  have hi : Integrable (fun y => stableBranchPower q 1 (-1) l y) (stableBranch θ) :=
    ((hint 1 (-1) zero_lt_one (Or.inr rfl)).add (ha.const_mul _)).congr
      (branchPower_comp_correction (Or.inr rfl)).symm
  obtain ⟨hplus, hminus⟩ := integral_branchPower_unit hθ hθ₂ hne hq hqθ hi
  change stableDensityDrift θ h * (q * x ^ (q - 1)) +
    (∫ y, compensatedKilledPower q x y ∂stableDensityMeasure θ h) = _
  have hep := he 1 (Or.inl rfl)
  have hem := he (-1) (Or.inr rfl)
  simp only [one_mul, mul_one] at hep
  simp only [neg_one_mul, mul_neg, mul_one] at hem
  rw [integral_compensatedKilledPower_density hθ hθ₂ hh hg hq hqθ hx,
    hep, hem, hplus, hminus, stableDensityDrift, ite_eq_right hne]
  have hγ := stable_power_gamma hθ hθ₂ hne (show -1 < q by linarith [hq.1]) hqθ (h := h)
  change _ = stableKilledExponent θ h q * x ^ (q - θ)
  rw [show stableKilledExponent θ h q =
    KappaTheta.densityConstant θ *
      (Real.sin (Real.pi * (θ - h)) * KappaTheta.gammaBeta (θ - q) (-θ) +
       Real.sin (Real.pi * h) * KappaTheta.gammaBeta (1 + q) (-θ)) from hγ.symm]
  unfold stableIntensityPlus stableIntensityMinus
  ring

end GrowthFragmentationMartingales.P52
