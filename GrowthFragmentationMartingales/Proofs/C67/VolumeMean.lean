/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.PointedLimit
public import GrowthFragmentationMartingales.Proofs.P66.PartitionAsymptotic

public section

open MeasureTheory Filter Set Asymptotics
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.C67

theorem tendsto_fDown_div_volumeScale {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) :
    Tendsto (fun ℓ : ℕ => fDown q γ ℓ / (diskVolumeScale c γ θ * (ℓ : ℝ) ^ (θ + 1 / 2)))
      atTop (𝓝 1) := by
  let a := θ + 1 / 2
  let b := diskVolumeScale c γ θ
  let C := c / (2 * Real.cos ((1 + θ) * Real.pi))
  have hg := hq.2.2.1
  have hc := hq.2.1
  have hb : 0 < b := diskVolumeScale_pos hq
  have hC : C ≠ 0 := by
    refine div_ne_zero hc.ne' (mul_ne_zero two_ne_zero ?_)
    intro hz
    exact hb.ne' (by simp [b, diskVolumeScale, hz])
  have hnum : Tendsto (fun ℓ : ℕ => hDown ℓ * (ℓ : ℝ) ^ (1 / 2 : ℝ)) atTop
      (𝓝 (1 / Real.sqrt Real.pi)) := by
    refine (P61.hDown_equivalent.mul (IsEquivalent.refl
      (u := fun ℓ : ℕ => (ℓ : ℝ) ^ (1 / 2 : ℝ)))).symm.tendsto_nhds ?_
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with ℓ hℓ
    have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    change 1 / Real.sqrt Real.pi = (1 / Real.sqrt Real.pi) *
      (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) * (ℓ : ℝ) ^ (1 / 2 : ℝ)
    rw [mul_assoc, ← Real.rpow_add hℓ', neg_add_cancel, Real.rpow_zero, mul_one]
  have hden : Tendsto (fun ℓ : ℕ =>
      (partWfull q ℓ).toReal * γ ^ (ℓ + 1) * (ℓ : ℝ) ^ (θ + 1)) atTop (𝓝 C) := by
    refine ((P66.unpointedPerimeterEquivalent hq).mul
      (IsEquivalent.refl (u := fun ℓ : ℕ => (ℓ : ℝ) ^ (θ + 1)))).symm.tendsto_nhds ?_
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with ℓ hℓ
    have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    change C = C * (ℓ : ℝ) ^ (-θ - 1) * (ℓ : ℝ) ^ (θ + 1)
    rw [mul_assoc, ← Real.rpow_add hℓ', show -θ - 1 + (θ + 1) = 0 by ring,
      Real.rpow_zero, mul_one]
  have hlim := (hnum.const_mul γ).div (hden.const_mul b) (mul_ne_zero hb.ne' hC)
  have he : b * C = γ * (1 / Real.sqrt Real.pi) := by
    unfold b C diskVolumeScale
    have hcos : Real.cos ((1 + θ) * Real.pi) ≠ 0 := by
      intro hz
      exact hC (by simp [C, hz])
    field_simp [hc.ne', hcos, (Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [← he, div_self (mul_ne_zero hb.ne' hC)] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with ℓ hℓ
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hw : (partWfull q ℓ).toReal ≠ 0 :=
    (ENNReal.toReal_pos (P63.partWfull_pos hq hℓ).ne' (P63.partWfull_ne_top hq hℓ)).ne'
  change γ * (hDown ℓ * (ℓ : ℝ) ^ (1 / 2 : ℝ)) /
      (b * ((partWfull q ℓ).toReal * γ ^ (ℓ + 1) * (ℓ : ℝ) ^ (θ + 1))) =
    fDown q γ ℓ / (b * (ℓ : ℝ) ^ a)
  rw [fDown, pow_succ,
    show θ + 1 = a + 1 / 2 by dsimp [a]; ring, Real.rpow_add hℓ']
  field_simp [hg.ne', hb.ne', hw, (Real.rpow_pos_of_pos hℓ' a).ne',
    (Real.rpow_pos_of_pos hℓ' (1 / 2)).ne']

end GrowthFragmentationMartingales.C67
