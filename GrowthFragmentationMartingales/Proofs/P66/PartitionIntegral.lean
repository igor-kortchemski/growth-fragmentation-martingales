/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P64.Transforms
public import GrowthFragmentationMartingales.Proofs.P66.HarmonicWeights
public import GrowthFragmentationMartingales.Proofs.T68.Partition
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P66

private theorem lintegral_unit_pow (j : ℕ) :
    (∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal s ^ j) = (((j + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
  have hint : IntervalIntegrable (fun s : ℝ => s ^ j) volume 0 1 :=
    (continuous_id.pow j).intervalIntegrable _ _
  have hnonneg : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ s ^ j :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hs => pow_nonneg hs.1.le _
  have heq : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) 1),
      ENNReal.ofReal s ^ j = ENNReal.ofReal (s ^ j) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hs => (ENNReal.ofReal_pow hs.1.le j).symm
  rw [lintegral_congr_ae heq, ← ofReal_integral_eq_lintegral_ofReal hint.1 hnonneg,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero j), sub_zero]
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, one_div, ← Nat.cast_succ,
    ENNReal.ofReal_natCast]

/-- Integrating the mobile leaf transform divides each pointed coefficient by the
vertex count. This gives the normalized unpointed partition function as a moment. -/
theorem partWfull_mul_pow_eq_leaf_integral {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {m : ℕ} (hm : 0 < m) :
    (partWfull q m).toReal * γ ^ m =
      hDown m *
        (∫⁻ s in Ioc (0 : ℝ) 1, P64.leafTransform (P61.mobileOffspring q γ hq)
          (ENNReal.ofReal s) ^ m).toReal := by
  let μ := P61.mobileOffspring q γ hq
  have hmoment :
      (∫⁻ s in Ioc (0 : ℝ) 1, P64.leafTransform μ (ENNReal.ofReal s) ^ m) =
        ∑' j : ℕ, P61.forestLeafMass μ m j / ((j + 1 : ℕ) : ℝ≥0∞) := by
    have htransform (s : ℝ) :
        (∑' j : ℕ, ENNReal.ofReal s ^ j * P61.forestLeafMass μ m j) =
          P64.leafTransform μ (ENNReal.ofReal s) ^ m :=
      P64.forestLeafMass_transform hq m (ENNReal.ofReal s)
    simp_rw [← htransform]
    rw [lintegral_tsum (fun j => (show Measurable (fun s : ℝ =>
      ENNReal.ofReal s ^ j * P61.forestLeafMass μ m j) by fun_prop).aemeasurable)]
    apply tsum_congr
    intro j
    rw [lintegral_mul_const _ (by fun_prop), lintegral_unit_pow, div_eq_mul_inv, mul_comm]
  rw [T68.partWfull_eq_forestLeafMass hq hm, hmoment, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity [hq.2.2.1]),
    P61.boundary_coefficient]
  rw [zpow_neg, zpow_natCast]
  have hγ : γ ^ m ≠ 0 := (pow_pos hq.2.2.1 m).ne'
  calc
    _ = hDown m * (∑' j : ℕ, P61.forestLeafMass μ m j / ((j + 1 : ℕ) : ℝ≥0∞)).toReal *
        ((γ ^ m)⁻¹ * γ ^ m) := by ac_rfl
    _ = _ := by rw [inv_mul_cancel₀ hγ, mul_one]

/-- The Boltzmann weight of the locally largest chain, with its exponential
factor removed, decreases on positive perimeters. -/
theorem partWfull_mul_pow_antitoneOn {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) :
    AntitoneOn (fun m => (partWfull q m).toReal * γ ^ m) (Ioi (0 : ℕ)) := by
  intro m hm n hn hmn
  change (partWfull q n).toReal * γ ^ n ≤ (partWfull q m).toReal * γ ^ m
  rw [partWfull_mul_pow_eq_leaf_integral hq hm, partWfull_mul_pow_eq_leaf_integral hq hn]
  let μ := P61.mobileOffspring q γ hq
  let L : ℝ → ℝ≥0∞ := fun s => P64.leafTransform μ (ENNReal.ofReal s)
  have hL (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) : L s ≤ 1 := by
    have hs' : ENNReal.ofReal s ≤ 1 := ENNReal.ofReal_le_one.mpr hs.2
    calc
      L s ≤ P64.leafTransform μ 1 := by
        unfold L P64.leafTransform
        exact ENNReal.tsum_le_tsum fun _ => mul_le_mul_left (pow_le_pow_left' hs' _) _
      _ = 1 := P64.leafTransform_one hq
  have hfin : (∫⁻ s in Ioc (0 : ℝ) 1, L s ^ m) ≤ 1 := by
    calc
      _ ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) := by
        apply lintegral_mono_ae
        exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs => pow_le_one' (hL s hs) _
      _ = _ := by simp [Real.volume_Ioc]
  have hmoment : (∫⁻ s in Ioc (0 : ℝ) 1, L s ^ n) ≤ ∫⁻ s in Ioc (0 : ℝ) 1, L s ^ m := by
    apply lintegral_mono_ae
    exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs => pow_le_pow_right_of_le_one' (hL s hs) hmn
  exact mul_le_mul (hDown_antitone hmn)
    (ENNReal.toReal_mono (ne_of_lt (hfin.trans_lt ENNReal.one_lt_top)) hmoment)
    ENNReal.toReal_nonneg (by unfold hDown; positivity)

/-- A negative step of size `m + 1` is twice the normalized unpointed partition function
of the discarded perimeter, times `γ`. -/
theorem stepLaw_neg_succ (q : ℕ → ℝ≥0) (γ : ℝ) (m : ℕ) :
    stepLaw q γ (-(m : ℤ) - 1) = 2 * γ * ((partWfull q m).toReal * γ ^ m) := by
  rw [stepLaw, ite_eq_right (by omega : ¬ 0 ≤ -(m : ℤ) - 1),
    show (-1 - (-(m : ℤ) - 1)).toNat = m by omega,
    show -(-(m : ℤ) - 1) = ((m + 1 : ℕ) : ℤ) by omega, zpow_natCast, pow_succ]
  ring

end GrowthFragmentationMartingales.P66
