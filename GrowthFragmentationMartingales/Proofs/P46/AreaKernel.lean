/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Defs.Spine
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GrowthFragmentationMartingales.N20

variable {Ω : Type*} [MeasurableSpace Ω]

private noncomputable def normalizedArea (A : Ω → Measure (ℕ → ℕ)) (hA : Measurable A) :
    Kernel Ω (ℕ → ℕ) :=
  ⟨fun w => (A w univ)⁻¹ • A w, by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    simp only [Measure.smul_apply, smul_eq_mul]
    exact ((Measure.measurable_coe MeasurableSet.univ).comp hA).inv.fun_mul
      ((Measure.measurable_coe hS).comp hA)⟩

private theorem isFiniteKernel_normalizedArea (A : Ω → Measure (ℕ → ℕ)) (hA : Measurable A) :
    IsFiniteKernel (normalizedArea A hA) := by
  refine ⟨1, ENNReal.one_lt_top, fun w => ?_⟩
  change ((A w univ)⁻¹ • A w) univ ≤ 1
  rw [Measure.smul_apply, smul_eq_mul]
  by_cases h0 : A w univ = 0
  · simp [h0]
  by_cases hT : A w univ = ⊤
  · simp [hT]
  rw [ENNReal.inv_mul_cancel h0 hT]

/-- A measurable area with the correct mean mass yields a joint probability law of tree and tag. -/
theorem exists_areaTiltedLaw_of_mean {μ : Measure Ω} {x q : ℝ} (hx : 0 < x)
    {A : Ω → Measure (ℕ → ℕ)} (hA : Measurable A)
    (hmean : (∫⁻ w, A w univ ∂μ) = ENNReal.ofReal (x ^ q)) :
    ∃ P : Measure (Ω × (ℕ → ℕ)), IsProbabilityMeasure P ∧ IsAreaTiltedLaw x μ q A P := by
  let M (w : Ω) := A w univ
  have hM : Measurable M := (Measure.measurable_coe MeasurableSet.univ).comp hA
  have hfin : (∫⁻ w, M w ∂μ) ≠ ⊤ := hmean.trans_ne ENNReal.ofReal_ne_top
  let := isFiniteMeasure_withDensity (f := M) hfin
  let K := normalizedArea A hA
  let : IsFiniteKernel K := isFiniteKernel_normalizedArea A hA
  let a := ENNReal.ofReal (x ^ (-q))
  let P := a • (μ.withDensity M ⊗ₘ K)
  have hmass : ∀ᵐ w ∂μ, M w ≠ ⊤ := by
    filter_upwards [ae_lt_top hM hfin] with w hw
    exact hw.ne
  have hP : IsAreaTiltedLaw x μ q A P := by
    intro S hS T hT
    rw [Measure.smul_apply, smul_eq_mul, Measure.compProd_apply_prod hS hT]
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hM (K.measurable_coe hT) hS]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hmass] with w hw
    change M w * (((M w)⁻¹ • A w) T) = A w T
    rw [Measure.smul_apply, smul_eq_mul, ← mul_assoc]
    by_cases hz : M w = 0
    · have hzero : A w T = 0 := le_antisymm ((measure_mono (subset_univ T)).trans_eq hz) bot_le
      simp [hz, hzero]
    · rw [ENNReal.mul_inv_cancel hz hw, one_mul]
  refine ⟨P, ⟨?_⟩, hP⟩
  rw [← univ_prod_univ, hP univ MeasurableSet.univ univ MeasurableSet.univ,
    Measure.restrict_univ, hmean, Real.rpow_neg hx.le, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hx q)]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hx q)).ne' ENNReal.ofReal_ne_top

end GrowthFragmentationMartingales.N20
