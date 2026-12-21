/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P41.DaughterWeights
public import Mathlib.Probability.Kernel.WithDensity

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N20

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}

/-- The density of the fresh driver and selected daughter relative to the ordinary driver law
and counting measure. A missing parent uses the ordinary driver and a fixed daughter index. -/
noncomputable def daughterSelectionDensity (hξ : IsDriver c ξ ζ μ) (α q x : ℝ)
    (p : Ω × ℕ) : ℝ≥0∞ :=
  if 0 < x then (ENNReal.ofReal (x ^ q))⁻¹ *
    daughterBirthWeight α q x (N4.driverPath hξ p.1, ζ p.1) p.2
  else if p.2 = 0 then 1 else 0

theorem measurable_daughterSelectionDensity (hξ : IsDriver c ξ ζ μ) (α q : ℝ) :
    Measurable (Function.uncurry (daughterSelectionDensity hξ α q)) := by
  have hd : Measurable (fun p : ℝ × (Ω × ℕ) =>
      daughterBirthWeight α q p.1 (N4.driverPath hξ p.2.1, ζ p.2.1) p.2.2) :=
    (measurable_daughterBirthWeight α q).comp <|
      measurable_fst.prodMk (((N4.measurable_driverPath hξ).prodMk hξ.measurable_lifetime
        |>.comp measurable_snd.fst).prodMk measurable_snd.snd)
  exact ((show Measurable (fun p : ℝ × (Ω × ℕ) => (ENNReal.ofReal (p.1 ^ q))⁻¹) by
    fun_prop).mul hd).ite (measurableSet_lt measurable_const measurable_fst)
    (measurable_const.ite (measurableSet_eq_fun measurable_snd.snd measurable_const) measurable_const)

/-- Jointly reveal the selected parent's fresh driver and the next tag index. -/
noncomputable def daughterSelectionKernel (hξ : IsDriver c ξ ζ μ) (α q : ℝ) :
    Kernel ℝ (Ω × ℕ) :=
  letI := hξ.isProbabilityMeasure
  (Kernel.const ℝ (μ.prod Measure.count)).withDensity (daughterSelectionDensity hξ α q)

theorem daughterSelectionKernel_apply (hξ : IsDriver c ξ ζ μ) (α q x : ℝ) :
    daughterSelectionKernel hξ α q x =
      (μ.prod Measure.count).withDensity (daughterSelectionDensity hξ α q x) := by
  let := hξ.isProbabilityMeasure
  rw [daughterSelectionKernel, Kernel.withDensity_apply _ (measurable_daughterSelectionDensity hξ α q)]
  rfl

/-- The ranked daughter mean at a root normalizes the one-step selection kernel. -/
theorem isMarkovKernel_daughterSelectionKernel (hξ : IsDriver c ξ ζ μ) (α : ℝ)
    {q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) :
    IsMarkovKernel (daughterSelectionKernel hξ α q) := by
  let := hξ.isProbabilityMeasure
  constructor
  intro x
  constructor
  rw [daughterSelectionKernel_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hm := (measurable_daughterSelectionDensity hξ α q).of_uncurry_left (x := x)
  rw [lintegral_prod _ hm.aemeasurable]
  simp_rw [lintegral_count]
  by_cases hx : 0 < x
  · simp only [daughterSelectionDensity, hx, ite_true, ENNReal.tsum_mul_left]
    rw [lintegral_const_mul' _ _ (by simp [ENNReal.ofReal_eq_zero, Real.rpow_pos_of_pos hx]),
      lintegral_tsum_daughterBirthWeight hξ hq hneg hx]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hx q)).ne'
      ENNReal.ofReal_ne_top
  · simp [daughterSelectionDensity, hx]

/-- The selected parent's weight cancels the normalization, leaving the daughter's weight. -/
theorem birthWeight_mul_daughterSelectionDensity (hξ : IsDriver c ξ ζ μ) (α q x : ℝ)
    (p : Ω × ℕ) :
    birthWeight q x * daughterSelectionDensity hξ α q x p =
      daughterBirthWeight α q x (N4.driverPath hξ p.1, ζ p.1) p.2 := by
  by_cases hx : 0 < x
  · simp only [birthWeight, daughterSelectionDensity, hx, ite_true, ← mul_assoc]
    rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hx q)).ne'
      ENNReal.ofReal_ne_top, one_mul]
  · have hzero : cellProcess α x (ξ p.1) (ζ p.1) = fun _ => 0 := by
      funext t
      simp [cellProcess, hx]
    have hnone : ¬ ∃ t, IsRankedNegJump (fun _ => 0) p.2 t := by
      rintro ⟨t, ht⟩
      simpa [negJump] using ht.1
    simp [birthWeight, hx, daughterBirthWeight, N4.driverPath, hzero, negJumpSize, hnone]

end GrowthFragmentationMartingales.N20
