/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Probability.Independence.Integration

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GrowthFragmentationMartingales.N19

/-- Hölder's inequality for a countable sum with nonnegative weights. -/
theorem rpow_tsum_mul_le {ι : Type*} [Countable ι] (a b : ι → ℝ≥0∞)
    {p : ℝ} (hp : 1 < p) :
    (∑' i, a i * b i) ^ p ≤ (∑' i, a i) ^ (p - 1) * (∑' i, a i * b i ^ p) := by
  let : MeasurableSpace ι := ⊤
  let : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have ha : Measurable a := fun _ _ => trivial
  have hb : Measurable b := fun _ _ => trivial
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h₁ : 0 ≤ 1 - p⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hp.le)
  have h₂ : (1 - p⁻¹) * p = p - 1 := by rw [sub_mul, one_mul, inv_mul_cancel₀ hp0.ne']
  have hh := ENNReal.lintegral_mul_norm_pow_le (μ := Measure.count)
    ha.aemeasurable (ha.mul (hb.pow_const p)).aemeasurable h₁ (inv_nonneg.mpr hp0.le)
    (sub_add_cancel 1 p⁻¹)
  have hpoint (i : ι) : a i ^ (1 - p⁻¹) * (a i * b i ^ p) ^ p⁻¹ = a i * b i := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp0.le), ← ENNReal.rpow_mul,
      mul_inv_cancel₀ hp0.ne', ENNReal.rpow_one, ← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ h₁
        (inv_nonneg.mpr hp0.le), sub_add_cancel, ENNReal.rpow_one]
  simpa only [Pi.mul_apply, hpoint, lintegral_count, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    ← ENNReal.rpow_mul, h₂, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one] using
    ENNReal.rpow_le_rpow hh hp0.le

/-- A uniform moment bound for independent marks transfers to their weighted sum. The marks
may depend on each other. Each mark is independent of the total weight times its own weight. -/
theorem lintegral_rpow_weighted_sum_le {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} {a b : ι → Ω → ℝ≥0∞} {p : ℝ} (hp : 1 < p)
    (ha : ∀ i, Measurable (a i)) (hb : ∀ i, Measurable (b i)) {K : ℝ≥0∞}
    (hmark : ∀ i, (∫⁻ w, b i w ^ p ∂μ) ≤ K)
    (hindep : ∀ i, IndepFun (fun w => (∑' j, a j w) ^ (p - 1) * a i w) (b i) μ) :
    (∫⁻ w, (∑' i, a i w * b i w) ^ p ∂μ) ≤ K * ∫⁻ w, (∑' i, a i w) ^ p ∂μ := by
  let A (w : Ω) : ℝ≥0∞ := ∑' i, a i w
  have hA : Measurable A := Measurable.tsum ha
  have hm (i : ι) : Measurable (fun w => A w ^ (p - 1) * a i w) :=
    (hA.pow_const _).mul (ha i)
  have hpow : Measurable (fun z : ℝ≥0∞ => z ^ p) := measurable_id.pow_const _
  calc
    _ ≤ ∫⁻ w, A w ^ (p - 1) * ∑' i, a i w * b i w ^ p ∂μ :=
      lintegral_mono fun w => rpow_tsum_mul_le (a · w) (b · w) hp
    _ = ∑' i, ∫⁻ w, (A w ^ (p - 1) * a i w) * b i w ^ p ∂μ := by
      simp_rw [← ENNReal.tsum_mul_left, ← mul_assoc]
      exact lintegral_tsum fun i => ((hm i).mul ((hb i).pow_const _)).aemeasurable
    _ ≤ ∑' i, (∫⁻ w, A w ^ (p - 1) * a i w ∂μ) * K := by
      refine ENNReal.tsum_le_tsum fun i => ?_
      rw [show (∫⁻ w, (A w ^ (p - 1) * a i w) * b i w ^ p ∂μ) = _ from
        lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hm i) ((hb i).pow_const _)
        ((hindep i).comp measurable_id hpow)]
      gcongr
      exact hmark i
    _ = _ := by
      rw [ENNReal.tsum_mul_right, ← lintegral_tsum (fun i => (hm i).aemeasurable), mul_comm K]
      simp_rw [ENNReal.tsum_mul_left]
      congr 1
      apply lintegral_congr
      intro w
      change A w ^ (p - 1) * A w = A w ^ p
      calc
        _ = A w ^ (p - 1) * A w ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
        _ = _ := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hp.le) zero_le_one, sub_add_cancel]

end GrowthFragmentationMartingales.N19
