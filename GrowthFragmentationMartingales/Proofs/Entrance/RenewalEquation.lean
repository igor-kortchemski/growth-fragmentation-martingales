/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.KeyRenewal

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open BGW.Probability (convPow convPow_zero convPow_succ renewalMeasure)

namespace GrowthFragmentationMartingales.N17

private noncomputable def expWeight (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-x))

private theorem measurable_expWeight : Measurable expWeight :=
  ENNReal.measurable_ofReal.comp (by fun_prop)

private theorem lintegral_expWeight_convPow (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (n : ℕ) :
    ∫⁻ x, expWeight x ∂convPow ν n = (∫⁻ x, expWeight x ∂ν) ^ n := by
  have hmul (x y : ℝ) : expWeight (x + y) = expWeight x * expWeight y := by
    rw [expWeight, neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rfl
  induction n with
  | zero => simp [convPow_zero, expWeight]
  | succ n ih =>
      rw [convPow_succ, Measure.lintegral_conv measurable_expWeight]
      simp_rw [hmul, lintegral_const_mul _ measurable_expWeight]
      rw [lintegral_mul_const _ measurable_expWeight, ih, pow_succ]

private theorem lintegral_expWeight_lt_one (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Ioi 0)ᶜ = 0) : (∫⁻ x, expWeight x ∂ν) < 1 := by
  have hpos : ∀ᵐ y ∂ν, 0 < y := hν
  have hlt : ∀ᵐ x ∂ν, expWeight x < 1 := hpos.mono fun x hx =>
    ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx))
  have hle : (∫⁻ x, expWeight x ∂ν) ≤ 1 := by
    simpa using (lintegral_mono_ae (hlt.mono fun _ h => h.le))
  have hνne : ν ≠ 0 := by
    intro h
    have hp := measure_univ (μ := ν)
    simp [h] at hp
  simpa using lintegral_strict_mono (μ := ν) (f := expWeight) (g := fun _ => 1)
    hνne measurable_const.aemeasurable (ne_top_of_le_ne_top (by simp) hle) hlt

/-- A bounded one-sided solution of the positive-step renewal equation equals the
renewal convolution. Iteration leaves a remainder bounded by a geometric
Laplace estimate on the convolution powers. -/
theorem eq_renewalConvolution_of_equation (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Ioi 0)ᶜ = 0) {f k : ℝ → ℝ≥0∞} (hf : Measurable f) (hk : Measurable k)
    (hbound : ∀ x, f x ≤ 1) (hneg : ∀ x < 0, f x = 0)
    (heq : ∀ r, f r = k r + ∫⁻ h, f (r - h) ∂ν) (r : ℝ) :
    f r = ∫⁻ h, k (r - h) ∂renewalMeasure ν := by
  let R (n : ℕ) := ∫⁻ h, f (r - h) ∂convPow ν n
  let K (n : ℕ) := ∫⁻ h, k (r - h) ∂convPow ν n
  have hR (n : ℕ) : R n = K n + R (n + 1) := by
    unfold R K
    conv_lhs => arg 2; intro h; rw [heq]
    have hkm : Measurable (fun h => k (r - h)) := hk.comp (measurable_const.sub measurable_id)
    have hfm : Measurable (fun h => f (r - h)) := hf.comp (measurable_const.sub measurable_id)
    rw [lintegral_add_left hkm, convPow_succ, Measure.lintegral_conv hfm]
    simp_rw [sub_sub]
  have hsum (n : ℕ) : f r = (∑ i ∈ Finset.range n, K i) + R n := by
    induction n with
    | zero => simp [R, convPow_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, add_assoc, ← hR, ← ih]
  let q := ∫⁻ x, expWeight x ∂ν
  have hq : q < 1 := lintegral_expWeight_lt_one ν hν
  have hrem (n : ℕ) : R n ≤ ENNReal.ofReal (Real.exp r) * q ^ n := by
    rw [← lintegral_expWeight_convPow ν n, ← lintegral_const_mul _ measurable_expWeight]
    apply lintegral_mono
    intro u
    change f (r - u) ≤ ENNReal.ofReal (Real.exp r) * expWeight u
    by_cases hu : u ≤ r
    · refine (hbound _).trans ?_
      rw [expWeight, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
        ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith))
    · rw [hneg _ (sub_neg.mpr (lt_of_not_ge hu))]
      exact zero_le
  have hgeom : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp r) * q ^ n) atTop (𝓝 0) := by
    have H := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Real.exp r))
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq) (Or.inr ENNReal.ofReal_ne_top)
    simpa only [mul_zero] using H
  have htR : Tendsto R atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom (fun _ => zero_le) hrem
  have htK := (ENNReal.summable (f := K)).hasSum.tendsto_sum_nat
  have ht : Tendsto (fun n => (∑ i ∈ Finset.range n, K i) + R n) atTop (𝓝 (f r)) :=
    tendsto_const_nhds.congr (fun n => hsum n)
  have heq' : f r = ∑' n, K n := by
    simpa only [add_zero] using tendsto_nhds_unique ht (htK.add htR)
  rw [renewalMeasure, lintegral_sum_measure]
  exact heq'


/-- A fixed upper bound on the height of a succession of positive renewal
steps has geometrically vanishing probability as the number of steps grows. -/
theorem exists_geom_convPow_Iic (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Ioi 0)ᶜ = 0) :
    ∃ q : ℝ≥0∞, q < 1 ∧ ∀ (r : ℝ) (n : ℕ),
      convPow ν n (Iic r) ≤ ENNReal.ofReal (Real.exp r) * q ^ n := by
  refine ⟨∫⁻ x, expWeight x ∂ν, lintegral_expWeight_lt_one ν hν, fun r n => ?_⟩
  rw [← lintegral_expWeight_convPow ν n, ← lintegral_const_mul _ measurable_expWeight]
  rw [← setLIntegral_one, ← lintegral_indicator measurableSet_Iic]
  apply lintegral_mono
  intro u
  change (Iic r).indicator (fun _ => (1 : ℝ≥0∞)) u ≤ ENNReal.ofReal (Real.exp r) * expWeight u
  by_cases hu : u ∈ Iic r
  · rw [indicator_of_mem hu, expWeight, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← Real.exp_add, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (sub_nonneg.mpr hu))
  · rw [indicator_of_notMem hu]
    exact zero_le

end GrowthFragmentationMartingales.N17
