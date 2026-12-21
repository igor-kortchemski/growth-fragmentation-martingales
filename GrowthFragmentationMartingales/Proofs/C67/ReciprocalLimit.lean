/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

public section

open MeasureTheory Filter Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace GrowthFragmentationMartingales.C67

/-- Reciprocal bias with the factor needed to normalize its mass. -/
@[expose] noncomputable def reciprocalBias (ν : Measure ℝ) (m : ℝ) : Measure ℝ :=
  ν.withDensity (fun x => ENNReal.ofReal (m / x))

theorem integral_reciprocalBias {ν : Measure ℝ} {m : ℝ} (hm : 0 ≤ m)
    (hν : ∀ᵐ x ∂ν, 0 < x) (f : ℝ → ℝ) :
    ∫ x, f x ∂reciprocalBias ν m = ∫ x, (m / x) * f x ∂ν := by
  rw [reciprocalBias, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hν] with x hx
  rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg hm hx.le)]

private noncomputable def reciprocalCutoff (e : ℝ) (he : 0 < e) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => 1 / max e x)
    (continuous_const.div (continuous_const.max continuous_id)
      (fun x => (he.trans_le (le_max_left e x)).ne')) (1 / e) fun x => by
        rw [Real.norm_of_nonneg (one_div_nonneg.mpr (he.le.trans (le_max_left _ _)))]
        exact one_div_le_one_div_of_le he (le_max_left _ _)

private theorem integrable_reciprocal_of_bias_prob {ν : Measure ℝ}
    (hν : ∀ᵐ x ∂ν, 0 < x) [IsProbabilityMeasure (reciprocalBias ν 1)] :
    Integrable (fun x => 1 / x) ν := by
  have hmass : (∫⁻ x, ENNReal.ofReal (1 / x) ∂ν) = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← reciprocalBias]
    exact measure_univ
  have hi := integrable_toReal_of_lintegral_ne_top (μ := ν)
    (f := fun x => ENNReal.ofReal (1 / x)) (by fun_prop) (hmass.trans_ne ENNReal.one_ne_top)
  apply hi.congr
  filter_upwards [hν] with x hx
  exact ENNReal.toReal_ofReal (one_div_nonneg.mpr hx.le)

private theorem eventually_lt_integral_bias {ν : ProbabilityMeasure ℝ}
    {νn Pn : ℕ → ProbabilityMeasure ℝ} {P : ProbabilityMeasure ℝ} {m : ℕ → ℝ}
    (hweak : Tendsto νn atTop (𝓝 ν)) (hm : Tendsto m atTop (𝓝 1))
    (hm₀ : ∀ n, 0 ≤ m n) (hνn : ∀ n, ∀ᵐ x ∂(νn n : Measure ℝ), 0 < x)
    (hν : ∀ᵐ x ∂(ν : Measure ℝ), 0 < x)
    (hn : ∀ n, (Pn n : Measure ℝ) = reciprocalBias (νn n) (m n))
    (hP : (P : Measure ℝ) = reciprocalBias ν 1)
    (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) {l : ℝ} (hl : l < ∫ x, f x ∂(P : Measure ℝ)) :
    ∀ᶠ n in atTop, l < ∫ x, f x ∂(Pn n : Measure ℝ) := by
  let e (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have he (k : ℕ) : 0 < e k := by unfold e; positivity
  let r (k : ℕ) := reciprocalCutoff (e k) (he k)
  have hr (k : ℕ) (x : ℝ) : r k x = 1 / max (e k) x := rfl
  have hle (k : ℕ) {x : ℝ} (hx : 0 < x) : r k x ≤ 1 / x := by
    rw [hr]
    exact one_div_le_one_div_of_le hx (le_max_right _ _)
  have hfI : Integrable (fun x => 1 / x) (ν : Measure ℝ) := by
    let : IsProbabilityMeasure (reciprocalBias ν 1) := hP ▸ inferInstanceAs (IsProbabilityMeasure (P : Measure ℝ))
    exact integrable_reciprocal_of_bias_prob hν
  have ht : Tendsto (fun k => ∫ x, (r k * f) x ∂(ν : Measure ℝ)) atTop
      (𝓝 (∫ x, f x ∂(P : Measure ℝ))) := by
    rw [hP, integral_reciprocalBias zero_le_one hν]
    apply tendsto_integral_of_dominated_convergence (fun x => ‖f‖ * (1 / x))
    · exact fun k => (r k * f).continuous.aestronglyMeasurable
    · exact hfI.const_mul _
    · intro k
      filter_upwards [hν] with x hx
      change ‖r k x * f x‖ ≤ _
      rw [norm_mul, Real.norm_of_nonneg (by rw [hr]; positivity : 0 ≤ r k x), mul_comm ‖f‖]
      exact mul_le_mul (hle k hx) (f.norm_coe_le_norm x) (norm_nonneg _) (by positivity)
    · filter_upwards [hν] with x hx
      apply tendsto_const_nhds.congr'
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hx)
      filter_upwards [h] with k hk
      change (1 / x) * f x = r k x * f x
      rw [hr, max_eq_right hk.le]
  obtain ⟨k, hk⟩ := (ht.eventually (lt_mem_nhds hl)).exists
  have hconv := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak (r k * f)
  have hev := (hm.mul hconv).eventually (lt_mem_nhds (by simpa only [one_mul] using hk))
  filter_upwards [hev] with n hn'
  refine hn'.trans_le ?_
  have hi : Integrable (fun x => m n / x) (νn n : Measure ℝ) := by
    have hmass : (∫⁻ x, ENNReal.ofReal (m n / x) ∂(νn n : Measure ℝ)) = 1 := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← reciprocalBias, ← hn n]
      exact measure_univ
    have hi := integrable_toReal_of_lintegral_ne_top (μ := (νn n : Measure ℝ))
      (f := fun x => ENNReal.ofReal (m n / x)) (by fun_prop) (hmass.trans_ne ENNReal.one_ne_top)
    apply hi.congr
    filter_upwards [hνn n] with x hx
    exact ENNReal.toReal_ofReal (div_nonneg (hm₀ n) hx.le)
  rw [hn n, integral_reciprocalBias (hm₀ n) (hνn n), ← integral_const_mul]
  apply integral_mono_ae
  · exact ((r k * f).integrable (μ := (νn n : Measure ℝ))).const_mul _
  · simpa only [mul_comm] using hi.bdd_mul f.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => f.norm_coe_le_norm x)
  · filter_upwards [hνn n] with x hx
    change m n * (r k x * f x) ≤ m n / x * f x
    rw [div_eq_mul_inv, ← mul_assoc, ← one_div]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hle k hx) (hm₀ n)) (hf x)

/-- Reciprocal bias preserves weak convergence when the biases are normalized
and the normalization factors converge to one. -/
theorem tendsto_reciprocalBias {ν : ProbabilityMeasure ℝ} {νn Pn : ℕ → ProbabilityMeasure ℝ}
    {P : ProbabilityMeasure ℝ} {m : ℕ → ℝ}
    (hweak : Tendsto νn atTop (𝓝 ν)) (hm : Tendsto m atTop (𝓝 1))
    (hm₀ : ∀ n, 0 ≤ m n) (hνn : ∀ n, ∀ᵐ x ∂(νn n : Measure ℝ), 0 < x)
    (hν : ∀ᵐ x ∂(ν : Measure ℝ), 0 < x)
    (hn : ∀ n, (Pn n : Measure ℝ) = reciprocalBias (νn n) (m n))
    (hP : (P : Measure ℝ) = reciprocalBias ν 1) : Tendsto Pn atTop (𝓝 P) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let B := BoundedContinuousFunction.const ℝ ‖f‖
  have hplus (x : ℝ) : 0 ≤ (B + f) x := by
    change 0 ≤ ‖f‖ + f x
    linarith [(neg_le_abs (f x)).trans (f.norm_coe_le_norm x)]
  have hminus (x : ℝ) : 0 ≤ (B - f) x :=
    sub_nonneg.mpr ((le_abs_self (f x)).trans (f.norm_coe_le_norm x))
  have htest (M : ProbabilityMeasure ℝ) :
      (∫ x, (B + f) x ∂(M : Measure ℝ)) = ‖f‖ + ∫ x, f x ∂(M : Measure ℝ) := by
    change (∫ x, ‖f‖ + f x ∂(M : Measure ℝ)) = _
    rw [integral_add (integrable_const _) (f.integrable (μ := (M : Measure ℝ)))]
    simp
  have htest' (M : ProbabilityMeasure ℝ) :
      (∫ x, (B - f) x ∂(M : Measure ℝ)) = ‖f‖ - ∫ x, f x ∂(M : Measure ℝ) := by
    change (∫ x, ‖f‖ - f x ∂(M : Measure ℝ)) = _
    rw [integral_sub (integrable_const _) (f.integrable (μ := (M : Measure ℝ)))]
    simp
  apply tendsto_order.2
  constructor
  · intro l hl
    have ht := eventually_lt_integral_bias hweak hm hm₀ hνn hν hn hP (B + f) hplus
      (l := ‖f‖ + l) (by rw [htest]; linarith)
    exact ht.mono fun n h => by rw [htest] at h; linarith
  · intro u hu
    have ht := eventually_lt_integral_bias hweak hm hm₀ hνn hν hn hP (B - f) hminus
      (l := ‖f‖ - u) (by rw [htest']; linarith)
    exact ht.mono fun n h => by rw [htest'] at h; linarith

end GrowthFragmentationMartingales.C67
