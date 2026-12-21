/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.KappaTheta.Continuation
public import PlanarMapsGrowthFragmentations.Limit.ExponentsKappa

@[expose] public section

open MeasureTheory Set Filter Asymptotics
open scoped Topology BigOperators

namespace GrowthFragmentationMartingales.KappaTheta

/-- A linear combination of Beta kernels, in the Mellin variable on `(0, 1)`. -/
noncomputable def betaCombination {ι : Type*} (s : Finset ι) (a c : ι → ℂ) : ℝ → ℂ :=
  (Ioo (0 : ℝ) 1).indicator fun t => ∑ i ∈ s, c i * (1 - (t : ℂ)) ^ (a i - 1)

private theorem integrableOn_beta_complex {z a : ℂ} (hz : 0 < z.re) (ha : 0 < a.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) * (1 - (t : ℂ)) ^ (a - 1)) (Ioo 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (Complex.betaIntegral_convergent hz ha)

private theorem integrable_betaCombination {ι : Type*} (s : Finset ι) (a c : ι → ℂ)
    (ha : ∀ i ∈ s, 0 < (a i).re) : Integrable (betaCombination s a c) := by
  refine (integrable_indicator_iff measurableSet_Ioo).mpr (integrable_finsetSum s fun i hi => ?_)
  have h := integrableOn_beta_complex (z := 1) (by simp) (ha i hi)
  simpa only [sub_self, Complex.cpow_zero, one_mul] using h.const_mul (c i)

private theorem mellin_betaCombination_of_re_pos {ι : Type*} (s : Finset ι) (a c : ι → ℂ)
    (ha : ∀ i ∈ s, 0 < (a i).re) {z : ℂ} (hz : 0 < z.re) :
    mellin (betaCombination s a c) z = ∑ i ∈ s, c i * Complex.betaIntegral z (a i) := by
  have heq : (fun t : ℝ => (t : ℂ) ^ (z - 1) • betaCombination s a c t) =
      (Ioo (0 : ℝ) 1).indicator fun t =>
        ∑ i ∈ s, c i * ((t : ℂ) ^ (z - 1) * (1 - (t : ℂ)) ^ (a i - 1)) := by
    funext t
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · simp only [betaCombination, indicator_of_mem ht, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · simp only [betaCombination, indicator_of_notMem ht, smul_zero]
  rw [mellin, heq, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr Ioo_subset_Ioi_self,
    integral_finsetSum _ (fun i hi => (integrableOn_beta_complex hz (ha i hi)).const_mul (c i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

/-- A quadratically compensated Beta combination can be evaluated using Gamma
functions on the entire compensated domain. Multiplication by the pole factors
keeps the identity valid at `z = 0` and `z = -1`. -/
theorem mellin_betaCombination_mul {ι : Type*} (s : Finset ι) (a c : ι → ℂ)
    (ha : ∀ i ∈ s, 0 < (a i).re)
    (hf : betaCombination s a c =O[𝓝[>] 0] fun t => t ^ (2 : ℝ))
    {z : ℂ} (hz : -2 < z.re) :
    z * (z + 1) * mellin (betaCombination s a c) z =
      Complex.Gamma (z + 2) * ∑ i ∈ s,
        c i * Complex.Gamma (a i) * (Complex.Gamma (z + a i))⁻¹ := by
  let g (w : ℂ) := Complex.Gamma (w + 2) * ∑ i ∈ s,
    c i * Complex.Gamma (a i) * (Complex.Gamma (w + a i))⁻¹
  have hg : AnalyticOnNhd ℂ g {w : ℂ | -2 < w.re} := by
    apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
    intro w hw
    have hw' : 0 < (w + 2).re := by
      norm_num [Complex.add_re]
      linarith [show -2 < w.re from hw]
    have hΓ := Complex.differentiableAt_Gamma (w + 2) (fun n hn => by
      have hh := congrArg Complex.re hn
      simp only [Complex.neg_re, Complex.natCast_re] at hh
      linarith [show (0 : ℝ) ≤ n by positivity])
    apply DifferentiableAt.differentiableWithinAt
    refine (hΓ.comp w (differentiableAt_id.add_const 2)).mul ?_
    apply DifferentiableAt.fun_sum
    intro i _
    exact ((Complex.differentiable_one_div_Gamma.differentiableAt (x := w + a i)).comp w
      (differentiableAt_id.add_const (a i))).const_mul _
  refine continue_compensated_mellin (integrable_betaCombination s a c ha).integrableOn.locallyIntegrableOn
    hf (fun t ht => indicator_of_notMem (fun h => h.2.not_ge ht) _) hg ?_ hz
  intro w hw
  have hw₀ : w ≠ 0 := by
    intro he
    simp [he] at hw
  have hw₁ : w + 1 ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp at h
    linarith
  dsimp only [g]
  rw [mellin_betaCombination_of_re_pos s a c ha hw,
    show w + 2 = (w + 1) + 1 by ring, Complex.Gamma_add_one _ hw₁,
    Complex.Gamma_add_one _ hw₀, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Complex.betaIntegral_eq_Gamma_mul_div w (a i) hw (ha i hi), div_eq_mul_inv]
  ring

private theorem one_sub_cpow_remainder_isBigO (r : ℝ) :
    (fun t : ℝ => (1 - (t : ℂ)) ^ (r : ℂ) - 1 + (r : ℂ) * t) =O[𝓝[>] 0]
      (fun t => t ^ (2 : ℝ)) := by
  refine IsBigO.of_bound (4 * r ^ 2 + 2 * |r|) ?_
  let d : ℝ := min (1 / 2) (1 / (2 * (|r| + 1)))
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, t < d :=
    (eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_mem_nhdsWithin, he] with t ht ht'
  have ht₀ : 0 < t := ht
  have ht₁ : 1 / 2 ≤ 1 - t := by linarith [ht'.trans_le (min_le_left _ _)]
  have ht₂ : 1 - t ≤ 1 := by linarith
  have hlog := PlanarMapsGrowthFragmentations.K2.abs_log_le_two_sub ht₁ ht₂
  have hbound : |r * Real.log (1 - t)| ≤ 1 := by
    rw [abs_mul]
    have hlt : t < 1 / (2 * (|r| + 1)) := ht'.trans_le (min_le_right _ _)
    have hm := (lt_div_iff₀ (show 0 < 2 * (|r| + 1) by positivity)).mp hlt
    calc
      _ ≤ |r| * (2 * (1 - (1 - t))) := mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
      _ ≤ 1 := by nlinarith
  have h := PlanarMapsGrowthFragmentations.K2.abs_psi_remainder_general ht₁ ht₂ hbound
  rw [sub_sub_cancel] at h
  have hcast : (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, ← Complex.ofReal_cpow (show 0 ≤ 1 - t by linarith), ← Complex.ofReal_one,
    ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_eq_abs, Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _)]
  exact h

/-- Cancellation of the constant and linear terms supplies the quadratic estimate
required for the compensated Beta integral. -/
theorem betaCombination_isBigO_of_cancellations {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (c : ι → ℂ) (h₀ : ∑ i ∈ s, c i = 0)
    (h₁ : ∑ i ∈ s, c i * ((a i : ℂ) - 1) = 0) :
    betaCombination s (fun i => (a i : ℂ)) c =O[𝓝[>] 0] fun t => t ^ (2 : ℝ) := by
  have hsum : (fun t : ℝ => ∑ i ∈ s, c i *
      ((1 - (t : ℂ)) ^ ((a i : ℂ) - 1) - 1 + ((a i : ℂ) - 1) * t)) =O[𝓝[>] 0]
        (fun t => t ^ (2 : ℝ)) := by
    apply IsBigO.fun_sum
    intro i _
    simpa only [Complex.ofReal_sub, Complex.ofReal_one] using
      (one_sub_cpow_remainder_isBigO (a i - 1)).const_mul_left (c i)
  have h₁' : ∑ i ∈ s, c i * (a i : ℂ) = 0 := by
    simpa only [mul_sub, mul_one, Finset.sum_sub_distrib, h₀, sub_zero] using h₁
  refine hsum.congr' ?_ (Filter.EventuallyEq.rfl)
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with t ht₀ ht₁
  rw [betaCombination, indicator_of_mem (mem_Ioo.mpr ⟨ht₀, ht₁⟩)]
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, h₀, h₁', zero_mul, sub_zero, add_zero]


private theorem betaCombination_real_integrand {ι : Type*} (s : Finset ι)
    (a c : ι → ℝ) (b : ℝ) :
    (fun t : ℝ => (t : ℂ) ^ ((b : ℂ) - 1) •
      betaCombination s (fun i => (a i : ℂ)) (fun i => (c i : ℂ)) t) =
      (Ioo (0 : ℝ) 1).indicator fun t =>
        ((t ^ (b - 1) * ∑ i ∈ s, c i * (1 - t) ^ (a i - 1) : ℝ) : ℂ) := by
  funext t
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · simp only [betaCombination, indicator_of_mem ht, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_sum]
    rw [Complex.ofReal_cpow ht.1.le, Complex.ofReal_sub, Complex.ofReal_one]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le)]
    push_cast
    rfl
  · simp only [betaCombination, indicator_of_notMem ht, smul_zero]

private theorem mellin_betaCombination_real_eq_integral {ι : Type*} (s : Finset ι)
    (a c : ι → ℝ) (b : ℝ) :
    mellin (betaCombination s (fun i => (a i : ℂ)) (fun i => (c i : ℂ))) (b : ℂ) =
      ((∫ t in Ioo (0 : ℝ) 1, t ^ (b - 1) * ∑ i ∈ s, c i * (1 - t) ^ (a i - 1) : ℝ) : ℂ) := by
  rw [mellin, betaCombination_real_integrand, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr Ioo_subset_Ioi_self, integral_complex_ofReal]
/-- A quadratically compensated Beta combination is integrable even at the
parameters where the separate Gamma terms have poles. -/
theorem integrableOn_compensated_beta {ι : Type*} (s : Finset ι) (a c : ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) (h₀ : ∑ i ∈ s, c i = 0)
    (h₁ : ∑ i ∈ s, c i * (a i - 1) = 0) {b : ℝ} (hb : -2 < b) :
    IntegrableOn (fun t : ℝ => t ^ (b - 1) * ∑ i ∈ s, c i * (1 - t) ^ (a i - 1)) (Ioo 0 1) := by
  let f := betaCombination s (fun i => (a i : ℂ)) (fun i => (c i : ℂ))
  have hi : Integrable f := integrable_betaCombination _ _ _ (by simpa using ha)
  have ht : f =O[atTop] fun t => t ^ (-(b + 1)) := by
    refine IsBigO.of_bound 0 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hzero : f t = 0 := indicator_of_notMem
      (show t ∉ Ioo (0 : ℝ) 1 from fun hx => hx.2.not_ge ht) _
    rw [hzero, norm_zero, zero_mul]
  have hf : f =O[𝓝[>] 0] fun t => t ^ (2 : ℝ) :=
    betaCombination_isBigO_of_cancellations s a (fun i => (c i : ℂ))
      (by exact_mod_cast h₀) (by exact_mod_cast h₁)
  have hh : MellinConvergent f (b : ℂ) := mellinConvergent_of_isBigO_rpow (b := -2)
    hi.integrableOn.locallyIntegrableOn ht (by simp) (by simpa only [neg_neg] using hf)
    (by simpa using hb)
  dsimp only [MellinConvergent, f] at hh
  rw [betaCombination_real_integrand, IntegrableOn, integrable_indicator_iff measurableSet_Ioo,
    IntegrableOn, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr Ioo_subset_Ioi_self] at hh
  have hh' := hh.re
  change Integrable (fun x => ((↑(x ^ (b - 1) * ∑ i ∈ s, c i * (1 - x) ^ (a i - 1)) : ℂ).re))
    (volume.restrict (Ioo 0 1)) at hh'
  unfold IntegrableOn
  simpa only [Complex.ofReal_re] using hh'


/-- Evaluation of a compensated combination of real powers on the Beta interval. -/
theorem integral_compensated_beta {ι : Type*} (s : Finset ι) (a c : ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) (h₀ : ∑ i ∈ s, c i = 0)
    (h₁ : ∑ i ∈ s, c i * (a i - 1) = 0)
    {b : ℝ} (hb : -2 < b) (hb₀ : b ≠ 0) (hb₁ : b ≠ -1) :
    ∫ t in Ioo (0 : ℝ) 1, t ^ (b - 1) * ∑ i ∈ s, c i * (1 - t) ^ (a i - 1) =
      Real.Gamma b * ∑ i ∈ s, c i * Real.Gamma (a i) * (Real.Gamma (b + a i))⁻¹ := by
  have hc := mellin_betaCombination_mul s (fun i => (a i : ℂ)) (fun i => (c i : ℂ))
    (fun i hi => by simpa using ha i hi)
    (betaCombination_isBigO_of_cancellations s a (fun i => (c i : ℂ))
      (by exact_mod_cast h₀) (by exact_mod_cast h₁))
    (z := (b : ℂ)) (by simpa using hb)
  rw [mellin_betaCombination_real_eq_integral, ← (by norm_num : ((2 : ℝ) : ℂ) = 2), ← Complex.ofReal_add,
    Complex.Gamma_ofReal] at hc
  have he : b + 1 ≠ 0 := by
    intro he
    exact hb₁ (by linarith)
  have hc' : b * (b + 1) *
      (∫ t in Ioo (0 : ℝ) 1, t ^ (b - 1) * ∑ i ∈ s, c i * (1 - t) ^ (a i - 1)) =
      Real.Gamma (b + 2) * ∑ i ∈ s, c i * Real.Gamma (a i) * (Real.Gamma (b + a i))⁻¹ := by
    apply Complex.ofReal_injective
    push_cast
    simpa only [← Complex.ofReal_add, Complex.Gamma_ofReal] using hc
  rw [show b + 2 = (b + 1) + 1 by ring, Real.Gamma_add_one he, Real.Gamma_add_one hb₀] at hc'
  apply mul_left_cancel₀ (mul_ne_zero hb₀ he)
  rw [hc']
  ring

end GrowthFragmentationMartingales.KappaTheta
