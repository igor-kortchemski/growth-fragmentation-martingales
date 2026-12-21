/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.StableBias
public import GrowthFragmentationMartingales.Proofs.C67.ReciprocalLimit
public import Mathlib.Analysis.SpecialFunctions.Sqrt

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace GrowthFragmentationMartingales.C67

private noncomputable def endpointTail (t : ℝ) : ℝ :=
  (1 + Real.sqrt (2 * t)) * Real.exp (-Real.sqrt (2 * t))

private theorem integral_endpointLaplace {z : ℝ} (hz : 0 < z) :
    (∫ t in Ioi z, Real.exp (-Real.sqrt (2 * t))) = endpointTail z := by
  let F (u : ℝ) := -((1 + u) * Real.exp (-u))
  have hd (t : ℝ) (ht : t ∈ Ici z) : HasDerivAt (fun t => -endpointTail t)
      (Real.exp (-Real.sqrt (2 * t))) t := by
    have hu : 0 < 2 * t := mul_pos two_pos (hz.trans_le ht)
    let u := Real.sqrt (2 * t)
    have hu₀ : 0 < u := Real.sqrt_pos.mpr hu
    have hF : HasDerivAt F (u * Real.exp (-u)) u := by
      convert (((hasDerivAt_id u).const_add 1).mul (hasDerivAt_id u).neg.exp).neg using 1
      · rfl
      · change u * Real.exp (-u) = -(1 * Real.exp (-u) + (1 + u) * (Real.exp (-u) * -1))
        ring
    have hs : HasDerivAt (fun t => Real.sqrt (2 * t)) (1 / u) t := by
      have hh := (Real.hasDerivAt_sqrt hu.ne').comp t ((hasDerivAt_id t).const_mul 2)
      convert hh using 1
      · rfl
      · change 1 / u = 1 / (2 * u) * (2 * 1)
        field_simp
    have hh := hF.comp t hs
    change HasDerivAt (fun t => F (Real.sqrt (2 * t))) _ t
    rw [mul_comm u, mul_assoc, mul_one_div_cancel hu₀.ne', mul_one] at hh
    exact hh
  have hlimU : Tendsto (fun u : ℝ => (1 + u) * Real.exp (-u)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.add (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
    simpa only [zero_add, pow_one, add_mul, one_mul] using h
  have hsqrt := Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hlim : Tendsto (fun t => -endpointTail t) atTop (𝓝 0) := by
    simpa [endpointTail, Function.comp_def] using (hlimU.comp hsqrt).neg
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun t _ => Real.exp_nonneg _) hlim
  simpa only [zero_sub, neg_neg] using h

private theorem lintegral_exponential_tail (z x : ℝ) (hx : 0 < x) :
    ∫⁻ t in Ioi z, ENNReal.ofReal (Real.exp (-(t * x))) =
      ENNReal.ofReal (Real.exp (-(z * x)) / x) := by
  have he : (∫ t in Ioi z, Real.exp (-(t * x))) = Real.exp (-(z * x)) / x := by
    simpa only [neg_mul, mul_comm x, neg_neg, div_neg, neg_div] using
      integral_exp_mul_Ioi (a := -x) (neg_lt_zero.mpr hx) z
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-(t * x))) (Ioi z) := by
    by_contra hn
    rw [integral_undef hn] at he
    exact (div_pos (Real.exp_pos _) hx).ne' he.symm
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => Real.exp_nonneg _), he]

/-- At index one half the reciprocal-biased stable law has the transform
obtained from the critical triangulation disks. -/
theorem integral_reciprocalBias_half_laplace {ρ : Measure ℝ}
    (hρ : IsPositiveStable (1 / 2) ρ) {z : ℝ} (hz : 0 < z) :
    (∫ x, Real.exp (-(z * x)) ∂reciprocalBias ρ 1) =
      (1 + Real.sqrt (2 * z)) * Real.exp (-Real.sqrt (2 * z)) := by
  let := hρ.1
  have hp : ∀ᵐ x ∂ρ, 0 < x := by
    rw [ae_iff]
    simpa only [not_lt, Iic] using hρ.2.1
  have hl (t : ℝ) (ht : 0 ≤ t) :
      ∫ x, Real.exp (-(t * x)) ∂ρ = Real.exp (-Real.sqrt (2 * t)) := by
    have hG : Real.Gamma (1 + 1 / (1 / 2)) = 2 := by
      rw [show (1 + 1 / (1 / 2) : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num,
        Real.Gamma_nat_eq_factorial]
      norm_num
    simpa only [hG, Real.sqrt_eq_rpow] using hρ.2.2 t ht
  let τ : Measure ℝ := volume.restrict (Ioi z)
  have he : (∫⁻ x, ENNReal.ofReal (Real.exp (-(z * x)) / x) ∂ρ) =
      ENNReal.ofReal (endpointTail z) := by
    calc
      _ = ∫⁻ x, ∫⁻ t, ENNReal.ofReal (Real.exp (-(t * x))) ∂τ ∂ρ := by
        apply lintegral_congr_ae
        exact hp.mono fun x hx => (lintegral_exponential_tail z x hx).symm
      _ = ∫⁻ t, ∫⁻ x, ENNReal.ofReal (Real.exp (-(t * x))) ∂ρ ∂τ :=
        lintegral_lintegral_swap (by fun_prop)
      _ = ∫⁻ t, ENNReal.ofReal (Real.exp (-Real.sqrt (2 * t))) ∂τ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
        have h := hl t (hz.trans ht).le
        have hi : Integrable (fun x => Real.exp (-(t * x))) ρ := by
          by_contra hn
          rw [integral_undef hn] at h
          exact (Real.exp_ne_zero _) h.symm
        rw [← ofReal_integral_eq_lintegral_ofReal hi
          (Eventually.of_forall fun _ => Real.exp_nonneg _), h]
      _ = _ := by
        have h := integral_endpointLaplace hz
        have hi : Integrable (fun t => Real.exp (-Real.sqrt (2 * t))) τ := by
          by_contra hn
          rw [integral_undef hn] at h
          exact (mul_pos (by positivity) (Real.exp_pos _) : 0 < endpointTail z).ne' h.symm
        rw [← ofReal_integral_eq_lintegral_ofReal hi
          (Eventually.of_forall fun _ => Real.exp_nonneg _), h]
  rw [integral_reciprocalBias zero_le_one hp]
  simp_rw [one_div_mul_eq_div]
  have hm : Measurable (fun x : ℝ => Real.exp (-(z * x)) / x) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id).neg).div measurable_id
  rw [integral_eq_lintegral_of_nonneg_ae (hp.mono fun _ hx =>
    div_nonneg (Real.exp_nonneg _) hx.le) hm.aestronglyMeasurable, he,
    ENNReal.toReal_ofReal (by unfold endpointTail; positivity)]
  rfl

end GrowthFragmentationMartingales.C67
