/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.ProfileLimits
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GrowthFragmentationMartingales.P52

/-- The Beta kernel obtained by mapping a ratio in (0,1) to its negative logarithm. -/
noncomputable def betaLogKernel (a b t : ℝ) : ℝ :=
  Real.exp (-a * t) * (1 - Real.exp (-t)) ^ (b - 1)

private theorem image_neg_log_unit :
    (fun u : ℝ => -Real.log u) '' Ioo 0 1 = Ioi 0 := by
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact neg_pos.mpr (Real.log_neg hu.1 hu.2)
  · intro ht
    have ht' : 0 < t := ht
    refine ⟨Real.exp (-t), ⟨Real.exp_pos _, ?_⟩, ?_⟩
    · exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht')
    · change -Real.log (Real.exp (-t)) = t
      rw [Real.log_exp, neg_neg]

private theorem integral_neg_log (f : ℝ → ℝ) :
    ∫ t in Ioi (0 : ℝ), f t =
      ∫ u in Ioo (0 : ℝ) 1, u⁻¹ * f (-Real.log u) := by
  rw [← image_neg_log_unit]
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ => -Real.log x) (-u⁻¹) (Ioo 0 1) u :=
    fun u hu => (Real.hasDerivAt_log hu.1.ne').neg.hasDerivWithinAt
  have hinj : InjOn (fun x : ℝ => -Real.log x) (Ioo 0 1) :=
    fun u hu v hv he => Real.log_injOn_pos hu.1 hv.1 (neg_injective he)
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  dsimp only
  rw [smul_eq_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr hu.1.le)]

/-- The logarithmic Beta kernel's one-sided Laplace transform. -/
theorem integral_betaLogKernel {a b z : ℝ} (ha : z < a) (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), Real.exp (z * t) * betaLogKernel a b t =
      Real.Gamma (a - z) * Real.Gamma b / Real.Gamma (a - z + b) := by
  rw [integral_neg_log, ← KappaTheta.integral_beta_rpow (sub_pos.mpr ha) hb]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  unfold betaLogKernel
  dsimp only
  rw [neg_neg, Real.exp_log hu.1, show z * -Real.log u = Real.log u * -z by ring,
    show -a * -Real.log u = Real.log u * a by ring,
    ← Real.rpow_def_of_pos hu.1, ← Real.rpow_def_of_pos hu.1, ← Real.rpow_neg_one]
  have he : u ^ (a - z - 1) = u ^ (-1 : ℝ) * u ^ (-z) * u ^ a := by
    rw [← Real.rpow_add hu.1, ← Real.rpow_add hu.1]
    congr 1
    ring
  rw [he]
  ring

/-- The factorization of eq:phiplus as a product of the two logarithmic Beta transforms. -/
theorem hyperPhi_eq_logTransforms_on_strip {β γ h z : ℝ} (hh : h < 1)
    (hγ : γ < 1) (hz : z ∈ Ioo (-(β + h)) γ) :
    hyperPhi β γ h z =
      z * (β + z) / (Real.Gamma (1 - γ) * Real.Gamma (1 - h)) *
        (∫ t in Ioi (0 : ℝ), Real.exp (z * t) * betaLogKernel γ (1 - γ) t) *
        (∫ t in Ioi (0 : ℝ), Real.exp (-z * t) * betaLogKernel (β + h) (1 - h) t) := by
  have ha : 0 < β + h + z := by linarith [hz.1]
  rw [hyperPhi_eq_beta_integrals_on_strip hγ hh hz.2 ha, integral_betaLogKernel hz.2 (sub_pos.mpr hγ),
    integral_betaLogKernel (a := β + h) (z := -z) (by linarith [hz.1]) (sub_pos.mpr hh),
    show -γ = 1 - γ - 1 by ring, show -h = 1 - h - 1 by ring,
    KappaTheta.integral_beta_rpow (sub_pos.mpr hz.2) (sub_pos.mpr hγ),
    KappaTheta.integral_beta_rpow ha (sub_pos.mpr hh), sub_neg_eq_add]

/-- The factorization of eq:phiplus as a product of the two logarithmic Beta transforms. -/
theorem hyperPhi_eq_logTransforms {β γ h z : ℝ} (hβ : 0 < β) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hγ : γ < 1) (hz : z ∈ Ioo 0 γ) :
    hyperPhi β γ h z =
      z * (β + z) / (Real.Gamma (1 - γ) * Real.Gamma (1 - h)) *
        (∫ t in Ioi (0 : ℝ), Real.exp (z * t) * betaLogKernel γ (1 - γ) t) *
        (∫ t in Ioi (0 : ℝ), Real.exp (-z * t) * betaLogKernel (β + h) (1 - h) t) :=
  hyperPhi_eq_logTransforms_on_strip hh.2 hγ ⟨by linarith [hh.1, hz.1], hz.2⟩

/-- The negative-side convolution of the logarithmic Beta kernels occurring in eq:phiplus. -/
noncomputable def negativeBetaConvolution (β γ h y : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), betaLogKernel γ (1 - γ) t * betaLogKernel (β + h) (1 - h) (t - y)

/-- The ratio-coordinate formula for the convolution of two logarithmic Beta kernels. -/
theorem integral_product_betaLogKernel_eq_profile {a b p d y : ℝ} :
    (∫ t in Ioi (0 : ℝ), betaLogKernel a b t * betaLogKernel p (1 - d) (t - y)) =
      Real.exp (p * y) * betaProfile (p + a) b d (Real.exp y) := by
  rw [integral_neg_log, betaProfile, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  unfold betaLogKernel
  have ha : Real.exp (-a * -Real.log u) = u ^ a := by
    rw [Real.rpow_def_of_pos hu.1]; congr 1; ring
  have hp : Real.exp (-p * (-Real.log u - y)) =
      u ^ p * Real.exp (p * y) := by
    rw [Real.rpow_def_of_pos hu.1, ← Real.exp_add]; congr 1; ring
  have hex : Real.exp (-(-Real.log u - y)) = Real.exp y * u := by
    rw [show -(-Real.log u - y) = y + Real.log u by ring, Real.exp_add, Real.exp_log hu.1]
  dsimp only
  rw [ha, hp, hex, neg_neg, Real.exp_log hu.1, ← Real.rpow_neg_one,
    show 1 - d - 1 = -d by ring]
  have hpow : u ^ (p + a - 1) = u ^ (-1 : ℝ) * u ^ a * u ^ p := by
    rw [← Real.rpow_add hu.1, ← Real.rpow_add hu.1]
    congr 1
    ring
  rw [hpow]
  ring

/-- An exact ratio-coordinate formula for the convolution at negative log sizes. -/
theorem negativeBetaConvolution_eq_betaProfile {β γ h y : ℝ} :
    negativeBetaConvolution β γ h y =
      Real.exp ((β + h) * y) * betaProfile (β + h + γ) (1 - γ) h (Real.exp y) :=
  integral_product_betaLogKernel_eq_profile

end GrowthFragmentationMartingales.P52
