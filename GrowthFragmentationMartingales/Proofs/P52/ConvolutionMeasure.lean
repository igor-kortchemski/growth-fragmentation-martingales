/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.LogConvolution

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GrowthFragmentationMartingales.P52

noncomputable def betaLogMeasure (a b : ℝ) : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Ioi 0)).withDensity (fun t => ENNReal.ofReal (betaLogKernel a b t))

theorem integrable_betaLogKernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (betaLogKernel a b) (Ioi 0) := by
  have himg : (fun u : ℝ => -Real.log u) '' Ioo 0 1 = Ioi 0 := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact neg_pos.mpr (Real.log_neg hu.1 hu.2)
    · intro ht
      refine ⟨Real.exp (-t), ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩, ?_⟩
      change -Real.log (Real.exp (-t)) = t
      rw [Real.log_exp, neg_neg]
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ => -Real.log x) (-u⁻¹) (Ioo 0 1) u :=
    fun u hu => (Real.hasDerivAt_log hu.1.ne').neg.hasDerivWithinAt
  have hinj : InjOn (fun x : ℝ => -Real.log x) (Ioo 0 1) :=
    fun u hu v hv he => Real.log_injOn_pos hu.1 hv.1 (neg_injective he)
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  refine IntegrableOn.congr_fun (integrableOn_beta_rpow ha hb) (fun u hu => ?_) measurableSet_Ioo
  dsimp only [betaLogKernel]
  rw [smul_eq_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr hu.1.le), neg_neg, Real.exp_log hu.1,
    show -a * -Real.log u = Real.log u * a by ring, ← Real.rpow_def_of_pos hu.1,
    ← Real.rpow_neg_one, show a - 1 = -1 + a by ring, Real.rpow_add hu.1]
  ring

theorem finite_betaLogMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsFiniteMeasure (betaLogMeasure a b) := by
  constructor
  rw [betaLogMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  apply (hasFiniteIntegral_iff_ofReal ?_).mp (integrable_betaLogKernel ha hb).hasFiniteIntegral
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))) _)

private theorem integral_exp_betaLogMeasure {a b z : ℝ} (ha : z < a) (hb : 0 < b) :
    ∫ t, Real.exp (z * t) ∂betaLogMeasure a b =
      Real.Gamma (a - z) * Real.Gamma b / Real.Gamma (a - z + b) := by
  unfold betaLogMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by unfold betaLogKernel; fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_betaLogKernel ha hb]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  have hn : 0 ≤ betaLogKernel a b t := mul_nonneg (Real.exp_pos _).le
    (Real.rpow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht'.le))) _)
  dsimp only
  rw [ENNReal.toReal_ofReal hn, smul_eq_mul, mul_comm]

/-- The bilateral Beta convolution measure before differentiation by D(D-β). -/
noncomputable def hyperConvolution (β γ h : ℝ) : Measure ℝ :=
  ((betaLogMeasure γ (1 - γ)).prod (betaLogMeasure (β + h) (1 - h))).map
    (fun p : ℝ × ℝ => p.1 - p.2)

/-- The hypergeometric exponent is the bilateral Laplace transform of the
convolution, multiplied by the polynomial corresponding to D(D-β). -/
theorem hyperPhi_eq_convolution_transform_on_strip {β γ h z : ℝ} (hβ : 0 < β)
    (hh : h ∈ Ioo (0 : ℝ) 1) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Ioo (-(β + h)) γ) :
    hyperPhi β γ h z =
      z * (β + z) / (Real.Gamma (1 - γ) * Real.Gamma (1 - h)) *
        ∫ y, Real.exp (z * y) ∂hyperConvolution β γ h := by
  let _ := finite_betaLogMeasure hγ.1 (sub_pos.mpr hγ.2)
  let _ := finite_betaLogMeasure (add_pos hβ hh.1) (sub_pos.mpr hh.2)
  rw [hyperPhi_eq_logTransforms_on_strip hh.2 hγ.2 hz, hyperConvolution,
    integral_map (by fun_prop) (by fun_prop)]
  have he (p : ℝ × ℝ) : Real.exp (z * (p.1 - p.2)) = Real.exp (z * p.1) * Real.exp (-z * p.2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hprod :
      (∫ p : ℝ × ℝ, Real.exp (z * (p.1 - p.2))
        ∂(betaLogMeasure γ (1 - γ)).prod (betaLogMeasure (β + h) (1 - h))) =
          (∫ t, Real.exp (z * t) ∂betaLogMeasure γ (1 - γ)) *
            ∫ t, Real.exp (-z * t) ∂betaLogMeasure (β + h) (1 - h) := by
    calc
      _ = ∫ p : ℝ × ℝ, Real.exp (z * p.1) * Real.exp (-z * p.2)
          ∂(betaLogMeasure γ (1 - γ)).prod (betaLogMeasure (β + h) (1 - h)) :=
        integral_congr_ae (Filter.Eventually.of_forall he)
      _ = _ := by
        simpa using (integral_prod_mul (μ := betaLogMeasure γ (1 - γ))
          (ν := betaLogMeasure (β + h) (1 - h))
          (fun t : ℝ => Real.exp (z * t)) (fun t : ℝ => Real.exp (-z * t)))
  rw [hprod]
  rw [integral_betaLogKernel hz.2 (sub_pos.mpr hγ.2),
    integral_betaLogKernel (a := β + h) (z := -z) (by linarith [hz.1, hh.1]) (sub_pos.mpr hh.2),
    integral_exp_betaLogMeasure hz.2 (sub_pos.mpr hγ.2),
    integral_exp_betaLogMeasure (a := β + h) (z := -z) (by linarith [hz.1, hh.1]) (sub_pos.mpr hh.2)]
  ring

/-- The hypergeometric exponent is the bilateral Laplace transform of the
convolution, multiplied by the polynomial corresponding to D(D-β). -/
theorem hyperPhi_eq_convolution_transform {β γ h z : ℝ} (hβ : 0 < β)
    (hh : h ∈ Ioo (0 : ℝ) 1) (hγ : γ < 1) (hz : z ∈ Ioo 0 γ) :
    hyperPhi β γ h z =
      z * (β + z) / (Real.Gamma (1 - γ) * Real.Gamma (1 - h)) *
        ∫ y, Real.exp (z * y) ∂hyperConvolution β γ h :=
  hyperPhi_eq_convolution_transform_on_strip hβ hh ⟨hz.1.trans hz.2, hγ⟩
    ⟨by linarith [hh.1, hz.1], hz.2⟩

end GrowthFragmentationMartingales.P52
