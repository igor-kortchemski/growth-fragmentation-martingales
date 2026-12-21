/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.StableDensityFourier
public import Mathlib.Analysis.Complex.RealDeriv
public import BGW.StableTrees.StableConvolutionAux

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open BGW.StableTrees BGW.Probability.Stable BGW.Probability.Levy

namespace GrowthFragmentationMartingales.P52

private noncomputable def expJump (u y : ℝ) : ℂ := Complex.exp (Complex.I * u * y) - 1
private noncomputable def fullJump (u y : ℝ) : ℂ := expJump u y - Complex.I * u * y

private theorem norm_expJump_le (u y : ℝ) : ‖expJump u y‖ ≤ 2 := by
  unfold expJump
  have he : ‖Complex.exp (Complex.I * u * y)‖ = 1 := by rw [Complex.norm_exp]; simp
  simpa only [he, norm_one, one_add_one_eq_two] using norm_sub_le (Complex.exp (Complex.I * u * y)) (1 : ℂ)

private theorem norm_frequency (u y : ℝ) : ‖Complex.I * (u : ℂ) * (y : ℂ)‖ = |u| * |y| := by
  simp

private theorem norm_expJump_le_linear (u y : ℝ) : ‖expJump u y‖ ≤ 2 * (|u| * |y|) := by
  rw [← norm_frequency]
  by_cases h : ‖Complex.I * (u : ℂ) * y‖ ≤ 1
  · exact Complex.norm_exp_sub_one_le h
  · exact (norm_expJump_le u y).trans (by linarith)

private theorem norm_fullJump_le_square (u y : ℝ) : ‖fullJump u y‖ ≤ 3 * (|u| * |y|) ^ 2 := by
  rw [← norm_frequency]
  by_cases h : ‖Complex.I * (u : ℂ) * y‖ ≤ 1
  · exact (Complex.norm_exp_sub_one_sub_id_le h).trans (by nlinarith)
  · refine (norm_sub_le _ _).trans ((add_le_add_left (norm_expJump_le u y) _).trans ?_)
    nlinarith [sq_nonneg (‖Complex.I * (u : ℂ) * y‖ - 1)]

private theorem norm_fullJump_le_linear (u y : ℝ) : ‖fullJump u y‖ ≤ 2 + |u| * |y| :=
  (norm_sub_le _ _).trans (by rw [norm_frequency]; exact add_le_add_left (norm_expJump_le u y) _)

private theorem integrable_expJump_subcritical {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (u : ℝ) :
    IntegrableOn (fun y : ℝ => expJump u y * ((y ^ (-1 - θ) : ℝ) : ℂ)) (Ioi 0) := by
  have hm : Measurable (fun y : ℝ => expJump u y * ((y ^ (-1 - θ) : ℝ) : ℂ)) := by
    unfold expJump
    fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  have hi : IntegrableOn (fun y : ℝ => y ^ (-θ)) (Ioc 0 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo,
      intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
    linarith [hθ.2]
  constructor
  · refine (hi.const_mul (2 * |u|)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hy.1.le _)]
    refine (mul_le_mul_of_nonneg_right (norm_expJump_le_linear u y) (Real.rpow_nonneg hy.1.le _)).trans ?_
    rw [abs_of_pos hy.1, ← mul_assoc, mul_assoc (2 * |u|)]
    conv_lhs => arg 2; arg 1; rw [← Real.rpow_one y]
    rw [← Real.rpow_add hy.1, show 1 + (-1 - θ) = -θ by ring]
  · refine ((integrableOn_Ioi_rpow_of_lt (by linarith [hθ.1] : -1 - θ < -1) zero_lt_one).const_mul 2).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
    have hy' : 0 < y := zero_lt_one.trans hy
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hy'.le _)]
    exact mul_le_mul_of_nonneg_right (norm_expJump_le u y) (Real.rpow_nonneg hy'.le _)

private theorem integrable_fullJump_subcritical {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (u : ℝ) :
    IntegrableOn (fun y : ℝ => fullJump u y * ((y ^ (-2 - θ) : ℝ) : ℂ)) (Ioi 0) := by
  have hm : Measurable (fun y : ℝ => fullJump u y * ((y ^ (-2 - θ) : ℝ) : ℂ)) := by
    unfold fullJump expJump
    fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  have hi : IntegrableOn (fun y : ℝ => y ^ (-θ)) (Ioc 0 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo,
      intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
    linarith [hθ.2]
  constructor
  · refine (hi.const_mul (3 * |u| ^ 2)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hy.1.le _)]
    refine (mul_le_mul_of_nonneg_right (norm_fullJump_le_square u y) (Real.rpow_nonneg hy.1.le _)).trans ?_
    rw [abs_of_pos hy.1, mul_pow, ← mul_assoc, mul_assoc (3 * |u| ^ 2), ← Real.rpow_two y,
      ← Real.rpow_add (x := y) hy.1, show 2 + (-2 - θ) = -θ by ring]
  · have h₀ := (integrableOn_Ioi_rpow_of_lt (by linarith [hθ.1] : -2 - θ < -1) zero_lt_one).const_mul 2
    have h₁ := (integrableOn_Ioi_rpow_of_lt (by linarith [hθ.1] : -1 - θ < -1) zero_lt_one).const_mul |u|
    refine (h₀.add h₁).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
    have hy' : 0 < y := zero_lt_one.trans hy
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hy'.le _)]
    refine (mul_le_mul_of_nonneg_right (norm_fullJump_le_linear u y) (Real.rpow_nonneg hy'.le _)).trans ?_
    change _ ≤ 2 * y ^ (-2 - θ) + |u| * y ^ (-1 - θ)
    rw [abs_of_pos hy', add_mul, mul_assoc |u|]
    conv_lhs => arg 2; arg 2; arg 1; rw [← Real.rpow_one y]
    rw [← Real.rpow_add hy', show 1 + (-2 - θ) = -1 - θ by ring]

private theorem boundary_fullJump_zero {θ : ℝ} (hθ : θ < 1) (u : ℝ) :
    Tendsto (fun y : ℝ => fullJump u y * ((y ^ (-1 - θ) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have ht := (Real.continuousAt_rpow_const 0 (1 - θ) (.inr (by linarith))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rw [Real.zero_rpow (by linarith : 1 - θ ≠ 0)] at ht
  refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using ht.const_mul (3 * |u| ^ 2))
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : 0 < y := hy
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hy'.le _)]
  refine (mul_le_mul_of_nonneg_right (norm_fullJump_le_square u y) (Real.rpow_nonneg hy'.le _)).trans ?_
  rw [abs_of_pos hy', mul_pow, ← mul_assoc, mul_assoc (3 * |u| ^ 2), ← Real.rpow_two y,
    ← Real.rpow_add (x := y) hy', show 2 + (-1 - θ) = 1 - θ by ring]

private theorem boundary_fullJump_infty {θ : ℝ} (hθ : 0 < θ) (u : ℝ) :
    Tendsto (fun y : ℝ => fullJump u y * ((y ^ (-1 - θ) : ℝ) : ℂ)) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun y : ℝ => y ^ (-1 - θ)) atTop (𝓝 0) := by
    rw [show -1 - θ = -(1 + θ) by ring]
    exact tendsto_rpow_neg_atTop (by linarith)
  have h₁ := tendsto_rpow_neg_atTop hθ
  refine squeeze_zero_norm' ?_ (by simpa only [mul_zero, add_zero] using
    ((h₀.const_mul (2 : ℝ)).add (h₁.const_mul |u|)))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hy.le _)]
  refine (mul_le_mul_of_nonneg_right (norm_fullJump_le_linear u y) (Real.rpow_nonneg hy.le _)).trans ?_
  change _ ≤ 2 * y ^ (-1 - θ) + |u| * y ^ (-θ)
  rw [abs_of_pos hy, add_mul, mul_assoc |u|]
  conv_lhs => arg 2; arg 2; arg 1; rw [← Real.rpow_one y]
  rw [← Real.rpow_add hy, show 1 + (-1 - θ) = -θ by ring]

private theorem integral_fullJump {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (u : ℝ) :
    (∫ y in Ioi (0 : ℝ), fullJump u y * ((y ^ (-2 - θ) : ℝ) : ℂ)) =
      (Real.Gamma (-(θ + 1)) : ℂ) * (-(Complex.I * u)) ^ ((θ + 1 : ℝ) : ℂ) := by
  let c : ℝ := levyConst (θ + 1)
  have he := integral_complex_compensated_stableKernel (θ := θ + 1)
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ (r := -(Complex.I * u)) (by simp)
  have hI : (∫ y in Ioi (1 : ℝ), ((y ^ (-1 - θ) : ℝ) : ℂ)) = ((1 / θ : ℝ) : ℂ) := by
    -- Coerce the real tail integral through the Bochner integral.
    rw [integral_complex_ofReal, integral_Ioi_rpow_of_lt (by linarith [hθ.1]) zero_lt_one,
      Real.one_rpow, show -1 - θ + 1 = -θ by ring, div_neg, neg_div, neg_neg]
  have hint : IntegrableOn (fun y : ℝ => (Ioi (1 : ℝ)).indicator (fun z =>
      (Complex.I * u) * ((z ^ (-1 - θ) : ℝ) : ℂ)) y) (Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn, Measure.restrict_restrict
      measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi zero_le_one)]
    exact (((integrableOn_Ioi_rpow_of_lt (by linarith [hθ.1] : -1 - θ < -1)
      zero_lt_one).ofReal).const_mul _)
  have hpt (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :
      (Complex.exp (-(-(Complex.I * (u : ℂ))) * y) - 1 +
            (if y ≤ 1 then -(Complex.I * u) * y else 0)) *
          ((c * y ^ (-1 - (θ + 1)) : ℝ) : ℂ) =
        (c : ℂ) * (fullJump u y * ((y ^ (-2 - θ) : ℝ) : ℂ) +
          (Ioi (1 : ℝ)).indicator (fun z => (Complex.I * u) * ((z ^ (-1 - θ) : ℝ) : ℂ)) y) := by
    have hy' : 0 < y := hy
    rw [neg_neg, show -1 - (θ + 1) = -2 - θ by ring]
    push_cast
    unfold fullJump expJump
    by_cases h : y ≤ 1
    · rw [ite_eq_left h, indicator_of_notMem (show y ∉ Ioi (1 : ℝ) from not_lt.mpr h)]
      ring
    · rw [ite_eq_right h, indicator_of_mem (show y ∈ Ioi (1 : ℝ) from lt_of_not_ge h)]
      have hw : (y : ℂ) * ((y ^ (-2 - θ) : ℝ) : ℂ) = ((y ^ (-1 - θ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1
        conv_lhs => arg 1; rw [← Real.rpow_one y]
        rw [← Real.rpow_add hy', show 1 + (-2 - θ) = -1 - θ by ring]
      rw [← hw]
      ring
  change (∫ y in Ioi (0 : ℝ), _ * ((c * y ^ (-1 - (θ + 1)) : ℝ) : ℂ)) = _ at he
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    integral_add (integrable_fullJump_subcritical hθ u) hint, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi zero_le_one),
    integral_const_mul, hI, show θ + 1 - 1 = θ by ring] at he
  have hn : (Real.Gamma (-(θ + 1)) : ℂ) ≠ 0 := by
    exact_mod_cast (BGW.Analysis.StableKernel.Gamma_neg_pos
      (show 1 < θ + 1 by linarith [hθ.1]) (show θ + 1 < 2 by linarith [hθ.2])).ne'
  have hc' : (c : ℂ) = (Real.Gamma (-(θ + 1)) : ℂ)⁻¹ := by simp [c, levyConst]
  push_cast at he
  rw [hc'] at he
  have hθn : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ.1.ne'
  field_simp [hn, hθn] at he
  push_cast
  apply (mul_right_cancel₀ hθn)
  linear_combination he

private theorem integral_expJump_noncompensated {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (u : ℝ) :
    (∫ y in Ioi (0 : ℝ), expJump u y * ((y ^ (-1 - θ) : ℝ) : ℂ)) =
      (Real.Gamma (-θ) : ℂ) * (-(Complex.I * u)) ^ (θ : ℂ) := by
  by_cases hu : u = 0
  · subst u
    simp [expJump, Complex.zero_cpow (by exact_mod_cast hθ.1.ne' : (θ : ℂ) ≠ 0)]
  let v (y : ℝ) : ℂ := (y ^ (-1 - θ) : ℝ)
  let v' (y : ℝ) : ℂ := ((-1 - θ : ℝ) : ℂ) * ((y ^ (-2 - θ) : ℝ) : ℂ)
  let U := Complex.I * (u : ℂ)
  have hF (y : ℝ) (_ : y ∈ Ioi (0 : ℝ)) :
      HasDerivAt (fullJump u) (U * expJump u y) y := by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul U).cexp.sub_const (1 : ℂ)
    have h' := h.sub ((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul U)
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] at h'
    convert h' using 1
    · rfl
    · unfold expJump U
      ring
  have hv (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) : HasDerivAt v (v' y) y := by
    have hy' : 0 < y := hy
    have hh := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y
      (Real.hasDerivAt_rpow_const (p := -1 - θ) (Or.inl hy'.ne'))
    simpa only [v, v', Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_mul,
      show -1 - θ - 1 = -2 - θ by ring] using hh
  have hi₀ : IntegrableOn (fullJump u * v') (Ioi 0) := by
    refine ((integrable_fullJump_subcritical hθ u).const_mul ((-1 - θ : ℝ) : ℂ)).congr ?_
    exact ae_of_all _ fun y => by dsimp [v']; ring
  have hi₁ : IntegrableOn ((fun y => U * expJump u y) * v) (Ioi 0) := by
    refine ((integrable_expJump_subcritical hθ u).const_mul U).congr ?_
    exact ae_of_all _ fun y => by dsimp [v]; ring
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hF hv hi₀ hi₁
    (boundary_fullJump_zero hθ.2 u) (boundary_fullJump_infty hθ.1 u)
  simp only [v, v', mul_left_comm, sub_zero, zero_sub] at h
  -- Extract the constant factors from the integration by parts identity.
  have he : ((-1 - θ : ℝ) : ℂ) * (∫ y in Ioi (0 : ℝ),
      fullJump u y * ((y ^ (-2 - θ) : ℝ) : ℂ)) =
      -(U * ∫ y in Ioi (0 : ℝ), expJump u y * ((y ^ (-1 - θ) : ℝ) : ℂ)) := by
    rw [← integral_const_mul, ← integral_const_mul]
    convert h using 1
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y _
    ring
  have hn : -(Complex.I * (u : ℂ)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hu))
  rw [integral_fullJump hθ, Complex.ofReal_add, Complex.ofReal_one, Complex.cpow_add _ _ hn,
    Complex.cpow_one] at he
  have hg := Real.Gamma_add_one (show -(θ + 1) ≠ 0 by linarith [hθ.1])
  rw [show -(θ + 1) + 1 = -θ by ring] at hg
  have hgc := congrArg (fun r : ℝ => (r : ℂ)) hg
  push_cast at hgc
  have hU : U ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hu)
  apply (mul_left_cancel₀ hU)
  unfold U at *
  push_cast at he
  linear_combination he - (Complex.I * (u : ℂ) * (-(Complex.I * u)) ^ (θ : ℂ)) * hgc

private theorem stableBranchFourier_subcritical {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (u : ℝ) :
    stableBranchFourier θ u =
      (Real.Gamma (-θ) : ℂ) * (-(Complex.I * u)) ^ (θ : ℂ) -
        (Complex.I * u) / (1 - (θ : ℂ)) := by
  let L (y : ℝ) : ℂ := (Complex.I * u) * ((y ^ (-θ) : ℝ) : ℂ)
  have he (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :
      (y ^ (-1 - θ) : ℝ) • fourierJump u y =
        expJump u y * ((y ^ (-1 - θ) : ℝ) : ℂ) - (Ioc (0 : ℝ) 1).indicator L y := by
    have hy' : 0 < y := hy
    unfold expJump fourierJump
    rw [Complex.real_smul]
    by_cases h : y ≤ 1
    · rw [indicator_of_mem (show y ∈ Icc (-1 : ℝ) 1 from ⟨by linarith, h⟩),
        indicator_of_mem (show y ∈ Ioc (0 : ℝ) 1 from ⟨hy', h⟩)]
      have hw : (y : ℂ) * ((y ^ (-1 - θ) : ℝ) : ℂ) = ((y ^ (-θ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1
        conv_lhs => arg 1; rw [← Real.rpow_one y]
        rw [← Real.rpow_add hy', show 1 + (-1 - θ) = -θ by ring]
      dsimp only [L]
      rw [← hw]
      ring
    · rw [indicator_of_notMem (show y ∉ Icc (-1 : ℝ) 1 from fun hh => h hh.2),
        indicator_of_notMem (show y ∉ Ioc (0 : ℝ) 1 from fun hh => h hh.2)]
      ring
  have hr : (volume.restrict (Ioi (0 : ℝ))).restrict (Ioc 0 1) = volume.restrict (Ioc 0 1) := by
    rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr (fun _ hy => hy.1)]
  have hi : IntegrableOn (fun y : ℝ => y ^ (-θ)) (Ioc 0 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo,
      intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
    linarith [hθ.2]
  have hiL : Integrable (L) (volume.restrict (Ioc 0 1)) := hi.ofReal.const_mul _
  have hiind : Integrable ((Ioc (0 : ℝ) 1).indicator L) (volume.restrict (Ioi 0)) := by
    rw [integrable_indicator_iff measurableSet_Ioc, IntegrableOn, hr]
    exact hiL
  rw [stableBranchFourier, integral_stableBranch, setIntegral_congr_fun measurableSet_Ioi he,
    integral_sub (integrable_expJump_subcritical hθ u) hiind, integral_expJump_noncompensated hθ,
    integral_indicator measurableSet_Ioc, hr]
  dsimp only [L]
  rw [integral_const_mul, integral_complex_ofReal, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith [hθ.2])), Real.one_rpow,
    Real.zero_rpow (by linarith [hθ.2] : -θ + 1 ≠ 0), sub_zero]
  push_cast
  ring

/-- Below index one the small-jump cutoff cancels the drift in the stable symbol. -/
theorem levyExponent_stableDensityTriple_subcritical {θ h : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hh : h ∈ Icc (0 : ℝ) 1) (hg : θ - h ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    levyExponent (stableDensityTriple θ h) u =
      -((|u| ^ θ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.pi * θ * (1 / 2 - (θ - h) / θ) * SignType.sign u)) := by
  have hθ₂ : θ < 2 := hθ.2.trans one_lt_two
  have hc := densityConstant_mul_gamma_neg hθ.1 hθ₂ hθ.2.ne
  have hp : (stableIntensityPlus θ h : ℂ) * Real.Gamma (-θ) = (stableWeightPlus θ h : ℂ) := by
    norm_cast
    unfold stableIntensityPlus stableWeightPlus
    rw [mul_right_comm, hc]
    ring
  have hm : (stableIntensityMinus θ h : ℂ) * Real.Gamma (-θ) = (stableWeightMinus θ h : ℂ) := by
    norm_cast
    unfold stableIntensityMinus stableWeightMinus
    rw [mul_right_comm, hc]
    ring
  rw [levyExponent_stableDensityTriple_eq hθ.1 hθ₂ hh hg, stableBranchFourier_subcritical hθ,
    stableBranchFourier_subcritical hθ, ← stable_fourier_phase hθ.1
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hθ.1) (by nlinarith [Real.pi_pos, hθ.2])).ne' u,
    stableDensityDrift, ite_eq_right hθ.2.ne]
  push_cast
  have hne : (θ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hθ.2.ne)
  rw [show -(Complex.I * (u : ℂ)) = -((u : ℂ) * Complex.I) by ring,
    show -(Complex.I * -(u : ℂ)) = -(-(u : ℂ) * Complex.I) by ring,
    show 1 - (θ : ℂ) = -((θ : ℂ) - 1) by ring]
  field_simp [hne]
  linear_combination
    (θ - 1 : ℂ) * (-(Complex.I * ↑u)) ^ (θ : ℂ) * hp +
    (θ - 1 : ℂ) * (Complex.I * ↑u) ^ (θ : ℂ) * hm

end GrowthFragmentationMartingales.P52
