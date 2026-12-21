/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section5
public import Mathlib.MeasureTheory.Measure.IntegralCharFun
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal

namespace GrowthFragmentationMartingales.P52

private theorem measure_singleton_zero_at_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hdecay : ∀ a : ℝ, a ≠ 0 → Tendsto (fun r : ℝ => charFun ν (r * a)) atTop (𝓝 0)) :
    ν {0} = 0 := by
  let F (r : ℝ) := ∫ x, Real.sinc (r * x) ∂ν
  have hF : Tendsto F atTop (𝓝 (ν.real {0})) := by
    have hg : Tendsto F atTop (𝓝 (∫ x, ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) x ∂ν)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
        (.of_forall fun _ => ?_) (.of_forall fun _ => ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact Real.abs_sinc_le_one _)
        (integrable_const _) (ae_of_all _ fun x => ?_)
      · exact (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      · rcases eq_or_ne x 0 with rfl | hx
        · simp [Real.sinc_zero]
        · rw [indicator_of_notMem (by simpa using hx)]
          refine squeeze_zero_norm' (a := fun r : ℝ => |r * x|⁻¹) ?_ ?_
          · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
            rw [Real.norm_eq_abs, Real.sinc_of_ne_zero (mul_ne_zero hr.ne' hx), abs_div]
            rw [← one_div]
            exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
          · have h := (Filter.Tendsto.const_mul_atTop (abs_pos.mpr hx) tendsto_id).inv_tendsto_atTop
            refine h.congr' ?_
            filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
            simp [abs_mul, abs_of_nonneg hr, mul_comm]
    rw [← integral_indicator_one (measurableSet_singleton (0 : ℝ))]
    exact hg
  have hl : Tendsto (fun r : ℝ => ∫ t in (-1 : ℝ)..1, charFun ν (r * t)) atTop (𝓝 0) := by
    rw [show (fun r : ℝ => ∫ t in (-1 : ℝ)..1, charFun ν (r * t)) =
      (fun r : ℝ => ∫ t in Ioo (-1 : ℝ) 1, charFun ν (r * t)) by
        funext r
        rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]]
    have hm : IsFiniteMeasure (volume.restrict (Ioo (-1 : ℝ) 1)) := by infer_instance
    have hlim : ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 1),
        Tendsto (fun r : ℝ => charFun ν (r * t)) atTop (𝓝 0) := by
      have hzero : (volume : Measure ℝ) {0} = 0 := measure_singleton _
      filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hzero)] with t ht
      exact hdecay t ht
    simpa only [integral_zero] using
      (tendsto_integral_filter_of_dominated_convergence (F := fun r t => charFun ν (r * t))
        (f := fun _ => (0 : ℂ)) (fun _ => 1)
        (.of_forall fun r => ((continuous_charFun (μ := ν)).comp'
          (continuous_const.mul continuous_id : Continuous fun t : ℝ => r * t)).aestronglyMeasurable)
        (.of_forall fun r => ae_of_all _ fun t => norm_charFun_le_one (r * t))
        (integrable_const _) hlim)
  have he (r : ℝ) (hr : 0 < r) :
      (∫ t in (-1 : ℝ)..1, charFun ν (r * t)) = 2 * (F r : ℂ) := by
    rw [intervalIntegral.integral_comp_mul_left _ hr.ne', mul_neg_one, mul_one,
      integral_charFun_Icc hr]
    rw [Complex.real_smul, Complex.ofReal_inv]
    change (r : ℂ)⁻¹ * (2 * (r : ℂ) * (F r : ℂ)) = _
    field_simp [show (r : ℂ) ≠ 0 by exact_mod_cast hr.ne']
  have hF' : Tendsto (fun r : ℝ => 2 * (F r : ℂ)) atTop (𝓝 (2 * (ν.real {0} : ℂ))) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hF).const_mul 2
  have hl' : Tendsto (fun r : ℝ => 2 * (F r : ℂ)) atTop (𝓝 0) :=
    hl.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr; exact he r hr)
  have hz : (2 : ℂ) * (ν.real {0} : ℂ) = 0 := tendsto_nhds_unique hF' hl'
  apply (measureReal_eq_zero_iff (measure_ne_top ν _)).mp
  exact_mod_cast (mul_eq_zero.mp hz).resolve_left (by norm_num : (2 : ℂ) ≠ 0)

/-- At any positive time a nondegenerate stable marginal gives zero mass to singletons. -/
theorem stable_marginal_singleton {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Path} {θ ρ C : ℝ} (hX : IsStableProcess θ ρ C X μ)
    (hθ : 0 < θ) (hC : 0 < C) (hphase : |θ * (1 / 2 - ρ)| < 1 / 2)
    {t : ℝ≥0} (ht : 0 < t) (b : ℝ) : (μ.map (fun ω => X ω t)) {b} = 0 := by
  let P := μ.map (fun ω => X ω t)
  let ν := P.map (fun x => x + (-b))
  let := hX.isProbabilityMeasure
  have hP : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (hX.measurable t).aemeasurable).2 inferInstance
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable fun x : ℝ => x + (-b)).aemeasurable).2 hP
  suffices hh : ν {0} = 0 by
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)] at hh
    change P {b} = 0
    rwa [show (fun x : ℝ => x + -b) ⁻¹' ({0} : Set ℝ) = {b} by ext x; simp] at hh
  have hchar (v : ℝ) :
      charFun P v = Complex.exp
        (-((t : ℝ) * C * |v| ^ θ : ℝ) *
          Complex.exp (Complex.I * (Real.pi * θ * (1 / 2 - ρ) * SignType.sign v))) := by
    rw [charFun_apply_real, integral_map (hX.measurable t).aemeasurable (by fun_prop)]
    have hh := hX.charFun 0 t zero_le v
    simpa only [hX.zero, sub_zero, NNReal.coe_zero, Complex.ofReal_zero,
      mul_comm, mul_left_comm, mul_assoc] using hh
  have hcos : 0 < Real.cos (Real.pi * θ * (1 / 2 - ρ)) := by
    apply Real.cos_pos_of_mem_Ioo
    rw [mem_Ioo, ← abs_lt, mul_assoc, abs_mul, abs_of_pos Real.pi_pos]
    calc
      _ < Real.pi * (1 / 2) := mul_lt_mul_of_pos_left hphase Real.pi_pos
      _ = Real.pi / 2 := by ring
  have hnorm (v : ℝ) (hv : v ≠ 0) : ‖charFun ν v‖ =
      Real.exp (-(((t : ℝ) * C * Real.cos (Real.pi * θ * (1 / 2 - ρ))) * |v| ^ θ)) := by
    change ‖charFun (P.map (fun x => x + (-b))) v‖ = _
    rw [charFun_map_add_const, norm_mul, Real.inner_apply, Complex.norm_exp_ofReal_mul_I, mul_one,
      hchar, Complex.norm_exp]
    rw [← Complex.ofReal_neg, Complex.re_ofReal_mul]
    rcases hv.lt_or_gt with hv | hv
    · rw [show (SignType.sign v : ℂ) = -1 by rw [sign_neg hv]; rfl, mul_neg, mul_one]
      rw [show Complex.I * -(Real.pi * θ * (1 / 2 - ρ)) =
        ((-(Real.pi * θ * (1 / 2 - ρ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      ring_nf
    · rw [show (SignType.sign v : ℂ) = 1 by rw [sign_pos hv]; rfl, mul_one]
      rw [show Complex.I * (Real.pi * θ * (1 / 2 - ρ)) =
        ((Real.pi * θ * (1 / 2 - ρ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re]
      ring_nf
  apply measure_singleton_zero_at_zero
  intro a ha
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hpow : Tendsto (fun r : ℝ => |r * a| ^ θ) atTop atTop := by
    refine ((tendsto_rpow_atTop hθ).comp
      (Filter.Tendsto.const_mul_atTop (abs_pos.mpr ha) tendsto_id)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    simp [abs_mul, abs_of_nonneg hr, mul_comm]
  have hD : 0 < (t : ℝ) * C * Real.cos (Real.pi * θ * (1 / 2 - ρ)) :=
    mul_pos (mul_pos (by exact_mod_cast ht) hC) hcos
  have hlim := Real.tendsto_exp_atBot.comp (hpow.const_mul_atTop_of_neg (neg_neg_of_pos hD))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  simpa only [Function.comp_apply, neg_mul] using (hnorm _ (mul_ne_zero hr.ne' ha)).symm

end GrowthFragmentationMartingales.P52
