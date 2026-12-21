/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.StablePotential
public import Mathlib.MeasureTheory.Measure.IntegralCharFun

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P52

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → Path} {θ ρ C : ℝ}

private noncomputable def momentKernel (q u y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 - Real.cos (u * y)) * u ^ (-1 - q))

private noncomputable def momentConst (q : ℝ) : ℝ :=
  (1 - Real.cos 1) * (2 : ℝ) ^ (-1 - q)

private theorem momentConst_pos (q : ℝ) : 0 < momentConst q := by
  apply mul_pos _ (Real.rpow_pos_of_pos (by norm_num) _)
  have hh := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 1) le_rfl
    (by linarith [Real.pi_gt_three]) zero_lt_one
  simpa only [Real.cos_zero, sub_pos] using hh

private theorem momentKernel_lower {q : ℝ} (hq : 0 < q) (y : ℝ) :
    ENNReal.ofReal (momentConst q) * ENNReal.ofReal (|y| ^ q) ≤
      ∫⁻ u in Ioi (0 : ℝ), momentKernel q u y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [Real.zero_rpow hq.ne']
  let r := |y|⁻¹
  have hr : 0 < r := inv_pos.mpr (abs_pos.mpr hy)
  have he : |y| * r = 1 := mul_inv_cancel₀ (abs_pos.mpr hy).ne'
  let I := Ioc r (2 * r)
  have hb (u : ℝ) (hu : u ∈ I) :
      momentConst q * |y| ^ (1 + q) ≤ (1 - Real.cos (u * y)) * u ^ (-1 - q) := by
    have hu0 : 0 < u := hr.trans hu.1
    have hlow : 1 ≤ u * |y| := by
      have hh := mul_le_mul_of_nonneg_right hu.1.le (abs_nonneg y)
      rwa [mul_comm r _, he] at hh
    have hhigh : u * |y| ≤ 2 := by
      have hh := mul_le_mul_of_nonneg_right hu.2 (abs_nonneg y)
      rwa [mul_assoc, mul_comm r _, he, mul_one] at hh
    have hcos : Real.cos (u * y) ≤ Real.cos 1 := by
      rw [← Real.cos_abs, abs_mul, abs_of_pos hu0]
      exact Real.cos_le_cos_of_nonneg_of_le_pi zero_le_one
        (hhigh.trans (by linarith [Real.pi_gt_three])) hlow
    have hp := Real.rpow_le_rpow_of_nonpos hu0 hu.2 (by linarith : -1 - q ≤ 0)
    have hpow : (2 * r) ^ (-1 - q) = 2 ^ (-1 - q) * |y| ^ (1 + q) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
      dsimp only [r]
      rw [Real.inv_rpow (abs_nonneg y), ← Real.rpow_neg (abs_nonneg y)]
      congr 2
      ring
    rw [hpow] at hp
    unfold momentConst
    rw [mul_assoc]
    exact mul_le_mul (sub_le_sub_left hcos 1) hp (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (abs_nonneg y) _))
      (sub_nonneg.mpr (Real.cos_le_one _))
  calc
    _ = ∫⁻ _ in I, ENNReal.ofReal (momentConst q * |y| ^ (1 + q)) := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc,
        show 2 * r - r = r by ring, ← ENNReal.ofReal_mul (momentConst_pos q).le,
        ← ENNReal.ofReal_mul (mul_nonneg (momentConst_pos q).le (Real.rpow_nonneg (abs_nonneg y) _))]
      congr 1
      rw [Real.rpow_add (abs_pos.mpr hy), Real.rpow_one]
      calc
        _ = momentConst q * (|y| * r) * |y| ^ q := by rw [he, mul_one]
        _ = _ := by ring
    _ ≤ ∫⁻ u in I, momentKernel q u y :=
      setLIntegral_mono' measurableSet_Ioc fun u hu => ENNReal.ofReal_le_ofReal (hb u hu)
    _ ≤ _ := lintegral_mono_set fun _ hu => hr.trans hu.1

private theorem stable_cos_bound (hX : IsStableProcess θ ρ C X μ) (hC : 0 < C)
    (t : ℝ≥0) (u : ℝ) :
    (∫ w, 1 - Real.cos (u * X w t) ∂μ) ≤ min 2 (2 * ((t : ℝ) * C * |u| ^ θ)) := by
  let := hX.isProbabilityMeasure
  let z : ℂ := -(((t : ℝ) * C * |u| ^ θ : ℝ) : ℂ) *
    Complex.exp (Complex.I * (Real.pi * θ * (1 / 2 - ρ) * SignType.sign u))
  have hz : (∫ w, Complex.exp (Complex.I * u * X w t) ∂μ) = Complex.exp z := by
    simpa only [hX.zero, sub_zero, NNReal.coe_zero, Complex.ofReal_zero] using hX.charFun 0 t zero_le u
  have hf : Integrable (fun w => Complex.exp (Complex.I * u * X w t)) μ :=
    (integrable_const (1 : ℝ)).mono'
      ((show Measurable (fun y : ℝ => Complex.exp (Complex.I * u * y)) by fun_prop).comp
        (hX.measurable t)).aestronglyMeasurable
      (ae_of_all _ fun w => by rw [Complex.norm_exp]; simp)
  have hr : (fun w => (Complex.exp (Complex.I * u * X w t)).re) =
      fun w => Real.cos (u * X w t) := by
    funext w
    rw [show Complex.I * u * X w t = ((u * X w t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.exp_ofReal_mul_I_re _
  have hI : (∫ w, 1 - Real.cos (u * X w t) ∂μ) = 1 - (Complex.exp z).re := by
    have hrel := integral_re hf
    change (∫ w, (Complex.exp (Complex.I * u * X w t)).re ∂μ) = _ at hrel
    rw [hr, hz] at hrel
    rw [integral_sub (integrable_const _) (hr ▸ hf.re), integral_const, hrel]
    simp
  have habs : (∫ w, 1 - Real.cos (u * X w t) ∂μ) ≤ 2 := by
    have h := integral_mono_of_nonneg (ae_of_all (μ := μ) fun w => sub_nonneg.mpr
      (Real.cos_le_one (u * X w t))) (integrable_const (2 : ℝ))
      (ae_of_all _ fun w => by linarith [Real.neg_one_le_cos (u * X w t)])
    simpa using h
  have hnorm : ‖z‖ = (t : ℝ) * C * |u| ^ θ := by
    unfold z
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_exp]
    have harg : ∃ v : ℝ, (Real.pi * θ * (1 / 2 - (ρ : ℂ)) * SignType.sign u : ℂ) = v := by
      refine ⟨Real.pi * θ * (1 / 2 - ρ) * SignType.sign u, ?_⟩
      push_cast
      congr 1
      cases SignType.sign u <;> simp
    obtain ⟨v, hv⟩ := harg
    rw [hv]
    simp
  refine le_min habs ?_
  by_cases hs : ‖z‖ ≤ 1
  · rw [hI, ← hnorm]
    have hh := Complex.norm_exp_sub_one_le hs
    have hr := Complex.abs_re_le_norm (Complex.exp z - 1)
    simp only [Complex.sub_re, Complex.one_re] at hr
    linarith [neg_abs_le ((Complex.exp z).re - 1)]
  · rw [← hnorm]
    linarith

/-- Stable marginals have positive absolute moments strictly below their index,
with a common finite bound on every bounded time interval. -/
theorem stable_abs_moment_uniform (hX : IsStableProcess θ ρ C X μ) (hC : 0 < C)
    {q : ℝ} (hq : 0 < q) (hqθ : q < θ) (T : ℝ≥0) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ t ≤ T, (∫⁻ w, ENNReal.ofReal (|X w t| ^ q) ∂μ) ≤ B := by
  let := hX.isProbabilityMeasure
  let b (u : ℝ) := if u ≤ 1 then 2 * ((T : ℝ) * C) * u ^ (θ - 1 - q) else 2 * u ^ (-1 - q)
  have hb : IntegrableOn b (Ioi 0) := by
    have hbase : IntegrableOn (fun u : ℝ => u ^ (θ - 1 - q)) (Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo, intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
      linarith
    have h₀ : IntegrableOn (fun u : ℝ => 2 * ((T : ℝ) * C) * u ^ (θ - 1 - q))
        (Ioc 0 1) := hbase.const_mul _
    have h₁ : IntegrableOn (fun u : ℝ => 2 * u ^ (-1 - q)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
    exact ⟨h₀.congr_fun (fun _ hu => (ite_eq_left hu.2).symm) measurableSet_Ioc,
      h₁.congr_fun (fun _ hu => (ite_eq_right (not_le_of_gt hu)).symm) measurableSet_Ioi⟩
  have hbn (u : ℝ) (hu : 0 ≤ u) : 0 ≤ b u := by
    unfold b
    split <;> positivity
  let k := ENNReal.ofReal (momentConst q)
  have hk : k ≠ 0 := (ENNReal.ofReal_pos.mpr (momentConst_pos q)).ne'
  let B := ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (b u)
  have hB : B < ∞ := (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => hbn u hu.le)).mp hb.hasFiniteIntegral
  refine ⟨B / k, ENNReal.div_lt_top hB.ne hk, ?_⟩
  intro t ht
  apply (ENNReal.le_div_iff_mul_le (.inl hk) (.inl ENNReal.ofReal_ne_top)).mpr
  have hm : Measurable (fun w => ENNReal.ofReal (|X w t| ^ q)) :=
    ((continuous_abs.measurable.comp (hX.measurable t)).pow_const q).ennreal_ofReal
  rw [mul_comm, ← lintegral_const_mul _ hm]
  refine (lintegral_mono fun w => momentKernel_lower hq (X w t)).trans ?_
  have hmk : Measurable (fun p : Ω × ℝ => momentKernel q p.2 (X p.1 t)) := by
    unfold momentKernel
    have hm : Measurable (fun p : Ω × ℝ => X p.1 t) := (hX.measurable t).comp measurable_fst
    exact ((measurable_const.sub (Real.continuous_cos.measurable.comp (measurable_snd.mul hm))).mul
      (measurable_snd.pow_const _)).ennreal_ofReal
  rw [lintegral_lintegral_swap hmk.aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioi fun u hu => ?_
  have hmes : Measurable (fun w => 1 - Real.cos (u * X w t)) :=
    measurable_const.sub (Real.continuous_cos.measurable.comp ((hX.measurable t).const_mul u))
  have hcc : Integrable (fun w => 1 - Real.cos (u * X w t)) μ :=
    (integrable_const (2 : ℝ)).mono' hmes.aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
      linarith [Real.neg_one_le_cos (u * X w t)])
  unfold momentKernel
  simp_rw [ENNReal.ofReal_mul (sub_nonneg.mpr (Real.cos_le_one _))]
  rw [lintegral_mul_const _ hmes.ennreal_ofReal, ← ofReal_integral_eq_lintegral_ofReal hcc
    (ae_of_all _ fun _ => sub_nonneg.mpr (Real.cos_le_one _)),
    ← ENNReal.ofReal_mul (by exact integral_nonneg fun _ => sub_nonneg.mpr (Real.cos_le_one _))]
  apply ENNReal.ofReal_le_ofReal
  have hh := stable_cos_bound hX hC t u
  have hu' : 0 < u := hu
  by_cases hu1 : u ≤ 1
  · simp only [b, ite_eq_left hu1]
    rw [abs_of_pos hu'] at hh
    calc
      _ ≤ (2 * ((T : ℝ) * C * u ^ θ)) * u ^ (-1 - q) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hu'.le _)
        have hle : (t : ℝ) ≤ T := by exact_mod_cast ht
        exact (hh.trans (min_le_right _ _)).trans (by gcongr)
      _ = (2 * ((T : ℝ) * C)) * (u ^ θ * u ^ (-1 - q)) := by ring
      _ = _ := by rw [← Real.rpow_add hu', show θ + (-1 - q) = θ - 1 - q by ring]
  · simp only [b, ite_eq_right hu1]
    exact mul_le_mul_of_nonneg_right (hh.trans (min_le_left _ _)) (Real.rpow_nonneg hu'.le _)

end GrowthFragmentationMartingales.P52
