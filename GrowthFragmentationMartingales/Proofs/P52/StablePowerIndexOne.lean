/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.StablePowerSubcritical
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

public section

open MeasureTheory Set Filter
open scoped Topology

namespace GrowthFragmentationMartingales.P52

/-- Stable positive jumps with subtraction of `u (x-1)/x`, in the variable `t = 1-1/x`. -/
@[expose] noncomputable def stablePositiveBeta (θ u t : ℝ) : ℝ :=
  t ^ (-θ - 1) * (1 - t) ^ (θ - 1) * ((1 - t) ^ (-u) - 1 - u * t)

private theorem stablePositiveBeta_expand {θ u t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (1 - t) ^ (θ - 1) * ((1 - t) ^ (-u) - 1 - u * t) =
      (1 - t) ^ (θ - u - 1) + (-u - 1) * (1 - t) ^ (θ - 1) + u * (1 - t) ^ θ := by
  have ht' : 0 < 1 - t := sub_pos.mpr ht.2
  rw [show (1 - t) ^ (θ - u - 1) = (1 - t) ^ (θ - 1) * (1 - t) ^ (-u) by
    rw [← Real.rpow_add ht']; congr 1; ring,
    show (1 - t) ^ θ = (1 - t) ^ (θ - 1) * (1 - t) by
      conv_rhs => arg 2; rw [← Real.rpow_one (1 - t)]
      rw [← Real.rpow_add ht', sub_add_cancel]]
  ring

theorem integrable_stablePositiveBeta_bound {θ u b : ℝ} (hθ : 0 < θ) (hu : u < θ)
    (hb : -2 < b) :
    IntegrableOn (fun t => t ^ (b - 1) * (1 - t) ^ (θ - 1) *
      ((1 - t) ^ (-u) - 1 - u * t)) (Ioo (0 : ℝ) 1) := by
  apply (integrableOn_compensated_beta_three (sub_pos.mpr hu) hθ hb).congr_fun _ measurableSet_Ioo
  intro t ht
  dsimp only
  rw [mul_assoc, stablePositiveBeta_expand ht, show θ - u - θ - 1 = -u - 1 by ring,
    show θ - (θ - u) = u by ring]

private theorem integrable_stableNegativeBeta {θ u : ℝ} (hθ : θ < 2) (hu : -1 < u) :
    IntegrableOn (stableNegativeBeta θ u) (Ioo (0 : ℝ) 1) := by
  apply (integrableOn_compensated_beta_three (a := 1 + u) (c := 1)
    (by linarith) zero_lt_one (b := -θ) (by linarith)).congr_fun _ measurableSet_Ioo
  intro t _
  simp only [stableNegativeBeta, add_sub_cancel_left, sub_self, Real.rpow_zero, Real.rpow_one,
    mul_one]
  ring

private theorem integral_stablePositiveBeta {θ u : ℝ} (hθ : 0 < θ) (hθ₂ : θ < 2)
    (hθ₁ : θ ≠ 1) (hu : u < θ) :
    ∫ t in Ioo (0 : ℝ) 1, stablePositiveBeta θ u t =
      KappaTheta.gammaBeta (θ - u) (-θ) + u * (Real.Gamma (-θ) * Real.Gamma (θ + 1)) := by
  have h := compensated_beta_three (a := θ - u) (c := θ) (b := -θ)
    (sub_pos.mpr hu) hθ (by linarith) (by linarith) (by simpa using hθ₁)
  convert h using 1
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    dsimp only [stablePositiveBeta]
    rw [mul_assoc, stablePositiveBeta_expand ht, show θ - u - θ - 1 = -u - 1 by ring,
      show θ - (θ - u) = u by ring]
  · rw [show θ - u - θ - 1 = -u - 1 by ring, show θ - (θ - u) = u by ring,
      neg_add_cancel, Real.Gamma_zero, div_zero, add_zero, neg_add_cancel_left,
      Real.Gamma_one, div_one, KappaTheta.gammaBeta, add_comm (-θ) (θ - u)]
    ring

private theorem tendsto_integral_stablePositiveBeta {u : ℝ} (hu : u < 1) :
    Tendsto (fun θ => ∫ t in Ioo (0 : ℝ) 1, stablePositiveBeta θ u t) (𝓝[<] 1)
      (𝓝 (∫ t in Ioo (0 : ℝ) 1, stablePositiveBeta 1 u t)) := by
  let r := (1 + max 0 u) / 2
  have hmax : max 0 u < 1 := max_lt_iff.mpr ⟨zero_lt_one, hu⟩
  have hr₀ : 0 < r := by dsimp [r]; linarith [le_max_left 0 u]
  have hr : r < 1 := by dsimp [r]; linarith
  have hur : u < r := by dsimp [r]; linarith [le_max_right 0 u]
  let B (t : ℝ) := t ^ (-2 : ℝ) * (1 - t) ^ (r - 1) * ((1 - t) ^ (-u) - 1 - u * t)
  have hB : IntegrableOn B (Ioo (0 : ℝ) 1) := by
    simpa only [show (-1 : ℝ) - 1 = -2 by norm_num] using
      integrable_stablePositiveBeta_bound hr₀ hur (b := -1) (by norm_num)
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖B t‖)
    (.of_forall fun θ => ?_) ?_ hB.norm ?_
  · unfold stablePositiveBeta
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  · filter_upwards [(eventually_gt_nhds hr).filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin] with θ hθ₀ hθ₁
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    have hθ : θ < 1 := hθ₁
    simp only [stablePositiveBeta, B, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact mul_le_mul
      (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by linarith))
      (Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr ht.2) (by linarith [ht.1]) (by linarith))
      (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) (Real.rpow_nonneg ht.1.le _)
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    have ha : ContinuousAt (fun θ : ℝ => t ^ (-θ - 1)) 1 :=
      (Real.continuousAt_const_rpow ht.1.ne').comp (by fun_prop)
    have hb : ContinuousAt (fun θ : ℝ => (1 - t) ^ (θ - 1)) 1 :=
      (Real.continuousAt_const_rpow (sub_pos.mpr ht.2).ne').comp (by fun_prop)
    exact ((ha.mul hb).mul continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds

private theorem tendsto_integral_stableNegativeBeta {u : ℝ} (hu : -1 < u) :
    Tendsto (fun θ => ∫ t in Ioo (0 : ℝ) 1, stableNegativeBeta θ u t) (𝓝[<] 1)
      (𝓝 (∫ t in Ioo (0 : ℝ) 1, stableNegativeBeta 1 u t)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖stableNegativeBeta 1 u t‖)
    (.of_forall fun θ => ?_) ?_ (integrable_stableNegativeBeta (by norm_num) hu).norm ?_
  · unfold stableNegativeBeta
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  · filter_upwards [eventually_mem_nhdsWithin] with θ hθ
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    have hθ' : θ < 1 := hθ
    simp only [stableNegativeBeta, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by linarith)) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    have ha : ContinuousAt (fun θ : ℝ => t ^ (-θ - 1)) 1 :=
      (Real.continuousAt_const_rpow ht.1.ne').comp (by fun_prop)
    exact (ha.mul continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds

private theorem tendsto_sinc_sub_cos_div :
    Tendsto (fun r : ℝ => (Real.sinc r - Real.cos r) / r) (𝓝 0) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (show Tendsto (fun r : ℝ => |r| / 2) (𝓝 0) (𝓝 0) from by
    simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.div_const 2)
  filter_upwards [(continuous_abs.continuousAt (x := (0 : ℝ))).eventually
    (isOpen_Iio.mem_nhds (show |(0 : ℝ)| < Real.pi / 2 by simp [Real.pi_pos]))] with r hr
  have hr' : |r| < Real.pi / 2 := hr
  have hc : 0 ≤ Real.sinc r - Real.cos r := sub_nonneg.mpr (Real.cos_le_sinc hr')
  have hs : Real.sin (r / 2) ^ 2 ≤ (r / 2) ^ 2 :=
    sq_le_sq.mpr Real.abs_sin_le_abs
  have hb : Real.sinc r - Real.cos r ≤ r ^ 2 / 2 := by
    have he := Real.cos_two_mul (r / 2)
    rw [show 2 * (r / 2) = r by ring] at he
    linarith [Real.sinc_le_one r, Real.sin_sq_add_cos_sq (r / 2)]
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hc]
  by_cases hz : r = 0
  · simp [hz]
  · apply (div_le_iff₀ (abs_pos.mpr hz)).mpr
    rw [div_mul_eq_mul_div, ← sq, sq_abs]
    exact hb

private theorem tendsto_stable_index_drift (h : ℝ) :
    Tendsto (fun θ : ℝ =>
      Real.pi * Real.sin (Real.pi * (θ - h)) / Real.sin (Real.pi * θ) -
        Real.sin (Real.pi * h) / (1 - θ)) (𝓝[<] 1) (𝓝 (Real.pi * Real.cos (Real.pi * h))) := by
  let r (θ : ℝ) := Real.pi * (1 - θ)
  have hr : Tendsto r (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt r 1 := by unfold r; fun_prop
    simpa [r] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hs : Tendsto (fun θ => Real.sinc (r θ)) (𝓝[<] 1) (𝓝 1) := by
    change Tendsto (Real.sinc ∘ r) _ _
    simpa only [Real.sinc_zero] using Real.continuous_sinc.continuousAt.tendsto.comp hr
  have hrem : Tendsto (fun θ => ((Real.sinc (r θ) - Real.cos (r θ)) / r θ) / Real.sinc (r θ))
      (𝓝[<] 1) (𝓝 0) := by
    change Tendsto (((fun r => (Real.sinc r - Real.cos r) / r) ∘ r) /
      (fun θ => Real.sinc (r θ))) _ _
    simpa only [zero_div] using (tendsto_sinc_sub_cos_div.comp hr).div hs one_ne_zero
  have hlim : Tendsto (fun θ => Real.pi * Real.cos (Real.pi * h) -
      Real.sin (Real.pi * h) * Real.pi *
        (((Real.sinc (r θ) - Real.cos (r θ)) / r θ) / Real.sinc (r θ)))
      (𝓝[<] 1) (𝓝 (Real.pi * Real.cos (Real.pi * h))) := by
    simpa only [mul_zero, sub_zero] using
      tendsto_const_nhds.sub (hrem.const_mul (Real.sin (Real.pi * h) * Real.pi))
  apply hlim.congr'
  filter_upwards [(eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with θ hθ₀ hθ₁
  have hθ : θ < 1 := hθ₁
  have hn : 1 - θ ≠ 0 := (sub_pos.mpr hθ).ne'
  have hrn : r θ ≠ 0 := mul_ne_zero Real.pi_ne_zero hn
  have hsine : Real.sin (r θ) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos
    (sub_pos.mpr hθ)) (by nlinarith [mul_pos Real.pi_pos hθ₀])).ne'
  have he : Real.pi * θ = Real.pi - r θ := by dsimp [r]; ring
  rw [show Real.pi * (θ - h) = Real.pi * θ - Real.pi * h by ring, Real.sin_sub,
    he, Real.sin_pi_sub, Real.cos_pi_sub, Real.sinc_of_ne_zero hrn]
  change _ - _ * _ * ((Real.sin (r θ) / r θ - Real.cos (r θ)) / r θ /
    (Real.sin (r θ) / r θ)) = _
  simp only [r] at hrn hsine ⊢
  field_simp [Real.pi_ne_zero, hn, hsine]
  ring

/-- At index one the jump coefficients agree and the drift is `cos (π h)`.
The positive branch uses `(x-1)/x` for compensation, which has the same
compensation integral as the unit cutoff against the index-one jump density. -/
@[expose] noncomputable def stablePowerIntegralAtOne (h u : ℝ) : ℝ :=
  u * Real.cos (Real.pi * h) + Real.sin (Real.pi * h) / Real.pi *
    ((∫ t in Ioo (0 : ℝ) 1, stablePositiveBeta 1 u t) +
      (∫ t in Ioo (0 : ℝ) 1, stableNegativeBeta 1 u t) - 1)

private theorem continuousAt_Gamma_pos {x : ℝ} (hx : 0 < x) : ContinuousAt Real.Gamma x :=
  (Real.differentiableAt_Gamma (fun n hn => by linarith [show (0 : ℝ) ≤ n by positivity])).continuousAt

/-- The compensated index-one stable power integral has the same Gamma value as
the indices on either side. The two singular drift corrections are combined before taking the limit. -/
theorem stablePowerIntegralAtOne_eq_gamma {h u : ℝ} (hu₀ : -1 < u) (hu₁ : u < 1) :
    stablePowerIntegralAtOne h u =
      Real.sin (Real.pi * (u - h)) / Real.pi * Real.Gamma (1 - u) * Real.Gamma (1 + u) := by
  let B (θ : ℝ) := KappaTheta.densityConstant θ *
      (Real.sin (Real.pi * (θ - h)) * (∫ t in Ioo (0 : ℝ) 1, stablePositiveBeta θ u t) +
        Real.sin (Real.pi * h) * ((∫ t in Ioo (0 : ℝ) 1, stableNegativeBeta θ u t) - 1 / θ) +
        u * (Real.pi * Real.sin (Real.pi * (θ - h)) / Real.sin (Real.pi * θ) -
          Real.sin (Real.pi * h) / (1 - θ)))
  let V (θ : ℝ) := Real.sin (Real.pi * (u - h)) / Real.pi *
    Real.Gamma (θ - u) * Real.Gamma (1 + u)
  have hd : Tendsto KappaTheta.densityConstant (𝓝[<] (1 : ℝ)) (𝓝 (1 / Real.pi)) := by
    have ha : ContinuousAt (fun θ : ℝ => θ + 1) 1 := by fun_prop
    have hg : ContinuousAt Real.Gamma ((fun θ : ℝ => θ + 1) 1) :=
      continuousAt_Gamma_pos (by norm_num)
    have hG : ContinuousAt (fun θ : ℝ => Real.Gamma (θ + 1)) 1 := by
      change ContinuousAt (Real.Gamma ∘ fun θ : ℝ => θ + 1) 1
      exact ContinuousAt.comp (f := fun θ : ℝ => θ + 1) (x := (1 : ℝ)) hg ha
    have hG' : Tendsto (fun θ : ℝ => Real.Gamma (θ + 1)) (𝓝[<] (1 : ℝ)) (𝓝 (Real.Gamma 2)) := by
      simpa only [one_add_one_eq_two] using hG.tendsto.mono_left nhdsWithin_le_nhds
    change Tendsto (fun θ : ℝ => Real.Gamma (θ + 1) / Real.pi) _ _
    simpa only [Real.Gamma_two] using hG'.div_const Real.pi
  have hs : ContinuousAt (fun θ : ℝ => Real.sin (Real.pi * (θ - h))) 1 := by fun_prop
  have hi : Tendsto (fun θ : ℝ => 1 / θ) (𝓝[<] 1) (𝓝 1) := by
    simpa [one_div] using (tendsto_id.inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)).mono_left nhdsWithin_le_nhds
  have hB : Tendsto B (𝓝[<] 1) (𝓝 (stablePowerIntegralAtOne h u)) := by
    have ht := hd.mul (((hs.tendsto.mono_left nhdsWithin_le_nhds).mul
      (tendsto_integral_stablePositiveBeta hu₁)).add
        ((tendsto_integral_stableNegativeBeta hu₀).sub hi |>.const_mul (Real.sin (Real.pi * h))) |>.add
          ((tendsto_stable_index_drift h).const_mul u))
    have he : (1 / Real.pi) *
      (Real.sin (Real.pi * (1 - h)) * (∫ t in Ioo (0 : ℝ) 1, stablePositiveBeta 1 u t) +
        Real.sin (Real.pi * h) * ((∫ t in Ioo (0 : ℝ) 1, stableNegativeBeta 1 u t) - 1) +
        u * (Real.pi * Real.cos (Real.pi * h))) = stablePowerIntegralAtOne h u := by
      rw [stablePowerIntegralAtOne, show Real.pi * (1 - h) = Real.pi - Real.pi * h by ring,
        Real.sin_pi_sub]
      field_simp
      ring
    exact he ▸ ht
  have hV : ContinuousAt V 1 := by
    have hg : ContinuousAt (fun θ : ℝ => Real.Gamma (θ - u)) 1 := by
      change ContinuousAt (Real.Gamma ∘ fun θ : ℝ => θ - u) 1
      exact ContinuousAt.comp (f := fun θ : ℝ => θ - u) (x := (1 : ℝ))
        (continuousAt_Gamma_pos (sub_pos.mpr hu₁))
        (show ContinuousAt (fun θ : ℝ => θ - u) 1 by fun_prop)
    exact (continuousAt_const.mul hg).mul continuousAt_const
  have hBV : B =ᶠ[𝓝[<] 1] V := by
    filter_upwards [(eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
      (eventually_gt_nhds hu₁).filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin] with θ hθ₀ huθ hθ₁
    have hθ : θ < 1 := hθ₁
    have hrefl := Real.Gamma_mul_Gamma_one_sub (-θ)
    rw [show 1 - -θ = θ + 1 by ring, mul_neg, Real.sin_neg, div_neg] at hrefl
    dsimp only [B, V]
    rw [integral_stablePositiveBeta hθ₀ (by linarith) hθ.ne huθ, hrefl,
      integral_stableNegativeBeta hθ₀ (by linarith) hθ.ne hu₀, mul_neg]
    rw [← stable_power_gamma hθ₀ (by linarith) hθ.ne hu₀ huθ]
    ring
  exact tendsto_nhds_unique (hB.congr' hBV) (hV.tendsto.mono_left nhdsWithin_le_nhds)

end GrowthFragmentationMartingales.P52
