/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.KappaTheta.Beta
public import GrowthFragmentationMartingales.Statements.Section5

public section

open MeasureTheory Set

namespace GrowthFragmentationMartingales.P52

private theorem inv_gamma_succ (x : ℝ) :
    (Real.Gamma x)⁻¹ = x * (Real.Gamma (x + 1))⁻¹ := by
  apply Complex.ofReal_injective
  push_cast
  simpa only [← Complex.ofReal_add, ← Complex.ofReal_one, Complex.Gamma_ofReal] using
    Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (x : ℂ)

/-- Two ordinary Beta transforms factor eq:phiplus on the full convolution strip.
The reciprocal Gamma recurrence includes zeros at the poles of Gamma. -/
theorem hyperPhi_eq_beta_integrals_on_strip {βh γ γh z : ℝ}
    (hγ : γ < 1) (hγh : γh < 1) (hz : z < γ)
    (harg : 0 < βh + γh + z) :
    hyperPhi βh γ γh z =
      z * (βh + z) / (Real.Gamma (1 - γ) * Real.Gamma (1 - γh)) *
        (∫ x in Ioo (0 : ℝ) 1, x ^ (γ - z - 1) * (1 - x) ^ (-γ)) *
        (∫ x in Ioo (0 : ℝ) 1, x ^ (βh + γh + z - 1) * (1 - x) ^ (-γh)) := by
  rw [show -γ = 1 - γ - 1 by ring, show -γh = 1 - γh - 1 by ring,
    KappaTheta.integral_beta_rpow (sub_pos.mpr hz) (sub_pos.mpr hγ),
    KappaTheta.integral_beta_rpow harg (sub_pos.mpr hγh),
    show γ - z + (1 - γ) = -z + 1 by ring,
    show βh + γh + z + (1 - γh) = (βh + z) + 1 by ring, hyperPhi]
  simp only [div_eq_mul_inv]
  rw [inv_gamma_succ (-z), inv_gamma_succ (βh + z)]
  field_simp [(Real.Gamma_pos_of_pos (sub_pos.mpr hγ)).ne',
    (Real.Gamma_pos_of_pos (sub_pos.mpr hγh)).ne']

/-- Two ordinary Beta transforms factor eq:phiplus on the positive moment interval. -/
theorem hyperPhi_eq_beta_integrals {βh γ γh z : ℝ} (_hβ : 0 < βh)
    (hγ : γ < 1) (hγh : γh < 1) (hz : z ∈ Ioo 0 γ)
    (harg : 0 < βh + γh + z) :
    hyperPhi βh γ γh z =
      z * (βh + z) / (Real.Gamma (1 - γ) * Real.Gamma (1 - γh)) *
        (∫ x in Ioo (0 : ℝ) 1, x ^ (γ - z - 1) * (1 - x) ^ (-γ)) *
        (∫ x in Ioo (0 : ℝ) 1, x ^ (βh + γh + z - 1) * (1 - x) ^ (-γh)) :=
  hyperPhi_eq_beta_integrals_on_strip hγ hγh hz.2 harg

theorem integrableOn_beta_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => x ^ (a - 1) * (1 - x) ^ (b - 1)) (Ioo 0 1) := by
  have hc := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (b : ℂ)) (by simpa) (by simpa))
  apply (Complex.reCLM.integrable_comp hc).congr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
  change (((x : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1))).re = _
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    ← Complex.ofReal_cpow hx.1.le, ← Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le),
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The Gamma ratio in the leading constant of the negative-jump density is
strictly increasing in its positive argument. -/
theorem strictMonoOn_gamma_ratio {γ : ℝ} (hγ : 0 < γ) :
    StrictMonoOn (fun x => Real.Gamma (x + γ) / Real.Gamma x) (Ioi 0) := by
  intro a ha b hb hab
  let f (z x : ℝ) := x ^ (z - 1) * (1 - x) ^ (γ - 1)
  have hlt : ∀ x ∈ Ioo (0 : ℝ) 1, f b x < f a x := by
    intro x hx
    exact mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_exponent_gt hx.1 hx.2 (by linarith))
      (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)
  have hfi : IntegrableOn (f a) (Ioo 0 1) := integrableOn_beta_rpow ha hγ
  have hgi : IntegrableOn (f b) (Ioo 0 1) := integrableOn_beta_rpow hb hγ
  have hpos : 0 < ∫ x in Ioo (0 : ℝ) 1, f a x - f b x := by
    apply (integral_pos_iff_support_of_nonneg_ae ?_ (hfi.sub hgi)).mpr
    · have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support (fun x => f a x - f b x) :=
        fun x hx => (sub_pos.mpr (hlt x hx)).ne'
      apply lt_of_lt_of_le _ (measure_mono hsub)
      rw [Measure.restrict_apply_self, Real.volume_Ioo]
      norm_num
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
      exact sub_nonneg.mpr (hlt x hx).le
  rw [integral_sub hfi hgi] at hpos
  change 0 < (∫ x in Ioo (0 : ℝ) 1, x ^ (a - 1) * (1 - x) ^ (γ - 1)) -
    (∫ x in Ioo (0 : ℝ) 1, x ^ (b - 1) * (1 - x) ^ (γ - 1)) at hpos
  rw [KappaTheta.integral_beta_rpow ha hγ, KappaTheta.integral_beta_rpow hb hγ,
    sub_pos,
    mul_comm (Real.Gamma a), mul_comm (Real.Gamma b),
    mul_div_assoc, mul_div_assoc] at hpos
  have hi := lt_of_mul_lt_mul_left hpos (Real.Gamma_pos_of_pos hγ).le
  change Real.Gamma (a + γ) / Real.Gamma a < Real.Gamma (b + γ) / Real.Gamma b
  simpa only [inv_div] using (inv_lt_inv₀ (div_pos (Real.Gamma_pos_of_pos ha)
    (Real.Gamma_pos_of_pos (add_pos ha hγ)))
    (div_pos (Real.Gamma_pos_of_pos hb) (Real.Gamma_pos_of_pos (add_pos hb hγ)))).mpr hi

end GrowthFragmentationMartingales.P52
