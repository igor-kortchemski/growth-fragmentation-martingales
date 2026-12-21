/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.HyperBeta

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P52

open KappaTheta

/-- The locally largest ratio density on the negative-jump branch. -/
noncomputable def leftDensity (θ h x : ℝ) : ℝ :=
  Real.sin (Real.pi * h) * (densityConstant θ * x ^ (-θ - 1) * (1 - x) ^ (-θ - 1))

/-- The locally largest ratio density on the positive-jump branch. -/
noncomputable def rightDensity (θ h x : ℝ) : ℝ :=
  Real.sin (Real.pi * (θ - h)) * (densityConstant θ * x ^ (-θ - 1) * (x - 1) ^ (-θ - 1))

noncomputable def candidateRatio (θ h : ℝ) : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Ioo (1 / 2) 1)).withDensity
      (fun x => ENNReal.ofReal (leftDensity θ h x)) +
    ((volume : Measure ℝ).restrict (Ioi 1)).withDensity
      (fun x => ENNReal.ofReal (rightDensity θ h x))

noncomputable def candidateLevy (θ h : ℝ) : Measure ℝ :=
  (candidateRatio θ h).map Real.log

theorem sin_pi_nonneg {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    0 ≤ Real.sin (Real.pi * a) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ha.1.le)
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ha.2.le Real.pi_pos.le)

theorem leftDensity_nonneg {θ h x : ℝ} (hθ : 0 < θ) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ioo (1 / 2 : ℝ) 1) : 0 ≤ leftDensity θ h x :=
  mul_nonneg (sin_pi_nonneg hh) <|
    mul_nonneg (mul_nonneg (densityConstant_pos (by linarith)).le
      (Real.rpow_nonneg (by linarith [hx.1]) _)) (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)

theorem rightDensity_nonneg {θ h x : ℝ} (hθ : 0 < θ) (hγ : θ - h ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ioi (1 : ℝ)) : 0 ≤ rightDensity θ h x :=
  mul_nonneg (sin_pi_nonneg hγ) <|
    mul_nonneg (mul_nonneg (densityConstant_pos (by linarith)).le
      (Real.rpow_nonneg (zero_le_one.trans hx.le) _)) (Real.rpow_nonneg (sub_nonneg.mpr hx.le) _)

private theorem candidateLevy_null {θ h : ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hleft : Disjoint (Real.log ⁻¹' s) (Ioo (1 / 2 : ℝ) 1))
    (hright : Disjoint (Real.log ⁻¹' s) (Ioi (1 : ℝ))) :
    candidateLevy θ h s = 0 := by
  rw [candidateLevy, Measure.map_apply Real.measurable_log hs, candidateRatio, Measure.add_apply,
    withDensity_apply _ (Real.measurable_log hs), withDensity_apply _ (Real.measurable_log hs),
    Measure.restrict_restrict (Real.measurable_log hs),
    Measure.restrict_restrict (Real.measurable_log hs), hleft.inter_eq, hright.inter_eq]
  simp

theorem candidateLevy_zero (θ h : ℝ) : candidateLevy θ h {0} = 0 := by
  apply candidateLevy_null (measurableSet_singleton _)
  · exact Set.disjoint_left.mpr fun x hx hx' =>
      (Real.log_neg (by linarith [hx'.1]) hx'.2).ne (show Real.log x = 0 from hx)
  · exact Set.disjoint_left.mpr fun x hx hx' =>
      (Real.log_pos hx').ne' (show Real.log x = 0 from hx)

theorem candidateLevy_Iio_bound (θ h : ℝ) : candidateLevy θ h (Iio (-Real.log 2)) = 0 := by
  have hd : Disjoint (Real.log ⁻¹' Iio (-Real.log 2)) (Ioi (1 / 2 : ℝ)) := by
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    have he := Real.exp_lt_exp.mpr (show Real.log x < -Real.log 2 from hx)
    rw [Real.exp_log (by linarith [show (1 / 2 : ℝ) < x from hx']),
      Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at he
    linarith [show (1 / 2 : ℝ) < x from hx']
  exact candidateLevy_null measurableSet_Iio (hd.mono_right fun _ hx => hx.1)
    (hd.mono_right fun _ hx => lt_trans (by norm_num) hx)

theorem lintegral_candidateLevy (θ h : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂candidateLevy θ h =
      (∫⁻ x in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (leftDensity θ h x) * f (Real.log x)) +
      (∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (rightDensity θ h x) * f (Real.log x)) := by
  have hcomp : Measurable (fun x => f (Real.log x)) := hf.comp Real.measurable_log
  rw [candidateLevy, lintegral_map hf Real.measurable_log, candidateRatio, lintegral_add_measure,
    lintegral_withDensity_eq_lintegral_mul _ (by unfold leftDensity; fun_prop) hcomp,
    lintegral_withDensity_eq_lintegral_mul _ (by unfold rightDensity; fun_prop) hcomp]
  rfl

private theorem left_moment {θ h p : ℝ} (hθ : 0 < θ) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hp : θ < p) {f : ℝ → ℝ≥0∞} (C : ℝ≥0)
    (hf : ∀ x ∈ Ioo (1 / 2 : ℝ) 1, f x ≤ ENNReal.ofReal ((C : ℝ) * (1 - x) ^ p)) :
    ∫⁻ x in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (leftDensity θ h x) * f x < ∞ := by
  simp only [leftDensity, ENNReal.ofReal_mul (sin_pi_nonneg hh)]
  simp_rw [mul_assoc (ENNReal.ofReal (Real.sin (Real.pi * h)))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (left_lintegral_rpow_lt_top (by linarith) hp C hf)

private theorem right_majorant_integrable {θ r : ℝ} (hθ : θ < 2) (hr : r < 2 * θ + 1) :
    IntegrableOn (fun x : ℝ => x ^ (r - 2 * θ - 2) * (1 - x⁻¹) ^ (1 - θ)) (Ioi 1) := by
  rw [integrableOn_Ioi_one_inv]
  refine IntegrableOn.congr_fun
    (integrableOn_beta_rpow (a := 2 * θ + 1 - r) (b := 2 - θ) (by linarith) (by linarith))
    (fun t ht => ?_) measurableSet_Ioo
  rw [inv_inv, Real.inv_rpow ht.1.le, ← Real.rpow_two (t⁻¹), Real.inv_rpow ht.1.le,
    ← Real.rpow_neg ht.1.le, ← Real.rpow_neg ht.1.le,
    show (2 - θ) - 1 = 1 - θ by ring]
  suffices he : t ^ (2 * θ + 1 - r - 1) = t ^ (-(2 : ℝ)) * t ^ (-(r - 2 * θ - 2)) by
    rw [he]; ring
  rw [← Real.rpow_add ht.1]
  congr 1
  ring

private theorem right_moment {θ h r : ℝ} (hθ : 0 < θ) (htwo : θ < 2)
    (hγ : θ - h ∈ Ioo (0 : ℝ) 1) (hr : r < 2 * θ + 1)
    {f : ℝ → ℝ≥0∞} (C : ℝ≥0)
    (hf : ∀ x ∈ Ioi (1 : ℝ),
      f x ≤ ENNReal.ofReal ((C : ℝ) * x ^ r * (1 - x⁻¹) ^ 2)) :
    ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (rightDensity θ h x) * f x < ∞ := by
  let K := Real.sin (Real.pi * (θ - h)) * densityConstant θ * (C : ℝ)
  let g (x : ℝ) := K * (x ^ (r - 2 * θ - 2) * (1 - x⁻¹) ^ (1 - θ))
  have hi : IntegrableOn g (Ioi 1) := (right_majorant_integrable htwo hr).const_mul K
  have hK : 0 ≤ K := mul_nonneg
    (mul_nonneg (sin_pi_nonneg hγ) (densityConstant_pos (by linarith)).le) C.coe_nonneg
  have hg : ∀ᵐ x ∂volume.restrict (Ioi (1 : ℝ)), 0 ≤ g x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg hK (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hx.le) _)
      (Real.rpow_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hx.le)) _))
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) ((hasFiniteIntegral_iff_ofReal hg).mp hi.hasFiniteIntegral)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hx₁ : 0 < 1 - x⁻¹ := sub_pos.mpr ((inv_lt_one₀ hx₀).mpr hx)
  calc
    _ ≤ ENNReal.ofReal (rightDensity θ h x) *
        ENNReal.ofReal ((C : ℝ) * x ^ r * (1 - x⁻¹) ^ 2) := by gcongr; exact hf x hx
    _ = ENNReal.ofReal (g x) := by
      rw [← ENNReal.ofReal_mul (rightDensity_nonneg hθ hγ hx)]
      congr 1
      unfold rightDensity
      dsimp only [g, K]
      rw [show x - 1 = x * (1 - x⁻¹) by field_simp [hx₀.ne'],
        Real.mul_rpow hx₀.le hx₁.le]
      have hxp : x ^ (r - 2 * θ - 2) = x ^ (-θ - 1) * x ^ (-θ - 1) * x ^ r := by
        rw [← Real.rpow_add hx₀, ← Real.rpow_add hx₀]
        congr 1
        ring
      rw [hxp, show 1 - θ = (-θ - 1) + 2 by ring, Real.rpow_add hx₁, Real.rpow_two]
      ring

private theorem log_sq_le_left {x : ℝ} (hx : x ∈ Ioo (1 / 2 : ℝ) 1) :
    Real.log x ^ 2 ≤ 4 * (1 - x) ^ 2 := by
  have hxpos : 0 < x := by linarith [hx.1]
  have hlog : Real.log x ≤ 0 := Real.log_nonpos hxpos.le hx.2.le
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hxpos)
  rw [Real.log_inv] at hinv
  have hdiv : x⁻¹ - 1 = (1 - x) / x := by field_simp
  have hbound : (1 - x) / x ≤ 2 * (1 - x) := by
    apply (div_le_iff₀ hxpos).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2.le) (show 0 ≤ 2 * x - 1 by linarith [hx.1])]
  have hneg := hinv.trans (hdiv ▸ hbound)
  calc
    Real.log x ^ 2 = (-Real.log x) ^ 2 := by ring
    _ ≤ (2 * (1 - x)) ^ 2 := by gcongr; exact neg_nonneg.mpr hlog
    _ = _ := by ring

private theorem min_sq_le_right {x : ℝ} (hx : 1 < x) :
    min 1 (Real.log x ^ 2) ≤ 4 * (1 - x⁻¹) ^ 2 := by
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hpos : 0 ≤ 1 - x⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hx.le)
  by_cases h : x ≤ 2
  · have hlog : 0 ≤ Real.log x := Real.log_nonneg hx.le
    have hbound : x - 1 ≤ 2 * (1 - x⁻¹) := by
      rw [show 1 - x⁻¹ = (x - 1) / x by field_simp [hx₀.ne'], ← mul_div_assoc]
      exact (le_div_iff₀ hx₀).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx.le)])
    calc
      _ ≤ Real.log x ^ 2 := min_le_right _ _
      _ ≤ (2 * (1 - x⁻¹)) ^ 2 := by gcongr; exact (Real.log_le_sub_one_of_pos hx₀).trans hbound
      _ = _ := by ring
  · have hi : x⁻¹ ≤ 1 / 2 := by
      simpa only [one_div] using (inv_le_inv₀ hx₀ (by norm_num : (0 : ℝ) < 2)).mpr (le_of_not_ge h)
    exact (min_le_left _ _).trans (by nlinarith [mul_nonneg hpos (show 0 ≤ 1 / 2 - x⁻¹ by linarith)])

theorem candidateLevy_min_sq {θ h : ℝ} (hθ : 0 < θ) (htwo : θ < 2)
    (hh : h ∈ Ioo (0 : ℝ) 1) (hγ : θ - h ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂candidateLevy θ h < ∞ := by
  rw [lintegral_candidateLevy θ h (by fun_prop), ENNReal.add_lt_top]
  constructor
  · apply left_moment hθ hh htwo 4
    intro x hx
    exact ENNReal.ofReal_le_ofReal (by simpa only [NNReal.coe_ofNat, Real.rpow_two] using
      (min_le_right 1 (Real.log x ^ 2)).trans (log_sq_le_left hx))
  · apply right_moment hθ htwo hγ (r := 0) (by linarith) 4
    intro x hx
    exact ENNReal.ofReal_le_ofReal (by simpa only [NNReal.coe_ofNat, Real.rpow_zero, mul_one]
      using (min_sq_le_right hx))

theorem candidateLevy_exp {θ h q : ℝ} (hθ : 0 < θ) (htwo : θ < 2)
    (hh : h ∈ Ioo (0 : ℝ) 1) (hγ : θ - h ∈ Ioo (0 : ℝ) 1) (hq : q < 2 * θ + 1) :
    ∫⁻ y in Ioi 1, ENNReal.ofReal (Real.exp (q * y)) ∂candidateLevy θ h < ∞ := by
  rw [← lintegral_indicator measurableSet_Ioi,
    lintegral_candidateLevy θ h ((by fun_prop : Measurable (fun y => ENNReal.ofReal (Real.exp (q * y)))).indicator
      measurableSet_Ioi), ENNReal.add_lt_top]
  constructor
  · apply left_moment hθ hh htwo 0
    intro x hx
    rw [indicator_of_notMem (show Real.log x ∉ Ioi (1 : ℝ) from fun hy =>
      (Real.log_neg (by linarith [hx.1]) hx.2).not_gt (zero_lt_one.trans hy))]
    exact zero_le
  · apply right_moment hθ htwo hγ hq 4
    intro x hx
    by_cases hy : Real.log x ∈ Ioi (1 : ℝ)
    · rw [indicator_of_mem hy]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.rpow_def_of_pos (zero_lt_one.trans hx), mul_comm (Real.log x) q, NNReal.coe_ofNat]
      have hx₂ : 2 < x := by
        have he := Real.exp_lt_exp.mpr (show 1 < Real.log x from hy)
        rw [Real.exp_log (zero_lt_one.trans hx)] at he
        have h₂ : (2 : ℝ) < Real.exp 1 := by
          simpa only [one_add_one_eq_two] using (Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num))
        exact h₂.trans he
      have hi : x⁻¹ ≤ 1 / 2 := by
        simpa only [one_div] using
          (inv_le_inv₀ (zero_lt_one.trans hx) (by norm_num : (0 : ℝ) < 2)).mpr hx₂.le
      have hb : 1 ≤ 4 * (1 - x⁻¹) ^ 2 := by nlinarith [sq_nonneg (x⁻¹ - 1 / 2)]
      nlinarith [mul_nonneg (Real.exp_nonneg (q * Real.log x)) (sub_nonneg.mpr hb)]
    · rw [indicator_of_notMem hy]
      exact zero_le

theorem candidateLevy_daughter {θ h q : ℝ} (hθ : 0 < θ) (htwo : θ < 2)
    (hh : h ∈ Ioo (0 : ℝ) 1) (hγ : θ - h ∈ Ioo (0 : ℝ) 1) (hq : θ < q) :
    ∫⁻ y in Iio 0, ENNReal.ofReal ((1 - Real.exp y) ^ q) ∂candidateLevy θ h < ∞ := by
  rw [← lintegral_indicator measurableSet_Iio,
    lintegral_candidateLevy θ h ((by fun_prop : Measurable (fun y => ENNReal.ofReal ((1 - Real.exp y) ^ q))).indicator
      measurableSet_Iio), ENNReal.add_lt_top]
  constructor
  · apply left_moment hθ hh hq 1
    intro x hx
    have hx₀ : 0 < x := by linarith [hx.1]
    rw [indicator_of_mem (show Real.log x ∈ Iio (0 : ℝ) from Real.log_neg hx₀ hx.2),
      Real.exp_log hx₀, NNReal.coe_one, one_mul]
  · apply right_moment hθ htwo hγ (r := 0) (by linarith) 0
    intro x hx
    rw [indicator_of_notMem (show Real.log x ∉ Iio (0 : ℝ) from not_lt.mpr (Real.log_nonneg hx.le))]
    exact zero_le

/-- Characteristics with the two weighted branches, and free cutoff drift and killing. -/
noncomputable def candidateCharacteristics {θ h : ℝ} (hθ : 0 < θ) (htwo : θ < 2)
    (hh : h ∈ Ioo (0 : ℝ) 1) (hγ : θ - h ∈ Ioo (0 : ℝ) 1) (b : ℝ) (k : ℝ≥0) :
    Characteristics where
  sigmaSq := 0
  drift := b
  levy := candidateLevy θ h
  killing := k
  levy_zero := candidateLevy_zero θ h
  lintegral_min_sq_lt_top := candidateLevy_min_sq hθ htwo hh hγ
  exists_exp_moment := ⟨1, zero_lt_one, candidateLevy_exp hθ htwo hh hγ (by linarith)⟩

end GrowthFragmentationMartingales.P52
