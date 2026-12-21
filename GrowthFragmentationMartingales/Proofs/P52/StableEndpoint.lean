/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.StablePowerIntegral
public import GrowthFragmentationMartingales.Proofs.P52.KilledCharacteristics

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P52

private noncomputable def endpointRatio (u : ℝ) : ℝ :=
  Real.Gamma (1 + u) / Real.Gamma (u - 1 / 2)

private theorem endpointRatio_eq {u : ℝ} (hu : u < 3 / 2) :
    endpointRatio u = stableKilledExponent (3 / 2) (1 / 2) u := by
  let z := u - 1 / 2
  have hg : Real.Gamma (1 - z) ≠ 0 := (Real.Gamma_pos_of_pos (by dsimp [z]; linarith)).ne'
  have he := Real.Gamma_mul_Gamma_one_sub z
  have hi : (Real.Gamma z)⁻¹ = Real.sin (Real.pi * z) / Real.pi * Real.Gamma (1 - z) := by
    by_cases hs : Real.sin (Real.pi * z) = 0
    · have hzero : Real.Gamma z * Real.Gamma (1 - z) = 0 := by simpa [hs] using he
      simp [(mul_eq_zero.mp hzero).resolve_right hg, hs]
    · have hp : Real.Gamma z ≠ 0 := by
        intro hz
        exact (div_ne_zero Real.pi_ne_zero hs) (by simpa [hz] using he.symm)
      field_simp
      linear_combination -(congrArg (fun a : ℝ => a * Real.sin (Real.pi * z)) he).trans
        (by field_simp)
  unfold endpointRatio stableKilledExponent
  rw [div_eq_mul_inv, show u - 1 / 2 = z by rfl, hi,
    show 1 - z = 3 / 2 - u by dsimp [z]; ring]
  ring

private theorem endpointGamma_pos : 0 < Real.Gamma (-3 / 2) := by
  have h₁ := Real.Gamma_add_one (show (-3 / 2 : ℝ) ≠ 0 by norm_num)
  have h₂ := Real.Gamma_add_one (show (-1 / 2 : ℝ) ≠ 0 by norm_num)
  have h₃ := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  ring_nf at h₁ h₂ h₃ ⊢
  linarith

private noncomputable def endpointDensity (e t : ℝ) : ℝ :=
  t ^ (-5 / 2 : ℝ) * (1 - t) ^ e / Real.Gamma (-3 / 2)

private theorem measurable_endpointDensity (e : ℝ) : Measurable (endpointDensity e) := by
  unfold endpointDensity
  fun_prop

private theorem endpointDensity_nonneg (e : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 ≤ endpointDensity e t :=
  div_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.2]) _))
    endpointGamma_pos.le

private noncomputable def endpointMeasure (e : ℝ) : Measure ℝ :=
  ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity
    fun t => ENNReal.ofReal (endpointDensity e t)).map (fun t => Real.log (1 - t))

private theorem endpointMeasure_null (e : ℝ) : endpointMeasure e (Ici 0) = 0 := by
  rw [endpointMeasure, Measure.map_apply (by fun_prop) measurableSet_Ici, withDensity_apply _ (by
    exact (by fun_prop : Measurable (fun t : ℝ => Real.log (1 - t))) measurableSet_Ici)]
  rw [Measure.restrict_restrict (by exact
    (by fun_prop : Measurable (fun t : ℝ => Real.log (1 - t))) measurableSet_Ici)]
  have he : (fun t : ℝ => Real.log (1 - t)) ⁻¹' Ici 0 ∩ Ioo (0 : ℝ) 1 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro t ⟨hl, ht⟩
    exact (not_le.mpr (Real.log_neg (by linarith [ht.2]) (by linarith [ht.1]))) hl
  rw [he, Measure.restrict_empty, lintegral_zero_measure]

private theorem endpointBeta {e q : ℝ} (he : -1 < e) (hq : 0 ≤ q) :
    IntegrableOn (fun t => endpointDensity e t * ((1 - t) ^ q - 1 + q * t)) (Ioo 0 1) ∧
    (∫ t in Ioo (0 : ℝ) 1, endpointDensity e t * ((1 - t) ^ q - 1 + q * t)) =
      endpointRatio (e + q) - endpointRatio e - q * (endpointRatio (e + 1) - endpointRatio e) := by
  let a := 1 + (e + q)
  let c := 1 + e
  let b : ℝ := -3 / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hc : 0 < c := by dsimp [c]; linarith
  have hb : -2 < b := by norm_num [b]
  have hpoint {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
      (t ^ (b - 1) * ((1 - t) ^ (a - 1) + (a - c - 1) * (1 - t) ^ (c - 1) +
        (c - a) * (1 - t) ^ c)) / Real.Gamma b =
      endpointDensity e t * ((1 - t) ^ q - 1 + q * t) := by
    have hu : 0 < 1 - t := by linarith [ht.2]
    have hb' : b - 1 = (-5 / 2 : ℝ) := by norm_num [b]
    rw [hb', show a - 1 = e + q by dsimp [a]; ring,
      show a - c - 1 = q - 1 by dsimp [a, c]; ring,
      show c - 1 = e by dsimp [c]; ring,
      show c - a = -q by dsimp [a, c]; ring,
      show c = e + 1 by dsimp [c]; ring, Real.rpow_add hu, Real.rpow_add hu, Real.rpow_one]
    unfold endpointDensity b
    ring
  refine ⟨IntegrableOn.congr_fun ((integrableOn_compensated_beta_three ha hc hb).div_const (Real.Gamma b))
    (fun t ht => hpoint ht) measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo (fun t ht => (hpoint ht).symm), integral_div,
    compensated_beta_three ha hc hb (by norm_num [b]) (by norm_num [b])]
  have hg : Real.Gamma b ≠ 0 := endpointGamma_pos.ne'
  rw [mul_div_cancel_left₀ _ hg]
  unfold endpointRatio
  rw [show b + a = e + q - 1 / 2 by dsimp [b, a]; ring,
    show b + c = e - 1 / 2 by dsimp [b, c]; ring,
    show b + (c + 1) = e + 1 - 1 / 2 by dsimp [b, c]; ring,
    show c + 1 = 1 + (e + 1) by dsimp [c]; ring]
  dsimp only [a, c]
  ring

private theorem endpointIntegrableSq {e : ℝ} (he : -1 < e) :
    IntegrableOn (fun t => endpointDensity e t * t ^ 2) (Ioo 0 1) := by
  refine (endpointBeta he (show (0 : ℝ) ≤ 2 by norm_num)).1.congr_fun ?_ measurableSet_Ioo
  intro t _
  simp only [Real.rpow_two]
  ring

private theorem endpointMeasure_minSq {e : ℝ} (he : -1 < e) :
    ∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂endpointMeasure e < ∞ := by
  rw [endpointMeasure, lintegral_map (by fun_prop) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_endpointDensity _).ennreal_ofReal (by fun_prop)]
  have hfin : (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (4 * (endpointDensity e t * t ^ 2))) < ∞ :=
    (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
      mul_nonneg (by norm_num) (mul_nonneg (endpointDensity_nonneg e ht) (sq_nonneg _)))).mp
      ((endpointIntegrableSq he).const_mul 4).hasFiniteIntegral
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hfin
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  change t ∈ Ioo (0 : ℝ) 1 at ht
  have hu : 0 < 1 - t := by linarith [ht.2]
  have hl := Real.log_neg hu (by linarith [ht.1])
  have hb : min 1 ((Real.log (1 - t)) ^ 2) ≤ 4 * t ^ 2 := by
    by_cases ht' : 1 / 2 ≤ t
    · exact (min_le_left _ _).trans (by nlinarith [ht.1])
    · have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
      rw [Real.log_inv] at hlog
      have hh : (1 - t)⁻¹ - 1 ≤ 2 * t := by
        rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ hu]
        nlinarith [mul_nonneg ht.1.le (show 0 ≤ 1 - 2 * t by linarith)]
      exact (min_le_right _ _).trans (by
        nlinarith [mul_nonneg (show 0 ≤ 2 * t + -Real.log (1 - t) by linarith)
          (show 0 ≤ 2 * t - -Real.log (1 - t) by linarith)])
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (endpointDensity_nonneg e ht)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [mul_le_mul_of_nonneg_left hb (endpointDensity_nonneg e ht)]

/-- The spectrally negative stable log characteristics at index three halves, tilted by the
terminal power `e`. The jump measure is the logarithmic image of a single Beta density. -/
noncomputable def stableEndpointCharacteristics {e : ℝ} (he : e ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    Characteristics where
  sigmaSq := 0
  drift := endpointRatio (e + 1) - endpointRatio e
  levy := endpointMeasure e
  killing := (-endpointRatio e).toNNReal
  levy_zero := measure_mono_null (singleton_subset_iff.mpr le_rfl) (endpointMeasure_null e)
  lintegral_min_sq_lt_top := endpointMeasure_minSq (by linarith [he.1])
  exists_exp_moment := ⟨1, zero_lt_one, by
    rw [Measure.restrict_eq_zero.mpr (measure_mono_null (Ioi_subset_Ici_self.trans
      (Ici_subset_Ici.mpr zero_le_one)) (endpointMeasure_null e)),
      lintegral_zero_measure]
    exact ENNReal.zero_lt_top⟩

private theorem endpointSmall_eq {e q : ℝ} (he : -1 < e) (hq : 0 ≤ q) :
    (∫ y in Iic 1, N2Shift.smallIntegrand q y ∂endpointMeasure e) =
      endpointRatio (e + q) - endpointRatio e - q * (endpointRatio (e + 1) - endpointRatio e) := by
  have hsub : endpointMeasure e (Iic (1 : ℝ))ᶜ = 0 :=
    measure_mono_null (by simpa only [compl_Iic] using (Ioi_subset_Ici_self.trans
      (Ici_subset_Ici.mpr zero_le_one) : Ioi (1 : ℝ) ⊆ Ici 0)) (endpointMeasure_null e)
  have hrest := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsub)
  rw [hrest, endpointMeasure, integral_map (by fun_prop) (by unfold N2Shift.smallIntegrand; fun_prop),
    integral_withDensity_eq_integral_toReal_smul (measurable_endpointDensity _).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine (setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)).trans (endpointBeta he hq).2
  have hp : 0 < 1 - t := by linarith [ht.2]
  rw [ENNReal.toReal_ofReal (endpointDensity_nonneg e ht), smul_eq_mul]
  unfold N2Shift.smallIntegrand
  rw [mul_comm q, ← Real.rpow_def_of_pos hp, Real.exp_log hp]
  ring

/-- At the spectrally negative endpoint, the one-sided compensated Beta integral
recovers the stable Gamma symbol on the full positive moment interval used for
the clock change. -/
theorem stableEndpointCharacteristics_psi {e q : ℝ} (he : e ∈ Icc (-1 / 2 : ℝ) (1 / 2))
    (hq : 0 ≤ q) (hqe : e + q < 3 / 2) :
    (stableEndpointCharacteristics he).Psi q = (stableKilledExponent (3 / 2) (1 / 2) (e + q) : EReal) := by
  have hn : endpointRatio e ≤ 0 := by
    rw [endpointRatio_eq (by linarith [he.2])]
    have ha : 0 ≤ Real.Gamma (3 / 2 - e) := (Real.Gamma_pos_of_pos (by linarith [he.2])).le
    have hb : 0 ≤ Real.Gamma (1 + e) := (Real.Gamma_pos_of_pos (by linarith [he.1])).le
    have hs : Real.sin (Real.pi * (e - 1 / 2)) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le
        (sub_nonpos.mpr he.2)) (by
          nlinarith [mul_nonneg Real.pi_pos.le (show 0 ≤ e + 1 / 2 by linarith [he.1])])
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hs Real.pi_pos.le) ha) hb
  have hz : (endpointMeasure e).restrict (Ioi (1 : ℝ)) = 0 :=
    Measure.restrict_eq_zero.mpr (measure_mono_null (Ioi_subset_Ici_self.trans
      (Ici_subset_Ici.mpr zero_le_one)) (endpointMeasure_null e))
  unfold Characteristics.Psi
  simp only [stableEndpointCharacteristics, NNReal.coe_zero, zero_mul, zero_div, add_zero,
    hz, lintegral_zero_measure, EReal.coe_ennreal_zero, Real.coe_toNNReal _ (neg_nonneg.mpr hn), neg_neg]
  change ((endpointRatio e + (endpointRatio (e + 1) - endpointRatio e) * q +
    ∫ y in Iic 1, N2Shift.smallIntegrand q y ∂endpointMeasure e : ℝ) : EReal) = _
  rw [endpointSmall_eq (by linarith [he.1]) hq, ← endpointRatio_eq hqe]
  congr 1
  ring

end GrowthFragmentationMartingales.P52
