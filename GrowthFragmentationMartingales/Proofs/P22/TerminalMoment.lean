/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P22.CellJumps
public import GrowthFragmentationMartingales.Proofs.P22.InfiniteMoment

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Probability

namespace GrowthFragmentationMartingales.N5

open Classical N2Shift

private theorem negativeMoment_ne_zero {c : Characteristics} (q : ℝ)
    (hneg : c.levy (Iio 0) ≠ 0) : negativeMoment c q ≠ 0 := by
  intro hz
  have hm : Measurable (fun z : ℝ => ENNReal.ofReal ((1 - Real.exp z) ^ q)) := by fun_prop
  have hae := (lintegral_eq_zero_iff hm).mp hz
  apply hneg
  have hempty : ∀ᵐ z ∂c.levy.restrict (Iio 0), False := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Iio] with z hzero hz
    exact (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (one_sub_exp_pos hz) q))) hzero
  rw [ae_iff] at hempty
  simpa only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] using hempty

private theorem lebNN_Ioi_zero_top : lebNN (Ioi (0 : ℝ≥0)) = ⊤ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  simpa only [lebNN_Ioc, tsub_zero] using
    measure_mono (μ := lebNN) (show Ioc (0 : ℝ≥0) r ⊆ Ioi 0 from fun _ h => h.1)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} {c : Characteristics}

private theorem lintegral_driverJumpPowerSum_of_psi_top (hξ : IsDriver c ξ ζ μ) {q : ℝ}
    (hq : 0 ≤ q) (hψ : c.Psi q = ⊤) (hneg : c.levy (Iio 0) ≠ 0) :
    (∫⁻ w, driverJumpPowerSum q (ξ w) (ζ w) ⊤ ∂μ) = ⊤ := by
  let H (p : ℝ≥0 × ℝ × ℝ) :=
    ENNReal.ofReal (Real.exp (q * p.2.1)) * negativeMarkPower q p.2.2
  have hH : Measurable H := (by fun_prop : Measurable (fun p : ℝ≥0 × ℝ × ℝ =>
    ENNReal.ofReal (Real.exp (q * p.2.1)))).mul
      ((measurable_negativeMarkPower q).comp measurable_snd.snd)
  simp only [driverJumpPowerSum, le_top, and_true]
  rw [show (∫⁻ w, ∑' s : PlanarMapsGrowthFragmentations.Xi.jumpTimes (ξ w),
      if (s.1 : ℝ≥0∞) < ζ w then H (s.1, Function.leftLim (ξ w) s.1,
        PlanarMapsGrowthFragmentations.Xi.signedJump (ξ w) s.1) else 0 ∂μ) = _ from
    compensation_killed hξ hH]
  have htime (s : ℝ≥0) (hs : 0 < s) :
      (∫⁻ w, ∫⁻ z, (if (s : ℝ≥0∞) < ζ w then H (s, ξ w s, z) else 0) ∂c.levy ∂μ) = ⊤ := by
    have hmark (w : Ω) : (∫⁻ z, (if (s : ℝ≥0∞) < ζ w then H (s, ξ w s, z) else 0) ∂c.levy) =
        (if (s : ℝ≥0∞) < ζ w then ENNReal.ofReal (Real.exp (q * ξ w s)) else 0) *
          negativeMoment c q := by
      by_cases hw : (s : ℝ≥0∞) < ζ w
      · simp only [hw, H, ite_true]
        rw [lintegral_const_mul _ (measurable_negativeMarkPower q), lintegral_negativeMarkPower]
      · simp [hw]
    have hm : Measurable (fun w => if (s : ℝ≥0∞) < ζ w then
        ENNReal.ofReal (Real.exp (q * ξ w s)) else 0) :=
      ((measurable_const.mul (hξ.measurable s)).exp.ennreal_ofReal).ite
        (measurableSet_lt measurable_const hξ.measurable_lifetime) measurable_const
    simp_rw [hmark]
    rw [lintegral_mul_const _ hm, lintegral_killed_exp_factor hξ,
      lintegral_driver_exp_of_psi_top hξ hq hψ hs,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne',
      ENNReal.top_mul (negativeMoment_ne_zero q hneg)]
  rw [lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono htime),
    lintegral_const, Measure.restrict_apply_univ, lebNN_Ioi_zero_top]
  simp

private theorem lintegral_lebNN_exp_of_nonneg {a : ℝ} (ha : 0 ≤ a) :
    (∫⁻ s in Ioi (0 : ℝ≥0), ENNReal.ofReal (Real.exp (s * a)) ∂lebNN) = ⊤ := by
  apply top_unique
  have hi : (∫⁻ _ : ℝ≥0 in Ioi (0 : ℝ≥0), (1 : ℝ≥0∞) ∂lebNN) = ⊤ := by
    rw [lintegral_const, Measure.restrict_apply_univ, lebNN_Ioi_zero_top, one_mul]
  rw [← hi]
  exact lintegral_mono fun s => by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (mul_nonneg s.2 ha))

/-- The expected negative-jump power sum, including all infinite cases of `eq:berGFlem4`. -/
theorem lintegral_cell_jumpPowerSum (hξ : IsDriver c ξ ζ μ) {q : ℝ} (hq : 0 ≤ q)
    (hneg : c.levy (Iio 0) ≠ 0) {x : ℝ} (hx : 0 < x) (α : ℝ) :
    (∫⁻ w, jumpPowerSum (cellProcess α x (ξ w) (ζ w)) q ⊤ ∂μ) =
      if c.Psi q < 0 ∧ c.kappa q ≠ ⊤ then
        ENNReal.ofReal (x ^ q * (1 - (c.kappa q).toReal / (c.Psi q).toReal)) else ⊤ := by
  have he (w : Ω) := jumpPowerSum_top_eq_driver (α := α) (ζ := ζ w) (hξ.cadlag w) hx q
  rw [lintegral_congr he, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hx0 : ENNReal.ofReal (x ^ q) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hx _)).ne'
  by_cases hψ : c.Psi q = ⊤
  · rw [lintegral_driverJumpPowerSum_of_psi_top hξ hq hψ hneg, ENNReal.mul_top hx0]
    simp [hψ]
  · have hψbot : c.Psi q ≠ ⊥ := psi_ne_bot c q
    have hs : c.Psi q < 0 ↔ (c.Psi q).toReal < 0 := by
      rw [← EReal.coe_toReal hψ hψbot]
      norm_cast
    have hk : c.kappa q ≠ ⊤ ↔ negativeMoment c q ≠ ⊤ := by
      rw [kappa_ne_top_iff]
      exact and_iff_right ((psi_ne_top_iff c q).mp hψ)
    rw [lintegral_driverJumpPowerSum hξ hq hψ]
    simp only [le_top, ite_true]
    by_cases hn : (c.Psi q).toReal < 0
    · rw [lintegral_lebNN_exp hn]
      by_cases hm : negativeMoment c q = ⊤
      · have hp : 0 < (-1 : ℝ) / (c.Psi q).toReal := div_pos_of_neg_of_neg (by norm_num) hn
        rw [hm, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp).ne', ENNReal.mul_top hx0,
          ite_eq_right (not_and_of_not_right _ (fun h => (hk.mp h) hm))]
      · have ht : (c.kappa q).toReal = (c.Psi q).toReal + (negativeMoment c q).toReal := by
          rw [Characteristics.kappa, ← negativeMoment_def, EReal.toReal_add hψ hψbot
            (by simpa using hm) (EReal.coe_ennreal_ne_bot _), EReal.toReal_coe_ennreal]
        have hn0 : 0 ≤ (-1 : ℝ) / (c.Psi q).toReal := div_nonneg_of_nonpos (by norm_num) hn.le
        rw [ite_eq_left ⟨hs.mpr hn, hk.mpr hm⟩, ← ENNReal.ofReal_toReal hm,
          ← ENNReal.ofReal_mul hn0, ← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _), ht]
        congr 1
        field_simp [hn.ne]
        ring
    · rw [lintegral_lebNN_exp_of_nonneg (le_of_not_gt hn),
        ENNReal.top_mul (negativeMoment_ne_zero q hneg), ENNReal.mul_top hx0,
        ite_eq_right (not_and_of_not_left _ (mt hs.mp hn))]

end GrowthFragmentationMartingales.N5
