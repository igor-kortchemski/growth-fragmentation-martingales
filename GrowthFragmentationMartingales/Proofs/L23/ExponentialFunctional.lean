/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P22.JumpMoments
public import Mathlib.MeasureTheory.Integral.MeanInequalities

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod BGW.Probability

namespace GrowthFragmentationMartingales.N19

open N5

/-- The driver-time exponential functional, integrated only during the lifetime. -/
@[expose] noncomputable def killedExponentialIntegral (a : ℝ) (y : Path) (l : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ≥0), if (t : ℝ≥0∞) < l then ENNReal.ofReal (Real.exp (a * y t))
    else 0 ∂lebNN

/-- The exponential functional is measurable on driver data. -/
theorem measurable_killedExponentialIntegral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (h : IsDriver c ξ ζ μ) (a : ℝ) :
    Measurable (fun w => killedExponentialIntegral a (ξ w) (ζ w)) := by
  let : SigmaFinite lebNN := BGW.StableTrees.sigmaFinite_lebNN
  have he := DLoc.measurable_eval₂.comp
    (((N4.measurable_driverPath h).comp measurable_fst).prodMk measurable_snd)
  have hm : Measurable (fun z : Ω × ℝ≥0 => if (z.2 : ℝ≥0∞) < ζ z.1 then
      ENNReal.ofReal (Real.exp (a * ξ z.1 z.2)) else 0) :=
    ((measurable_const.mul he).exp.ennreal_ofReal).ite
      (measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_snd)
        (h.measurable_lifetime.comp measurable_fst)) measurable_const
  exact hm.lintegral_prod_right'

/-- A negative killed Laplace exponent at the product of the two exponents gives the moment of
the exponential functional in (12), by Hölder with an exponentially decaying weight. -/
theorem lintegral_killedExponentialIntegral_rpow_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (h : IsDriver c ξ ζ μ) {a p : ℝ} (ha : 0 ≤ a) (hp : 1 < p)
    (hfin : c.Psi (p * a) ≠ ⊤) (hneg : (c.Psi (p * a)).toReal < 0) :
    (∫⁻ w, killedExponentialIntegral a (ξ w) (ζ w) ^ p ∂μ) < ⊤ := by
  let := h.isProbabilityMeasure
  let : SigmaFinite lebNN := BGW.StableTrees.sigmaFinite_lebNN
  let ν := lebNN.restrict (Ioi 0)
  let ψ := (c.Psi (p * a)).toReal
  let β := ψ / (2 * (p - 1))
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hβ : β < 0 := div_neg_of_neg_of_pos hneg (mul_pos (by norm_num) hp1)
  have hcoeff : (1 - p⁻¹) * p = p - 1 := by rw [sub_mul, one_mul, inv_mul_cancel₀ hp0.ne']
  have hdecay : -(p - 1) * β + ψ < 0 := by
    have he : (p - 1) * β = ψ / 2 := by dsimp [β]; field_simp
    linarith
  let E (r : ℝ) (t : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((t : ℝ) * r))
  let J (q : ℝ) (w : Ω) (t : ℝ≥0) : ℝ≥0∞ :=
    if (t : ℝ≥0∞) < ζ w then ENNReal.ofReal (Real.exp (q * ξ w t)) else 0
  have hE (r : ℝ) : Measurable (E r) := by unfold E; fun_prop
  have hJ (q : ℝ) : Measurable (fun z : Ω × ℝ≥0 => J q z.1 z.2) := by
    have ht := measurable_coe_nnreal_ennreal.comp
      (measurable_snd : Measurable (Prod.snd : Ω × ℝ≥0 → ℝ≥0))
    have hξ := DLoc.measurable_eval₂.comp
      (((N4.measurable_driverPath h).comp measurable_fst).prodMk measurable_snd)
    exact ((measurable_const.mul hξ).exp.ennreal_ofReal).ite
      (measurableSet_lt ht (h.measurable_lifetime.comp measurable_fst)) measurable_const
  have hErpow (r s : ℝ) (t : ℝ≥0) : E r t ^ s = E (r * s) t := by
    simp only [E, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_assoc]
  have hEmul (r s : ℝ) (t : ℝ≥0) : E r t * E s t = E (r + s) t := by
    simp only [E, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_add]
  let γ := -(p - 1) * β
  have hpoint (w : Ω) (t : ℝ≥0) :
      E β t ^ (1 - p⁻¹) * (E γ t * J (p * a) w t) ^ p⁻¹ = J a w t := by
    by_cases hw : (t : ℝ≥0∞) < ζ w
    · simp only [J, hw, ite_true]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp0.le), hErpow,
        ← mul_assoc, hErpow, hEmul]
      have hzero : β * (1 - p⁻¹) + γ * p⁻¹ = 0 := by
        dsimp [γ]
        field_simp
        ring
      rw [hzero, show E 0 t = 1 by simp [E], one_mul,
        ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
      congr 2
      field_simp
    · simp [J, hw, ENNReal.zero_rpow_of_pos (inv_pos.mpr hp0)]
  have hpath (w : Ω) :
      killedExponentialIntegral a (ξ w) (ζ w) ^ p ≤
        (∫⁻ t, E β t ∂ν) ^ (p - 1) * ∫⁻ t, E γ t * J (p * a) w t ∂ν := by
    have hf : Measurable (J (p * a) w) :=
      (hJ (p * a)).comp (measurable_const.prodMk measurable_id)
    have hh := ENNReal.lintegral_mul_norm_pow_le (μ := ν) (hE β).aemeasurable
      ((hE γ).mul hf).aemeasurable
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ hp.le)) (inv_nonneg.mpr hp0.le)
      (sub_add_cancel 1 p⁻¹)
    change (∫⁻ t, J a w t ∂ν) ^ p ≤ _
    simpa only [Pi.mul_apply, Function.comp_apply, hpoint,
      ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, hcoeff,
      inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one] using ENNReal.rpow_le_rpow hh hp0.le
  have hswap : (∫⁻ w, ∫⁻ t, E γ t * J (p * a) w t ∂ν ∂μ) =
      ∫⁻ t, E (γ + ψ) t ∂ν := by
    rw [lintegral_lintegral_swap (((hE γ).comp measurable_snd).mul (hJ (p * a))).aemeasurable]
    apply lintegral_congr
    intro t
    have hm : Measurable (fun w => J (p * a) w t) :=
      (hJ (p * a)).comp (measurable_id.prodMk measurable_const)
    rw [lintegral_const_mul _ hm,
      show (∫⁻ w, J (p * a) w t ∂μ) = E ψ t from
        lintegral_killed_exp h (mul_nonneg hp0.le ha) hfin t, hEmul]
  calc
    _ ≤ ∫⁻ w, (∫⁻ t, E β t ∂ν) ^ (p - 1) * ∫⁻ t, E γ t * J (p * a) w t ∂ν ∂μ :=
      lintegral_mono hpath
    _ = (∫⁻ t, E β t ∂ν) ^ (p - 1) * ∫⁻ t, E (γ + ψ) t ∂ν := by
      have hm : Measurable (fun w => ∫⁻ t, E γ t * J (p * a) w t ∂ν) :=
        (((hE γ).comp measurable_snd).mul (hJ (p * a))).lintegral_prod_right'
      rw [lintegral_const_mul _ hm, hswap]
    _ < ⊤ := by
      rw [show (∫⁻ t, E β t ∂ν) = _ from lintegral_lebNN_exp hβ,
        show (∫⁻ t, E (γ + ψ) t ∂ν) = _ from lintegral_lebNN_exp hdecay]
      exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp1.le ENNReal.ofReal_ne_top)
        ENNReal.ofReal_lt_top

end GrowthFragmentationMartingales.N19
