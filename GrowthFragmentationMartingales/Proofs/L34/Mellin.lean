/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P22.InfiniteMoment
public import GrowthFragmentationMartingales.Proofs.T51.Laplace
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N14

/-- Subcriticality at a positive exponent implies subcriticality between zero and that exponent. -/
theorem psi_neg_of_pos_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} {c : Characteristics} (hξ : IsDriver c ξ ζ μ)
    {q r : ℝ} (hq : 0 < q) (hqr : q < r) (hr : c.Psi r < 0) : c.Psi q < 0 := by
  classical
  let L (a : ℝ) (w : Ω) : ℝ≥0∞ :=
    if (1 : ℝ≥0∞) < ζ w then ENNReal.ofReal (Real.exp (a * ξ w 1)) else 0
  let v : ℝ := q / r
  have hv : 0 < v := div_pos hq (hq.trans hqr)
  have hv₁ : v < 1 := (div_lt_one (hq.trans hqr)).mpr hqr
  have hvq : v * r = q := div_mul_cancel₀ _ (hq.trans hqr).ne'
  have hL (a : ℝ) : Measurable (L a) :=
    ((measurable_const.mul (hξ.measurable 1)).exp.ennreal_ofReal).ite
      (measurableSet_lt measurable_const hξ.measurable_lifetime) measurable_const
  have hbound (w : Ω) : L q w ≤ ENNReal.ofReal (1 - v) * L 0 w + ENNReal.ofReal v * L r w := by
    by_cases hw : (1 : ℝ≥0∞) < ζ w
    · simp only [L, hw, ite_true]
      rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hv₁.le), ← ENNReal.ofReal_mul hv.le,
        ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hv₁.le) (Real.exp_pos _).le)
          (mul_nonneg hv.le (Real.exp_pos _).le)]
      apply ENNReal.ofReal_le_ofReal
      have h := convexOn_exp.2 (mem_univ ((0 : ℝ) * ξ w 1)) (mem_univ (r * ξ w 1))
        (sub_nonneg.mpr hv₁.le) hv.le (sub_add_cancel 1 v)
      simpa only [smul_eq_mul, zero_mul, mul_zero, zero_add, ← mul_assoc, hvq] using h
    · simp [L, hw]
  have hrfin : c.Psi r ≠ ⊤ := ne_of_lt (hr.trans EReal.zero_lt_top)
  have hrreal : (c.Psi r).toReal < 0 := by
    apply (EReal.coe_lt_coe_iff (y := 0)).mp
    rwa [EReal.coe_toReal hrfin (N2Shift.psi_ne_bot c r)]
  have hLr : (∫⁻ w, L r w ∂μ) = ENNReal.ofReal (Real.exp (c.Psi r).toReal) := by
    simpa [L] using N5.lintegral_killed_exp hξ (hq.trans hqr).le hrfin 1
  let := hξ.isProbabilityMeasure
  have hL0 : (∫⁻ w, L 0 w ∂μ) ≤ 1 := by
    calc
      _ ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ := lintegral_mono fun w => by
        by_cases hw : (1 : ℝ≥0∞) < ζ w <;> simp [L, hw]
      _ = 1 := by simp
  have hsmall : (∫⁻ w, L q w ∂μ) < 1 := by
    calc
      _ ≤ ∫⁻ w, ENNReal.ofReal (1 - v) * L 0 w + ENNReal.ofReal v * L r w ∂μ :=
        lintegral_mono hbound
      _ = ENNReal.ofReal (1 - v) * (∫⁻ w, L 0 w ∂μ) +
          ENNReal.ofReal v * (∫⁻ w, L r w ∂μ) := by
        rw [lintegral_add_left ((hL 0).const_mul _), lintegral_const_mul _ (hL 0),
          lintegral_const_mul _ (hL r)]
      _ ≤ ENNReal.ofReal (1 - v) + ENNReal.ofReal v *
          ENNReal.ofReal (Real.exp (c.Psi r).toReal) := by
        rw [hLr]
        calc
          _ ≤ ENNReal.ofReal (1 - v) * 1 + _ := by gcongr
          _ = _ := by rw [mul_one]
      _ < 1 := by
        rw [← ENNReal.ofReal_mul hv.le, ← ENNReal.ofReal_add (sub_nonneg.mpr hv₁.le)
          (mul_nonneg hv.le (Real.exp_pos _).le), ← ENNReal.ofReal_one]
        apply (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
        have hprod := mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr hrreal) hv
        linarith
  have hqfin : c.Psi q ≠ ⊤ := by
    intro ht
    have he : (∫⁻ w, L q w ∂μ) = ⊤ := by
      unfold L
      have he := N5.lintegral_killed_exp_factor hξ q 1
      simp only [ENNReal.coe_one] at he
      rw [he, N5.lintegral_driver_exp_of_psi_top hξ hq.le ht zero_lt_one,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']
    exact (not_lt_of_ge le_top) (he ▸ hsmall)
  have he : (∫⁻ w, L q w ∂μ) = ENNReal.ofReal (Real.exp (c.Psi q).toReal) := by
    simpa [L] using N5.lintegral_killed_exp hξ hq.le hqfin 1
  rw [he, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one,
    Real.exp_lt_one_iff] at hsmall
  rw [← EReal.coe_toReal hqfin (N2Shift.psi_ne_bot c q)]
  exact EReal.coe_lt_coe_iff.mpr hsmall

/-- A finite open interval of Mellin moments determines a measure carried by positive reals. -/
theorem measure_eq_of_mellin_germ {μ ν : Measure ℝ} (hμ : μ (Iic 0) = 0)
    (hν : ν (Iic 0) = 0) {a δ : ℝ} (hδ : 0 < δ)
    (hfinite : ∀ b ∈ Ioo (-δ) δ, (∫⁻ x, ENNReal.ofReal (x ^ (a + b)) ∂μ) ≠ ⊤)
    (heq : ∀ b ∈ Ioo (-δ) δ, (∫⁻ x, ENNReal.ofReal (x ^ (a + b)) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (x ^ (a + b)) ∂ν) : μ = ν := by
  let d (x : ℝ) := ENNReal.ofReal (x ^ a)
  have hd : Measurable d := (measurable_id.pow_const _).ennreal_ofReal
  let tilt (η : Measure ℝ) := (η.withDensity d).map Real.log
  have hpos (η : Measure ℝ) (hη : η (Iic 0) = 0) : ∀ᵐ x ∂η, 0 < x := by
    rw [ae_iff]
    simp only [not_lt]
    exact hη
  have htilt (η : Measure ℝ) (hη : η (Iic 0) = 0) (b : ℝ) :
      (∫⁻ z, ENNReal.ofReal (Real.exp (b * z)) ∂tilt η) =
        ∫⁻ x, ENNReal.ofReal (x ^ (a + b)) ∂η := by
    have hm : Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (b * z))) :=
      (measurable_const.mul measurable_id).exp.ennreal_ofReal
    unfold tilt
    rw [lintegral_map hm Real.measurable_log]
    have hm' : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (b * Real.log x))) :=
      hm.comp Real.measurable_log
    rw [lintegral_withDensity_eq_lintegral_mul _ hd hm']
    apply lintegral_congr_ae
    filter_upwards [hpos η hη] with x hx
    change d x * ENNReal.ofReal (Real.exp (b * Real.log x)) = _
    dsimp only [d]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _),
      mul_comm b, ← Real.rpow_def_of_pos hx, ← Real.rpow_add hx]
  have hzero : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hmass (η : Measure ℝ) (hη : η (Iic 0) = 0) :
      tilt η univ = ∫⁻ x, ENNReal.ofReal (x ^ (a + 0)) ∂η := by
    simpa using htilt η hη 0
  let : IsFiniteMeasure (tilt μ) :=
    ⟨by rw [hmass μ hμ]; exact lt_top_iff_ne_top.mpr (hfinite 0 hzero)⟩
  let : IsFiniteMeasure (tilt ν) :=
    ⟨by rw [hmass ν hν, ← heq 0 hzero]; exact lt_top_iff_ne_top.mpr (hfinite 0 hzero)⟩
  have hint (η : Measure ℝ) (hη : η (Iic 0) = 0)
      (hηfin : ∀ b ∈ Ioo (-δ) δ, (∫⁻ x, ENNReal.ofReal (x ^ (a + b)) ∂η) ≠ ⊤) :
      Ioo (-δ) δ ⊆ integrableExpSet id (tilt η) := by
    intro b hb
    refine ⟨((measurable_const.mul measurable_id).exp.stronglyMeasurable).aestronglyMeasurable, ?_⟩
    change (∫⁻ z, ‖Real.exp (b * z)‖ₑ ∂tilt η) < ⊤
    simp_rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact lt_top_iff_ne_top.mpr (htilt η hη b ▸ hηfin b hb)
  have hνfinite (b : ℝ) (hb : b ∈ Ioo (-δ) δ) :
      (∫⁻ x, ENNReal.ofReal (x ^ (a + b)) ∂ν) ≠ ⊤ :=
    heq b hb ▸ hfinite b hb
  have hiμ := hint μ hμ hfinite
  have hiν := hint ν hν hνfinite
  have htilts : tilt μ = tilt ν := by
    apply T51.measure_eq_of_mgf_germ hδ hiμ hiν
    intro b hb
    rw [mgf, mgf,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
        (hiμ hb).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
        (hiν hb).aestronglyMeasurable]
    change (∫⁻ z, ENNReal.ofReal (Real.exp (b * z)) ∂tilt μ).toReal =
      (∫⁻ z, ENNReal.ofReal (Real.exp (b * z)) ∂tilt ν).toReal
    rw [htilt μ hμ b, htilt ν hν b, heq b hb]
  have huntilt (η : Measure ℝ) (hη : η (Iic 0) = 0) :
      ((tilt η).map Real.exp).withDensity (fun x => (d x)⁻¹) = η := by
    have hlog : (η.withDensity d).map (Real.exp ∘ Real.log) = η.withDensity d := by
      nth_rw 2 [← Measure.map_id (μ := η.withDensity d)]
      apply Measure.map_congr
      have hp : ∀ᵐ x ∂η.withDensity d, 0 < x :=
        (withDensity_absolutelyContinuous η d).ae_le (hpos η hη)
      filter_upwards [hp] with x hx
      exact Real.exp_log hx
    unfold tilt
    rw [Measure.map_map Real.measurable_exp Real.measurable_log, hlog]
    apply withDensity_inv_same₀ hd.aemeasurable
    · filter_upwards [hpos η hη] with x hx
      exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hx _)).ne'
    · exact ae_of_all _ fun _ => ENNReal.ofReal_ne_top
  rw [← huntilt μ hμ, ← huntilt ν hν, htilts]

end GrowthFragmentationMartingales.N14
