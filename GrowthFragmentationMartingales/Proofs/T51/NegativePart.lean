/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T51.AnalyticTest
public import GrowthFragmentationMartingales.Proofs.Shift.Identity
public import GrowthFragmentationMartingales.Proofs.Driver.Exponent
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Analyticity of the negative-jump contribution of a locally largest measure. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace GrowthFragmentationMartingales.T51

open N2Shift

lemma negativeMoment_ne_top_of_two (c : Characteristics) : negativeMoment c 2 ≠ ⊤ := by
  apply ne_of_lt
  refine lt_of_le_of_lt ?_ c.lintegral_min_sq_lt_top
  unfold negativeMoment
  calc
    _ ≤ ∫⁻ y in Iio 0, ENNReal.ofReal (min 1 (y ^ 2)) ∂c.levy := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := c.levy) measurableSet_Iio] with y hy
      have hy' : y ≤ 0 := (mem_Iio.mp hy).le
      apply ENNReal.ofReal_le_ofReal
      rw [Real.rpow_two, le_min_iff]
      have h₀ := one_sub_exp_nonneg hy'
      refine ⟨?_, ?_⟩
      · simpa using pow_le_pow_left₀ h₀ (one_sub_exp_le_one hy') 2
      · have hb : 1 - Real.exp y ≤ -y := by linarith [Real.add_one_le_exp y]
        simpa using pow_le_pow_left₀ h₀ hb 2
    _ ≤ _ := setLIntegral_le_lintegral _ _

private noncomputable def daughterMeasure (c : Characteristics) (s : ℝ) : Measure ℝ :=
  (imageLevy c).withDensity (tiltWeight s)

private lemma daughterWeight_eq (s t y : ℝ) (hy : y < 0) :
    (tiltWeight s (jumpMap y)).toReal * Real.exp (t * jumpMap y) =
      negativePower (s + t) y := by
  rw [tiltWeight_toReal, ← Real.exp_add, ← add_mul, exp_mul_jumpMap hy]
  rfl

private lemma daughterMeasure_exp_integrable (c : Characteristics) (s t : ℝ)
    (h : negativeMoment c (s + t) ≠ ⊤) :
    t ∈ integrableExpSet id (daughterMeasure c s) := by
  change Integrable (fun y => Real.exp (t * y)) ((imageLevy c).withDensity (tiltWeight s))
  rw [integrable_withDensity_iff_integrable_smul' (measurable_tiltWeight s)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  unfold imageLevy
  apply (integrable_map_measure (((measurable_tiltWeight s).ennreal_toReal.smul
    (by fun_prop : Measurable fun y => Real.exp (t * y))).aestronglyMeasurable)
    measurable_jumpMap.aemeasurable).mpr
  apply (integrableOn_negativePower c h).congr_fun _ measurableSet_Iio
  intro y hy
  exact (daughterWeight_eq s t y hy).symm

private lemma daughterMeasure_mgf (c : Characteristics) (s t : ℝ) :
    mgf id (daughterMeasure c s) t = ∫ y in Iio 0, negativePower (s + t) y ∂c.levy := by
  simp only [mgf, id_eq, daughterMeasure]
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_tiltWeight s)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  unfold imageLevy
  rw [integral_map (f := fun y => (tiltWeight s y).toReal • Real.exp (t * y))
    measurable_jumpMap.aemeasurable (((measurable_tiltWeight s).ennreal_toReal.smul
      (by fun_prop : Measurable fun y => Real.exp (t * y))).aestronglyMeasurable)]
  exact setIntegral_congr_fun measurableSet_Iio fun y hy => daughterWeight_eq s t y hy

lemma analyticOnNhd_daughterIntegral (c : Characteristics) {s : ℝ}
    (hs : negativeMoment c s ≠ ⊤) :
    AnalyticOnNhd ℝ (fun q => ∫ y in Iio 0, negativePower q y ∂c.levy) (Ioi s) := by
  intro q hq
  have hexp : Ioi (0 : ℝ) ⊆ integrableExpSet id (daughterMeasure c s) := by
    intro t ht
    apply daughterMeasure_exp_integrable
    exact ne_of_lt (lt_of_le_of_lt (negativeMoment_antitone (by linarith [mem_Ioi.mp ht] :
      s ≤ s + t)) hs.lt_top)
  have hq' : q - s ∈ interior (integrableExpSet id (daughterMeasure c s)) :=
    interior_maximal hexp isOpen_Ioi (sub_pos.mpr hq)
  have harg : AnalyticAt ℝ (fun q' : ℝ => q' - s) q := by fun_prop
  have hmgf : AnalyticAt ℝ (mgf id (daughterMeasure c s) ∘ fun q' : ℝ => q' - s) q :=
    (analyticAt_mgf hq').comp_of_eq harg rfl
  convert hmgf using 1
  funext u
  simp [Function.comp_apply, daughterMeasure_mgf, show s + (u - s) = u by ring]

private noncomputable def compensated (z : ℂ) (y : ℝ) : ℂ :=
  Complex.exp (z * y) - 1 + z * ((1 - Real.exp y : ℝ) : ℂ)

private noncomputable def compensatedDeriv (z : ℂ) (y : ℝ) : ℂ :=
  Complex.exp (z * y) * y + ((1 - Real.exp y : ℝ) : ℂ)

private lemma hasDerivAt_compensated (z : ℂ) (y : ℝ) :
    HasDerivAt (fun z => compensated z y) (compensatedDeriv z y) z := by
  unfold compensated compensatedDeriv
  simpa only [one_mul, Pi.add_def, id_eq] using
    ((((hasDerivAt_id z).mul_const (y : ℂ)).cexp.sub_const 1).add
      ((hasDerivAt_id z).mul_const ((1 - Real.exp y : ℝ) : ℂ)))

private lemma norm_compensatedDeriv_le {y M : ℝ} {z : ℂ}
    (hy : y ≤ 0) (hyabs : |y| ≤ 1) (hM : 1 ≤ M) (hz : ‖z‖ ≤ M) (hzre : 0 ≤ z.re) :
    ‖compensatedDeriv z y‖ ≤ (2 * M + 1) * min 1 (y ^ 2) := by
  have hmin : min 1 (y ^ 2) = y ^ 2 := min_eq_right (by
    rw [← sq_abs y]
    exact (pow_le_pow_left₀ (abs_nonneg y) hyabs 2).trans_eq (one_pow 2))
  have hr := Real.abs_exp_sub_one_sub_id_le hyabs
  have hid : compensatedDeriv z y =
      (Complex.exp (z * y) - 1) * y - ((Real.exp y - 1 - y : ℝ) : ℂ) := by
    unfold compensatedDeriv
    push_cast
    ring
  have hnorm : ‖Complex.exp (z * y) - 1‖ ≤ 2 * M * |y| := by
    by_cases hh : M * |y| ≤ 1
    · have hzy : ‖z * (y : ℂ)‖ ≤ M * |y| := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        gcongr
      exact (Complex.norm_exp_sub_one_le (hzy.trans hh)).trans (by linarith)
    · have he : ‖Complex.exp (z * y)‖ ≤ 1 := by
        rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonneg_of_nonpos hzre hy
      calc
        _ ≤ ‖Complex.exp (z * y)‖ + 1 := by simpa only [norm_one] using norm_sub_le _ (1 : ℂ)
        _ ≤ 2 := by linarith
        _ ≤ _ := by linarith [not_le.mp hh]
  rw [hid, hmin]
  calc
    _ ≤ ‖(Complex.exp (z * y) - 1) * y‖ + ‖((Real.exp y - 1 - y : ℝ) : ℂ)‖ := norm_sub_le _ _
    _ ≤ 2 * M * |y| * |y| + y ^ 2 := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      gcongr
    _ = _ := by nlinarith [sq_abs y]

private lemma integrable_compensated (c : Characteristics) {z : ℂ} (hz : 0 ≤ z.re) :
    IntegrableOn (compensated z) (Iio 0) c.levy := by
  let M := ‖z‖ + 1
  let B := M ^ 2 + M + (Real.exp z.re + 2 + M * (1 + Real.exp 1)) * M ^ 2
  have hi := ((integrable_min_sq c).const_mul B).integrableOn (s := Iio 0)
  apply hi.mono' (by unfold compensated; fun_prop)
  filter_upwards [ae_restrict_mem (μ := c.levy) measurableSet_Iio] with y hy
  have hy' : y ≤ 1 := by linarith [mem_Iio.mp hy]
  have htail : y ∉ Ioi (1 : ℝ) := not_lt.mpr hy'
  have h := N1.norm_jumpTerm_le hz rfl (M := M) (by dsimp [M]; linarith [norm_nonneg z])
    (by dsimp [M]; linarith) y
  simpa [B, N1.jumpTerm, N1.compensation, N1.tailTerm,
    indicator_of_mem (show y ∈ Iic (1 : ℝ) from hy'), indicator_of_notMem htail,
    compensated] using h

lemma analyticOnNhd_compensated_negIntegral (c : Characteristics)
    (hs : c.levy (Iio (-Real.log 2)) = 0) :
    AnalyticOnNhd ℝ (fun q => ∫ y in Iio 0, smallIntegrand q y ∂c.levy) (Ioi 0) := by
  let U : Set ℂ := Complex.re ⁻¹' Ioi 0
  let f (z : ℂ) := ∫ y in Iio 0, compensated z y ∂c.levy
  have hhol : AnalyticOnNhd ℂ f U := by
    have hu : IsOpen U := isOpen_Ioi.preimage Complex.continuous_re
    apply DifferentiableOn.analyticOnNhd _ hu
    intro z hz
    let M := ‖z‖ + 1
    let V := U ∩ Metric.ball 0 M
    have hv : V ∈ 𝓝 z := (hu.inter Metric.isOpen_ball).mem_nhds
      ⟨hz, Metric.mem_ball.mpr (by simp [M])⟩
    have hdom := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := compensated) (F' := compensatedDeriv)
      (bound := fun y : ℝ => (2 * M + 1) * min 1 (y ^ 2)) (μ := c.levy.restrict (Iio 0))
      hv (Eventually.of_forall fun _ => by unfold compensated; fun_prop)
      (integrable_compensated c (le_of_lt (show 0 < z.re from hz)))
      (by unfold compensatedDeriv; fun_prop) ?_
      (((integrable_min_sq c).const_mul (2 * M + 1)).integrableOn)
      (Eventually.of_forall fun y x _ => hasDerivAt_compensated x y)).2
    · exact hdom.differentiableAt.differentiableWithinAt
    · have hbound : ∀ᵐ y ∂c.levy, y ∈ (Iio (-Real.log 2))ᶜ := mem_ae_iff.mpr (by
        change c.levy ((Iio (-Real.log 2))ᶜ)ᶜ = 0
        rwa [compl_compl])
      filter_upwards [hbound.filter_mono (ae_restrict_le (s := Iio 0)),
        ae_restrict_mem (μ := c.levy) measurableSet_Iio] with y hb hy x hx
      have hya : |y| ≤ 1 := by
        rw [abs_of_neg (mem_Iio.mp hy)]
        have hby : -Real.log 2 ≤ y := le_of_not_gt hb
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact norm_compensatedDeriv_le (mem_Iio.mp hy).le hya
        (by dsimp [M]; linarith [norm_nonneg z])
        ((by simpa using Metric.mem_ball.mp hx.2 : ‖x‖ < M).le)
        (le_of_lt (show 0 < x.re from hx.1))
  intro q hq
  have hq' : (q : ℂ) ∈ U := by simpa [U] using hq
  convert (hhol _ hq').re_ofReal using 1
  funext t
  have ht : (fun y : ℝ => compensated (t : ℂ) y) = fun y => ((smallIntegrand t y : ℝ) : ℂ) := by
    funext y
    simp [compensated, smallIntegrand, Complex.ofReal_exp]
  simp [f, ht, integral_complex_ofReal]

/-- The compensated negative component used in the analytic test. -/
@[expose] noncomputable def negativePart (c : Characteristics) (q : ℝ) : ℝ :=
  ∫ y in Iio 0, splitKernel q (Real.exp y) ∂c.levy

private lemma integrand_splitKernel (q y : ℝ) :
    smallIntegrand q y + negativePower q y = splitKernel q (Real.exp y) := by
  dsimp [splitKernel, smallIntegrand, negativePower]
  rw [← Real.exp_mul, mul_comm y q]
  ring

lemma integrable_splitKernel (c : Characteristics) {q : ℝ}
    (hq : 0 ≤ q) (hfin : negativeMoment c q ≠ ⊤) :
    IntegrableOn (fun y => splitKernel q (Real.exp y)) (Iio 0) c.levy := by
  have hsmall := (integrable_smallIntegrand c hq).mono_set
    (Iio_subset_Iic (by norm_num : (0 : ℝ) ≤ 1))
  exact (hsmall.add (integrableOn_negativePower c hfin)).congr
    (Eventually.of_forall (integrand_splitKernel q))

lemma negativePart_eq (c : Characteristics) {q : ℝ}
    (hq : 0 ≤ q) (hfin : negativeMoment c q ≠ ⊤) :
    negativePart c q = (∫ y in Iio 0, smallIntegrand q y ∂c.levy) +
      (negativeMoment c q).toReal := by
  rw [negativePart, negativeMoment_toReal_eq_integral c hfin,
    ← integral_add (f := smallIntegrand q) (g := negativePower q)
      ((integrable_smallIntegrand c hq).mono_set (Iio_subset_Iic (by norm_num)))
      (integrableOn_negativePower c hfin)]
  exact setIntegral_congr_fun measurableSet_Iio fun y _ => (integrand_splitKernel q y).symm

lemma analyticOnNhd_negativePart (c : Characteristics) {w : ℝ}
    (hw : 0 ≤ w) (hs : c.levy (Iio (-Real.log 2)) = 0)
    (hfin : negativeMoment c w ≠ ⊤) :
    AnalyticOnNhd ℝ (negativePart c) (Ioi (min w 2)) := by
  have hmin : negativeMoment c (min w 2) ≠ ⊤ := by
    rcases min_choice w 2 with hm | hm
    · simpa only [hm] using hfin
    · simpa only [hm] using negativeMoment_ne_top_of_two c
  have hpos : Ioi (min w 2) ⊆ Ioi (0 : ℝ) :=
    fun _ hq => (le_min hw (by norm_num)).trans_lt hq
  apply AnalyticOnNhd.congr isOpen_Ioi (((analyticOnNhd_compensated_negIntegral c hs).mono hpos).add
    (analyticOnNhd_daughterIntegral c hmin))
  intro q hq
  have hqfin := ne_of_lt ((negativeMoment_antitone hq.le).trans_lt hmin.lt_top)
  change (∫ y in Iio 0, smallIntegrand q y ∂c.levy) +
    (∫ y in Iio 0, negativePower q y ∂c.levy) = negativePart c q
  rw [negativePart_eq c (hpos hq).le hqfin, negativeMoment_toReal_eq_integral c hqfin]

end GrowthFragmentationMartingales.T51
