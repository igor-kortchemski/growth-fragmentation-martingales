/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Defs.Characteristics
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N1

/-- The compensating term in the paper's cut-off convention. -/
noncomputable def compensation : ℝ → ℝ :=
  (Iic 1).indicator (fun y => 1 - Real.exp y)

@[fun_prop]
theorem measurable_compensation : Measurable compensation :=
  (by fun_prop : Measurable (fun y : ℝ => 1 - Real.exp y)).indicator measurableSet_Iic

theorem abs_compensation_le (y : ℝ) : |compensation y| ≤ 1 + Real.exp 1 := by
  by_cases hy : y ∈ Iic (1 : ℝ)
  · rw [compensation, indicator_of_mem hy]
    exact (abs_sub _ _).trans (by
      simp only [abs_one, abs_of_nonneg (Real.exp_nonneg y)]
      exact add_le_add_right (Real.exp_le_exp.mpr hy) 1)
  · simp only [compensation, indicator_of_notMem hy, abs_zero]
    positivity

/-- The compensated complex jump integrand. -/
noncomputable def jumpTerm (z : ℂ) (y : ℝ) : ℂ :=
  Complex.exp (z * y) - 1 + z * compensation y

theorem measurable_jumpTerm (z : ℂ) : Measurable (jumpTerm z) := by
  unfold jumpTerm
  fun_prop

theorem continuous_jumpTerm (y : ℝ) : Continuous (fun z => jumpTerm z y) := by
  unfold jumpTerm
  fun_prop

/-- The nonnegative uncompensated tail at a nonnegative argument. -/
noncomputable def tailTerm (q : ℝ) : ℝ → ℝ :=
  (Ioi 1).indicator (fun y => Real.exp (q * y) - 1)

theorem tailTerm_nonneg {q : ℝ} (hq : 0 ≤ q) (y : ℝ) : 0 ≤ tailTerm q y := by
  by_cases hy : y ∈ Ioi (1 : ℝ)
  · rw [tailTerm, indicator_of_mem hy, sub_nonneg, Real.one_le_exp_iff]
    exact mul_nonneg hq (zero_le_one.trans hy.le)
  · simp [tailTerm, indicator_of_notMem hy]

theorem integrable_min_sq (c : Characteristics) :
    Integrable (fun y : ℝ => min 1 (y ^ 2)) c.levy := by
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => by positivity)]
  exact c.lintegral_min_sq_lt_top

theorem integrable_tailTerm (c : Characteristics) {q : ℝ} (hq : 0 ≤ q)
    (hfin : c.Psi q ≠ ⊤) : Integrable (tailTerm q) c.levy := by
  have ht : (∫⁻ y in Ioi 1, ENNReal.ofReal (Real.exp (q * y) - 1) ∂c.levy) ≠ ⊤ := by
    intro h
    apply hfin
    unfold Characteristics.Psi
    rw [h, EReal.coe_ennreal_top, EReal.coe_add_top]
  refine ⟨((by fun_prop : Measurable (fun y : ℝ => Real.exp (q * y) - 1)).indicator
    measurableSet_Ioi).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (tailTerm_nonneg hq))]
  have heq : (fun y => ENNReal.ofReal (tailTerm q y)) =
      (Ioi 1).indicator (fun y => ENNReal.ofReal (Real.exp (q * y) - 1)) := by
    ext y
    by_cases hy : y ∈ Ioi (1 : ℝ)
    · simp [tailTerm, indicator_of_mem hy]
    · simp [tailTerm, indicator_of_notMem hy]
  rwa [heq, lintegral_indicator measurableSet_Ioi, lt_top_iff_ne_top]

private theorem norm_jumpTerm_small {z : ℂ} {y M : ℝ} (hM : 1 ≤ M)
    (hz : ‖z‖ ≤ M) (hy : M * |y| ≤ 1) :
    ‖jumpTerm z y‖ ≤ (M ^ 2 + M) * min 1 (y ^ 2) := by
  have hy₁ : |y| ≤ 1 := le_trans
    (by simpa using mul_le_mul_of_nonneg_right hM (abs_nonneg y)) hy
  have hh : ‖z * (y : ℂ)‖ ≤ M * |y| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  have he := Complex.norm_exp_sub_one_sub_id_le (hh.trans hy)
  have hr := Real.norm_exp_sub_one_sub_id_le (by simpa using hy₁)
  have hcomp : compensation y = 1 - Real.exp y :=
    indicator_of_mem (show y ∈ Iic (1 : ℝ) from (le_abs_self y).trans hy₁) _
  have hid : jumpTerm z y =
      (Complex.exp (z * y) - 1 - z * y) - z * (Real.exp y - 1 - y : ℝ) := by
    simp only [jumpTerm, hcomp, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [hid, min_eq_right (by
    rw [← sq_abs y]
    simpa using pow_le_pow_left₀ (abs_nonneg y) hy₁ 2)]
  calc
    _ ≤ ‖Complex.exp (z * y) - 1 - z * y‖ + ‖z * (Real.exp y - 1 - y : ℝ)‖ :=
      norm_sub_le _ _
    _ ≤ (M * |y|) ^ 2 + M * ‖Real.exp y - 1 - y‖ := by
      apply add_le_add (he.trans (pow_le_pow_left₀ (norm_nonneg _) hh 2))
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    _ ≤ (M ^ 2 + M) * y ^ 2 := by
      rw [mul_pow, sq_abs]
      simp only [Real.norm_eq_abs, sq_abs] at hr
      rw [Real.norm_eq_abs]
      calc
        _ ≤ M ^ 2 * y ^ 2 + M * y ^ 2 :=
          add_le_add_right (mul_le_mul_of_nonneg_left hr (zero_le_one.trans hM)) _
        _ = _ := by ring

/-- A bound uniform over a bounded vertical segment in the complex moment domain. -/
theorem norm_jumpTerm_le {z : ℂ} {q M : ℝ} (hq : 0 ≤ q) (hreal : z.re = q)
    (hM : 1 ≤ M) (hz : ‖z‖ ≤ M) (y : ℝ) :
    ‖jumpTerm z y‖ ≤
      (M ^ 2 + M + (Real.exp q + 2 + M * (1 + Real.exp 1)) * M ^ 2) *
        min 1 (y ^ 2) + tailTerm q y := by
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hB : 0 ≤ Real.exp q + 2 + M * (1 + Real.exp 1) := by positivity
  have hmin : 0 ≤ min 1 (y ^ 2) := by positivity
  by_cases hy : M * |y| ≤ 1
  · have hs := norm_jumpTerm_small hM hz hy
    nlinarith [tailTerm_nonneg hq y, mul_nonneg (mul_nonneg hB (sq_nonneg M)) hmin]
  have hw : 1 ≤ M ^ 2 * min 1 (y ^ 2) := by
    rw [mul_min_of_nonneg _ _ (sq_nonneg M), mul_one, le_min_iff]
    constructor
    · nlinarith [sq_nonneg (M - 1)]
    · rw [← sq_abs y, ← mul_pow]
      nlinarith [sq_nonneg (M * |y| - 1)]
  have he : ‖Complex.exp (z * y)‖ = Real.exp (q * y) := by
    simp [Complex.norm_exp, hreal]
  have hbound : ‖jumpTerm z y‖ ≤ Real.exp q + 2 + M * (1 + Real.exp 1) + tailTerm q y := by
    unfold jumpTerm
    calc
      _ ≤ ‖Complex.exp (z * y)‖ + ‖(1 : ℂ)‖ + ‖z * (compensation y : ℂ)‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ _ := by
        rw [he, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hc := mul_le_mul hz (abs_compensation_le y) (abs_nonneg _) hM₀
        by_cases hy₁ : y ≤ 1
        · have hb := Real.exp_le_exp.mpr (mul_le_of_le_one_right hq hy₁)
          linarith [tailTerm_nonneg hq y]
        · rw [tailTerm, indicator_of_mem (show y ∈ Ioi (1 : ℝ) from lt_of_not_ge hy₁)]
          linarith [Real.exp_nonneg q]
  refine hbound.trans ?_
  have hB' := mul_le_mul_of_nonneg_left hw hB
  have hcoef := mul_nonneg (add_nonneg (sq_nonneg M) hM₀) hmin
  nlinarith

theorem integrable_jumpTerm (c : Characteristics) {z : ℂ} (hq : 0 ≤ z.re)
    (ht : Integrable (tailTerm z.re) c.levy) : Integrable (jumpTerm z) c.levy := by
  let M := ‖z‖ + 1
  exact (((integrable_min_sq c).const_mul
    (M ^ 2 + M + (Real.exp z.re + 2 + M * (1 + Real.exp 1)) * M ^ 2)).add ht).mono'
    (measurable_jumpTerm z).aestronglyMeasurable
    (ae_of_all _ (norm_jumpTerm_le hq rfl (by dsimp [M]; linarith [norm_nonneg z])
      (by dsimp [M]; linarith)))

/-- The unkilled exponent in the paper's convention. -/
noncomputable def exponent (c : Characteristics) (z : ℂ) : ℂ :=
  c.sigmaSq * z ^ 2 / 2 + c.drift * z + ∫ y, jumpTerm z y ∂c.levy

theorem exponent_real (c : Characteristics) {q : ℝ} (hq : 0 ≤ q) (hfin : c.Psi q ≠ ⊤) :
    exponent c (q : ℂ) = (((c.Psi q).toReal + c.killing : ℝ) : ℂ) := by
  have ht := integrable_tailTerm c hq hfin
  have hj : Integrable (jumpTerm (q : ℂ)) c.levy :=
    integrable_jumpTerm c (by simpa) (by simpa using ht)
  let A := ∫ y in Iic (1 : ℝ), (Real.exp (q * y) - 1 + q * (1 - Real.exp y)) ∂c.levy
  let B := ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (Real.exp (q * y) - 1) ∂c.levy
  have hB : B ≠ ⊤ := by
    intro h
    apply hfin
    change ((_ : ℝ) : EReal) + (B : EReal) = ⊤
    rw [h, EReal.coe_ennreal_top, EReal.coe_add_top]
  have hleft : (∫ y in Iic (1 : ℝ), jumpTerm (q : ℂ) y ∂c.levy) = (A : ℂ) := by
    dsimp only [A]
    rw [← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Iic
    intro y hy
    simp [jumpTerm, compensation, indicator_of_mem hy, Complex.ofReal_exp]
  have hright : (∫ y in Ioi (1 : ℝ), jumpTerm (q : ℂ) y ∂c.levy) = (B.toReal : ℂ) := by
    have hr : IntegrableOn (fun y : ℝ => Real.exp (q * y) - 1) (Ioi 1) c.levy :=
      (integrable_indicator_iff measurableSet_Ioi).1 ht
    have hb : ∫ y in Ioi (1 : ℝ), (Real.exp (q * y) - 1) ∂c.levy = B.toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae _ hr.aestronglyMeasurable]
      exact (ae_restrict_mem measurableSet_Ioi).mono fun y hy =>
        sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hq (zero_le_one.trans hy.le)))
    rw [← hb, ← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    have hy' : y ∉ Iic (1 : ℝ) := not_le.mpr hy
    simp [jumpTerm, compensation, indicator_of_notMem hy', Complex.ofReal_exp]
  have hsplit := integral_add_compl (measurableSet_Iic (a := (1 : ℝ))) hj
  rw [compl_Iic, hleft, hright] at hsplit
  unfold exponent
  rw [← hsplit]
  change _ = (((((-(c.killing : ℝ) + c.sigmaSq * q ^ 2 / 2 + c.drift * q + A : ℝ) :
    EReal) + (B : EReal)).toReal + c.killing : ℝ) : ℂ)
  rw [EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
    (EReal.coe_ennreal_eq_top_iff.not.mpr hB) (EReal.coe_ennreal_ne_bot _),
    EReal.toReal_coe, EReal.toReal_coe_ennreal]
  push_cast
  ring

end GrowthFragmentationMartingales.N1
