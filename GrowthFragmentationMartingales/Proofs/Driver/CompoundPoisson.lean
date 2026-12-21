/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.CompoundPoisson.Basic
public import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

public section

open MeasureTheory ProbabilityTheory BGW.Probability
open scoped ENNReal MeasureTheory

namespace GrowthFragmentationMartingales.N1

theorem integrable_exp_conv (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] (q : ℝ)
    (hμ : Integrable (fun x : ℝ => Real.exp (q * x)) μ)
    (hν : Integrable (fun x : ℝ => Real.exp (q * x)) ν) :
    Integrable (fun x : ℝ => Real.exp (q * x)) (μ ∗ ν) := by
  rw [Measure.conv, integrable_map_measure (by fun_prop) (by fun_prop)]
  change Integrable (fun p : ℝ × ℝ => Real.exp (q * (p.1 + p.2))) (μ.prod ν)
  simp_rw [mul_add, Real.exp_add]
  exact hμ.mul_prod hν

theorem complexMGF_conv (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] (z : ℂ) :
    complexMGF id (μ ∗ ν) z = complexMGF id μ z * complexMGF id ν z := by
  simp only [Measure.conv, complexMGF, id_eq]
  rw [integral_map (by fun_prop) (by fun_prop)]
  push_cast
  simp_rw [mul_add, Complex.exp_add]
  exact integral_prod_mul (μ := μ) (ν := ν) (fun x : ℝ => Complex.exp (z * x))
    (fun x : ℝ => Complex.exp (z * x))

private theorem finite_convPow (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) :
    IsFiniteMeasure (convPow μ n) := by
  induction n with
  | zero => rw [convPow_zero]; infer_instance
  | succ n ih => rw [convPow_succ]; infer_instance

private theorem complexMGF_convPow (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) (z : ℂ) :
    complexMGF id (convPow μ n) z = complexMGF id μ z ^ n := by
  induction n with
  | zero => simp [convPow_zero, complexMGF]
  | succ n ih =>
    have := finite_convPow μ n
    rw [convPow_succ, complexMGF_conv, ih, pow_succ]

/-- The compound Poisson law inherits each exponential moment of its finite jump measure. -/
theorem integrable_exp_compoundPoisson (J : FiniteMeasure ℝ) (q : ℝ)
    (hJ : Integrable (fun x : ℝ => Real.exp (q * x)) (J : Measure ℝ)) :
    Integrable (fun x : ℝ => Real.exp (q * x)) (compoundPoisson J : Measure ℝ) := by
  have hint (n : ℕ) : Integrable (fun x : ℝ => Real.exp (q * x)) (convPow (J : Measure ℝ) n) := by
    induction n with
    | zero => rw [convPow_zero]; exact integrable_dirac (by simp)
    | succ n ih =>
      have := finite_convPow (J : Measure ℝ) n
      rw [convPow_succ]
      exact integrable_exp_conv _ _ q ih hJ
  have hmgf (n : ℕ) :
      (∫ x, Real.exp (q * x) ∂convPow (J : Measure ℝ) n) =
        (∫ x, Real.exp (q * x) ∂(J : Measure ℝ)) ^ n := by
    have h := complexMGF_convPow (J : Measure ℝ) n (q : ℂ)
    simpa only [complexMGF_ofReal, ← Complex.ofReal_pow, Complex.ofReal_inj, mgf, id_eq] using h
  rw [coe_compoundPoisson_eq_sum_convPow]
  refine integrable_sum_measure (fun n => (hint n).smul_measure ENNReal.ofReal_ne_top) ?_
  simp_rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  simp_rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity : 0 ≤
    Real.exp (-(J.mass : ℝ)) / (Nat.factorial _ : ℝ)), hmgf, smul_eq_mul, div_mul_eq_mul_div,
    mul_div_assoc]
  exact ((NormedSpace.expSeries_div_hasSum_exp
    (∫ x, Real.exp (q * x) ∂(J : Measure ℝ))).summable).mul_left _

/-- The complex exponential transform of a compound Poisson law at every integrable argument. -/
theorem complexMGF_compoundPoisson (J : FiniteMeasure ℝ) (z : ℂ)
    (hJ : Integrable (fun x : ℝ => Real.exp (z.re * x)) (J : Measure ℝ)) :
    complexMGF id (compoundPoisson J : Measure ℝ) z =
      Complex.exp (∫ x, (Complex.exp (z * x) - 1) ∂(J : Measure ℝ)) := by
  have hnorm (x : ℝ) : ‖Complex.exp (z * x)‖ = Real.exp (z.re * x) := by
    simp [Complex.norm_exp]
  have hi {μ : Measure ℝ} (h : Integrable (fun x : ℝ => Real.exp (z.re * x)) μ) :
      Integrable (fun x : ℝ => Complex.exp (z * x)) μ := by
    apply (integrable_norm_iff (by fun_prop)).1
    simpa only [hnorm] using h
  have hP := hi (integrable_exp_compoundPoisson J z.re hJ)
  rw [coe_compoundPoisson_eq_sum_convPow] at hP
  simp only [complexMGF, id_eq]
  rw [coe_compoundPoisson_eq_sum_convPow, integral_sum_measure hP]
  have hterm (n : ℕ) :
      (∫ x, Complex.exp (z * x) ∂(ENNReal.ofReal (Real.exp (-(J.mass : ℝ)) /
        (n.factorial : ℝ)) • convPow (J : Measure ℝ) n)) =
        Complex.exp (-(J.mass : ℂ)) *
          (complexMGF id (J : Measure ℝ) z ^ n / (n.factorial : ℂ)) := by
    rw [integral_smul_measure]
    change _ • complexMGF id (convPow (J : Measure ℝ) n) z = _
    rw [complexMGF_convPow, ENNReal.toReal_ofReal (by positivity)]
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_natCast]
    ring
  rw [tsum_congr hterm, tsum_mul_left,
    (NormedSpace.expSeries_div_hasSum_exp (complexMGF id (J : Measure ℝ) z)).tsum_eq,
    ← Complex.exp_eq_exp_ℂ, ← Complex.exp_add, integral_sub (hi hJ) (integrable_const 1)]
  have hmass : (∫ _ : ℝ, (1 : ℂ) ∂(J : Measure ℝ)) = (J.mass : ℂ) := by
    rw [integral_const]
    simp [measureReal_def, ← FiniteMeasure.ennreal_mass, Complex.real_smul]
  rw [hmass, sub_eq_neg_add]
  rfl

end GrowthFragmentationMartingales.N1
