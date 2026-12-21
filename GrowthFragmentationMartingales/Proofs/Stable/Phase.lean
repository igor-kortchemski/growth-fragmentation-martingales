/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

public section

open Complex

namespace GrowthFragmentationMartingales.N10

/-- The polar form of the principal power at a positive imaginary frequency. -/
theorem cpow_mul_I_of_pos {u : ℝ} (hu : 0 < u) (θ : ℝ) :
    ((u : ℂ) * I) ^ (θ : ℂ) =
      (u ^ θ : ℝ) * Complex.exp (I * (Real.pi * θ / 2)) := by
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast hu.ne') I_ne_zero),
    Complex.log_ofReal_mul hu I_ne_zero, Complex.log_I, add_mul, Complex.exp_add,
    ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    Real.rpow_def_of_pos hu]
  congr 2
  ring

/-- The polar form of the principal power at a negative imaginary frequency. -/
theorem cpow_neg_mul_I_of_pos {u : ℝ} (hu : 0 < u) (θ : ℝ) :
    (-((u : ℂ) * I)) ^ (θ : ℂ) =
      (u ^ θ : ℝ) * Complex.exp (-(I * (Real.pi * θ / 2))) := by
  rw [← mul_neg, Complex.cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast hu.ne') (neg_ne_zero.mpr I_ne_zero)),
    Complex.log_ofReal_mul hu (neg_ne_zero.mpr I_ne_zero), Complex.log_neg_I, add_mul,
    Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    Real.rpow_def_of_pos hu]
  congr 2
  ring

/-- The sine weights combine the phases of the two one-sided stable exponents. -/
theorem stable_phase_sum (a b : ℝ) :
    (Real.sin (a - b) : ℂ) * Complex.exp (-(I * a)) +
        (Real.sin (a + b) : ℂ) * Complex.exp (I * a) =
      (Real.sin (2 * a) : ℂ) * Complex.exp (I * b) := by
  rw [← mul_neg I (a : ℂ), ← Complex.ofReal_neg]
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.exp_re, Complex.exp_im,
      Real.sin_sub, Real.sin_add, Real.sin_two_mul, Complex.sin_ofReal_re, Complex.cos_ofReal_re] <;> ring

/-- The two weights for admissible stable parameters are nonnegative. -/
theorem stable_phase_weights_nonneg {θ ρ : ℝ} (hθ : 0 < θ) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hp : θ * ρ ≤ 1) (hm : θ * (1 - ρ) ≤ 1) :
    0 ≤ Real.sin (Real.pi * θ * ρ) ∧ 0 ≤ Real.sin (Real.pi * θ * (1 - ρ)) := by
  constructor
  · apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    rw [mul_assoc]
    simpa using mul_le_mul_of_nonneg_left hp Real.pi_pos.le
  · apply Real.sin_nonneg_of_nonneg_of_le_pi
    · exact mul_nonneg (by positivity) (sub_nonneg.mpr hρ₁)
    · rw [mul_assoc]
      simpa using mul_le_mul_of_nonneg_left hm Real.pi_pos.le

end GrowthFragmentationMartingales.N10
