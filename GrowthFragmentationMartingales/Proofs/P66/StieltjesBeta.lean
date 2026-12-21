/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.StieltjesLimit
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

public section

open MeasureTheory Set

namespace GrowthFragmentationMartingales.P66

/-- The limiting Stieltjes integral is the beta integral with complementary arguments. -/
theorem integral_stieltjesKernel {r : ℝ} (hr : -1 < r) (hr' : r < 0) :
    (∫ x in Ioi (0 : ℝ), stieltjesKernel r x) =
      Real.pi / Real.sin (Real.pi * (r + 1)) := by
  let f : ℝ → ℝ := fun x => x / (1 - x)
  let f' : ℝ → ℝ := fun x => ((1 - x) ^ 2)⁻¹
  have hd {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt f (f' x) x := by
    have hpos : 0 < 1 - x := sub_pos.mpr hx.2
    have h := (hasDerivAt_id x).div ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
      hpos.ne'
    convert h using 1
    · rfl
    · change ((1 - x) ^ 2)⁻¹ = (1 * (1 - x) - x * (0 - 1)) / (1 - x) ^ 2
      rw [show 1 * (1 - x) - x * (0 - 1) = 1 by ring, one_div]
  have hinj : InjOn f (Ioo 0 1) := by
    intro x hx y hy he
    have hx' : 0 < 1 - x := sub_pos.mpr hx.2
    have hy' : 0 < 1 - y := sub_pos.mpr hy.2
    have h := (div_eq_div_iff hx'.ne' hy'.ne').mp he
    nlinarith
  have himage : f '' Ioo 0 1 = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact div_pos hy.1 (sub_pos.mpr hy.2)
    · intro hx
      have hx' : 0 < x := hx
      have hd' : 0 < 1 + x := by positivity
      refine ⟨x / (1 + x), ⟨div_pos hx' hd', (div_lt_one hd').mpr (by linarith)⟩, ?_⟩
      unfold f
      have he : 1 - x / (1 + x) = (1 + x)⁻¹ := by field_simp; ring
      rw [he, div_inv_eq_mul, div_mul_cancel₀ _ hd'.ne']
  have hchange := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun x hx => (hd hx).hasDerivWithinAt) hinj (stieltjesKernel r)
  rw [himage] at hchange
  have heq (x : ℝ) (hx : x ∈ Ioo 0 1) :
      |f' x| • stieltjesKernel r (f x) = x ^ r * (1 - x) ^ (-r - 1) := by
    have hx' : 0 < x := hx.1
    have hx₁ : 0 < 1 - x := sub_pos.mpr hx.2
    dsimp [f, f', stieltjesKernel, smul_eq_mul]
    rw [abs_of_pos (by positivity), Real.div_rpow hx'.le hx₁.le,
      show -r - 1 = -r + (-1) by ring, Real.rpow_add hx₁, Real.rpow_neg hx₁.le,
      Real.rpow_neg_one]
    field_simp [(Real.rpow_pos_of_pos hx₁ r).ne', hx₁.ne']
    ring
  rw [hchange, setIntegral_congr_fun measurableSet_Ioo heq]
  have hbeta : ((∫ x in Ioo (0 : ℝ) 1, x ^ r * (1 - x) ^ (-r - 1) : ℝ) : ℂ) =
      Complex.betaIntegral ((r + 1 : ℝ) : ℂ) ((-r : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one]
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    change ((x ^ r * (1 - x) ^ (-r - 1) : ℝ) : ℂ) =
      (x : ℂ) ^ (((r + 1 : ℝ) : ℂ) - 1) * (1 - (x : ℂ)) ^ (((-r : ℝ) : ℂ) - 1)
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1.le,
      Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
    push_cast
    congr 2
    ring
  have hgamma := Complex.betaIntegral_eq_Gamma_mul_div ((r + 1 : ℝ) : ℂ) ((-r : ℝ) : ℂ)
    (by simpa using (show 0 < r + 1 by linarith)) (by simpa using neg_pos.mpr hr')
  rw [hgamma, show ((r + 1 : ℝ) : ℂ) + ((-r : ℝ) : ℂ) = 1 by push_cast; ring,
    Complex.Gamma_one, div_one, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul] at hbeta
  have he := Complex.ofReal_injective hbeta
  rw [he, show -r = 1 - (r + 1) by ring, Real.Gamma_mul_Gamma_one_sub]

end GrowthFragmentationMartingales.P66
