/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.KappaTheta.Measure

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.KappaTheta

private theorem lintegral_ofReal_lt_top_of_integrableOn {f : ℝ → ℝ} {s : Set ℝ}
    (hi : IntegrableOn f s) (hn : ∀ᵐ x ∂(volume.restrict s), 0 ≤ f x) :
    ∫⁻ x in s, ENNReal.ofReal (f x) < ∞ :=
  (hasFiniteIntegral_iff_ofReal hn).mp hi.hasFiniteIntegral

private theorem left_power_integrable {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun x : ℝ => (1 - x) ^ p) (Ioo (1 / 2) 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  have hi := intervalIntegral.intervalIntegrable_rpow' hp (a := 0) (b := 1 / 2)
  have hc := (hi.comp_sub_left 1).symm
  have he : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  simpa only [he, sub_zero] using hc

private theorem right_power_integrable {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun x : ℝ => (x - 1) ^ p) (Ioo 1 2) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  have hi := intervalIntegral.intervalIntegrable_rpow' hp (a := 0) (b := 1)
  have hc := hi.comp_sub_right 1
  simpa only [zero_add, one_add_one_eq_two] using hc

/-- At the left of the singularity, multiplication by a power of `1 - x`
makes the integral finite when the power exceeds `θ`. -/
theorem left_lintegral_rpow_lt_top {θ p : ℝ} (hθ : -1 < θ) (hp : θ < p)
    {f : ℝ → ℝ≥0∞} (C : ℝ≥0)
    (hf : ∀ x ∈ Ioo (1 / 2 : ℝ) 1,
      f x ≤ ENNReal.ofReal ((C : ℝ) * (1 - x) ^ p)) :
    ∫⁻ x in Ioo (1 / 2 : ℝ) 1,
      ENNReal.ofReal (densityConstant θ * x ^ (-θ - 1) * (1 - x) ^ (-θ - 1)) * f x < ∞ := by
  have hD := (densityConstant_pos hθ).le
  let K := densityConstant θ * (1 / 2 : ℝ) ^ (-θ - 1) * (C : ℝ)
  have hK : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg (mul_nonneg (densityConstant_pos hθ).le
      (Real.rpow_nonneg (by norm_num) _)) C.coe_nonneg
  have hp' : -1 < p - θ - 1 := by linarith
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) (lintegral_ofReal_lt_top_of_integrableOn
    ((left_power_integrable hp').const_mul K) ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx₀ : 0 < x := by linarith [hx.1]
    have hx₁ : 0 < 1 - x := sub_pos.mpr hx.2
    have hxpow := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2)
      hx.1.le (show -θ - 1 ≤ 0 by linarith)
    calc
      _ ≤ ENNReal.ofReal (densityConstant θ * x ^ (-θ - 1) * (1 - x) ^ (-θ - 1)) *
          ENNReal.ofReal ((C : ℝ) * (1 - x) ^ p) := by gcongr; exact hf x hx
      _ ≤ ENNReal.ofReal (K * (1 - x) ^ (p - θ - 1)) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (densityConstant_pos hθ).le
          (Real.rpow_nonneg hx₀.le _)) (Real.rpow_nonneg hx₁.le _))]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ (densityConstant θ * (1 / 2 : ℝ) ^ (-θ - 1) * (1 - x) ^ (-θ - 1)) *
              ((C : ℝ) * (1 - x) ^ p) := by gcongr
          _ = _ := by
            dsimp [K]
            rw [show p - θ - 1 = (-θ - 1) + p by ring, Real.rpow_add hx₁]
            ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact mul_nonneg hK (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)

/-- The density near the singularity on the right, with a bound on the test function. -/
theorem right_lintegral_rpow_lt_top {θ p : ℝ}
    (hθ : θ ∈ Icc (1 / 2 : ℝ) (3 / 2)) (hp : θ < p) {f : ℝ → ℝ≥0∞} (C : ℝ≥0)
    (hf : ∀ x ∈ Ioo (1 : ℝ) 2, f x ≤ ENNReal.ofReal ((C : ℝ) * (x - 1) ^ p)) :
    ∫⁻ x in Ioo (1 : ℝ) 2,
      ENNReal.ofReal (densityConstant θ * positiveMultiplier θ *
        x ^ (-θ - 1) * (x - 1) ^ (-θ - 1)) * f x < ∞ := by
  let A := densityConstant θ * positiveMultiplier θ
  have hθ' : -1 < θ := by linarith [hθ.1]
  have hA : 0 ≤ A := mul_nonneg (densityConstant_pos hθ').le (positiveMultiplier_nonneg hθ)
  have hp' : -1 < p - θ - 1 := by linarith
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) (lintegral_ofReal_lt_top_of_integrableOn
    ((right_power_integrable hp').const_mul (A * C)) ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx₀ : 0 < x := zero_lt_one.trans hx.1
    have hx₁ : 0 < x - 1 := sub_pos.mpr hx.1
    have hxpow : x ^ (-θ - 1) ≤ 1 := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow_of_nonpos zero_lt_one hx.1.le (show -θ - 1 ≤ 0 by linarith)
    change ENNReal.ofReal (A * x ^ (-θ - 1) * (x - 1) ^ (-θ - 1)) * f x ≤ _
    calc
      _ ≤ ENNReal.ofReal (A * x ^ (-θ - 1) * (x - 1) ^ (-θ - 1)) *
          ENNReal.ofReal ((C : ℝ) * (x - 1) ^ p) := by gcongr; exact hf x hx
      _ ≤ ENNReal.ofReal ((A * C) * (x - 1) ^ (p - θ - 1)) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hA (Real.rpow_nonneg hx₀.le _))
          (Real.rpow_nonneg hx₁.le _))]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ (A * 1 * (x - 1) ^ (-θ - 1)) * ((C : ℝ) * (x - 1) ^ p) := by gcongr
          _ = _ := by
            rw [show p - θ - 1 = (-θ - 1) + p by ring, Real.rpow_add hx₁]
            ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact mul_nonneg (mul_nonneg hA C.coe_nonneg) (Real.rpow_nonneg (sub_nonneg.mpr hx.1.le) _)

/-- On the right tail, the density has moments of every order below `2θ + 1`. -/
theorem tail_lintegral_rpow_lt_top {θ p : ℝ}
    (hθ : θ ∈ Icc (1 / 2 : ℝ) (3 / 2)) (hp : p < 2 * θ + 1)
    {f : ℝ → ℝ≥0∞} (C : ℝ≥0)
    (hf : ∀ x ∈ Ici (2 : ℝ), f x ≤ ENNReal.ofReal ((C : ℝ) * x ^ p)) :
    ∫⁻ x in Ici (2 : ℝ),
      ENNReal.ofReal (densityConstant θ * positiveMultiplier θ *
        x ^ (-θ - 1) * (x - 1) ^ (-θ - 1)) * f x < ∞ := by
  let A := densityConstant θ * positiveMultiplier θ
  let K := A * (1 / 2 : ℝ) ^ (-θ - 1) * (C : ℝ)
  have hθ' : -1 < θ := by linarith [hθ.1]
  have hA : 0 ≤ A := mul_nonneg (densityConstant_pos hθ').le (positiveMultiplier_nonneg hθ)
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hA (Real.rpow_nonneg (by norm_num) _)) C.coe_nonneg
  have hp' : p - 2 * θ - 2 < -1 := by linarith
  have hi : IntegrableOn (fun x : ℝ => x ^ (p - 2 * θ - 2)) (Ici 2) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (integrableOn_Ioi_rpow_of_lt hp' (by norm_num))
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) (lintegral_ofReal_lt_top_of_integrableOn
    (hi.const_mul K) ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    have hx₀ : 0 < x := by linarith [show 2 ≤ x from hx]
    have hx₁ : 0 < x - 1 := by linarith [show 2 ≤ x from hx]
    have hxpow : (x - 1) ^ (-θ - 1) ≤ ((1 / 2 : ℝ) * x) ^ (-θ - 1) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [show 2 ≤ x from hx])
        (by linarith)
    change ENNReal.ofReal (A * x ^ (-θ - 1) * (x - 1) ^ (-θ - 1)) * f x ≤ _
    calc
      _ ≤ ENNReal.ofReal (A * x ^ (-θ - 1) * (x - 1) ^ (-θ - 1)) *
          ENNReal.ofReal ((C : ℝ) * x ^ p) := by gcongr; exact hf x hx
      _ ≤ ENNReal.ofReal (K * x ^ (p - 2 * θ - 2)) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hA (Real.rpow_nonneg hx₀.le _))
          (Real.rpow_nonneg hx₁.le _))]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ (A * x ^ (-θ - 1) * ((1 / 2 : ℝ) * x) ^ (-θ - 1)) * ((C : ℝ) * x ^ p) := by
            gcongr
          _ = _ := by
            dsimp [K]
            rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hx₀.le,
              show p - 2 * θ - 2 = (-θ - 1) + ((-θ - 1) + p) by ring,
              Real.rpow_add hx₀, Real.rpow_add hx₀]
            ring
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    exact mul_nonneg hK (Real.rpow_nonneg (by linarith [show 2 ≤ x from hx]) _)

end GrowthFragmentationMartingales.KappaTheta
