/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Sections23

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N13

/-- The probability normalization of the power weight used to pick a tagged cell. -/
@[expose] noncomputable def relativePower (x w y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((y / x) ^ w)

theorem measurable_relativePower (x w : ℝ) : Measurable (relativePower x w) := by
  unfold relativePower
  fun_prop

theorem relativePower_mul_inverse {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (w : ℝ) :
    relativePower x w y * relativePower y w x = 1 := by
  unfold relativePower
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg hy.le hx.le) _),
    ← Real.mul_rpow (div_nonneg hy.le hx.le) (div_nonneg hx.le hy.le)]
  have he : y / x * (x / y) = 1 := by field_simp
  rw [he, Real.one_rpow, ENNReal.ofReal_one]

/-- A version of Theorem 3.3 with the power bias on the population side. -/
@[expose] def WeightedManyToOne : Prop :=
  ∀ (c c' : Characteristics) (w α x : ℝ), c.IsAdmissible w → c'.IsShiftOf c w → 0 < x →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
    ∀ (Ω' : Type) [MeasurableSpace Ω'] (ν : Measure Ω') (η : Ω' → Path) (ζ' : Ω' → ℝ≥0∞),
      IsDriver c' η ζ' ν →
    ∀ (t : ℝ≥0) (f : ℝ → ℝ≥0∞), Measurable f →
      ∫⁻ v, ∑' u : Ulam,
        (open Classical in
          if 0 < cellAt α x (ξ v) (ζ v) u t then
            relativePower x w (cellAt α x (ξ v) (ζ v) u t) * f (cellAt α x (ξ v) (ζ v) u t)
          else 0) ∂μ =
      ∫⁻ v', (open Classical in
        if 0 < cellProcess α x (η v') (ζ' v') t then f (cellProcess α x (η v') (ζ' v') t)
        else 0) ∂ν

/-- Undoing the power bias only requires cancellation on the positive sizes. -/
theorem theorem3_3_of_weighted (h : WeightedManyToOne) : Theorem3_3 := by
  intro c c' w α x hc hshift hx Ω _ μ ξ ζ hξ Ω' _ ν η ζ' hη t f hf
  let g (y : ℝ) := relativePower y w x * f y
  have hg : Measurable g := by
    have hu : Measurable (fun y : ℝ => relativePower y w x) := by
      unfold relativePower
      fun_prop
    exact hu.mul hf
  convert h c c' w α x hc hshift hx Ω μ ξ ζ hξ Ω' ν η ζ' hη t g hg using 1
  · apply lintegral_congr
    intro v
    apply tsum_congr
    intro u
    by_cases hu : 0 < cellAt α x (ξ v) (ζ v) u t
    · simp only [hu, ite_true, g, ← mul_assoc, relativePower_mul_inverse hx hu, one_mul]
    · simp [hu]
  · rfl

end GrowthFragmentationMartingales.N13
