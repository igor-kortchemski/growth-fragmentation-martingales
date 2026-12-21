/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.KappaTheta.Characteristics
public import GrowthFragmentationMartingales.Statements.Section5

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GrowthFragmentationMartingales.KappaTheta

theorem lintegral_exp_sub_one_levyMeasure_lt_top {θ q : ℝ}
    (hθ : θ ∈ Icc (1 / 2 : ℝ) (3 / 2)) (hq : q < 2 * θ + 1) :
    ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (Real.exp (q * y) - 1) ∂levyMeasure θ < ∞ :=
  lt_of_le_of_lt (lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (sub_le_self _ zero_le_one))
    (lintegral_exp_levyMeasure_lt_top hθ hq)

/-- The three integral contributions to the cumulant, using the cutoff at `1`. -/
noncomputable def cutoffCumulant (θ q : ℝ) : ℝ :=
  (∫ y in Iic 1, (Real.exp (q * y) - 1 + q * (1 - Real.exp y)) ∂levyMeasure θ) +
    (∫ y in Ioi 1, (Real.exp (q * y) - 1) ∂levyMeasure θ) +
    (∫ y in Iio 0, (1 - Real.exp y) ^ q ∂levyMeasure θ)

theorem characteristics_kappa_eq_coe {θ q : ℝ}
    (hθ : θ ∈ Icc (1 / 2 : ℝ) (3 / 2)) (hq : q ∈ Ioo θ (2 * θ + 1)) (b : ℝ) :
    (characteristics θ hθ b).kappa q = ((b * q + cutoffCumulant θ q : ℝ) : EReal) := by
  have hq₀ : 0 ≤ q := by linarith [hθ.1, hq.1]
  have hlarge :
      (0 : ℝ → ℝ) ≤ᵐ[(levyMeasure θ).restrict (Ioi 1)] fun y => Real.exp (q * y) - 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hq₀ (zero_lt_one.trans hy).le))
  have hdaughter :
      (0 : ℝ → ℝ) ≤ᵐ[(levyMeasure θ).restrict (Iio 0)] fun y => (1 - Real.exp y) ^ q := by
    filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
    exact Real.rpow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hy.le)) _
  have hlargeEq :
      ((∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (Real.exp (q * y) - 1) ∂levyMeasure θ) : EReal) =
      ((∫ y in Ioi (1 : ℝ), (Real.exp (q * y) - 1) ∂levyMeasure θ : ℝ) : EReal) := by
    rw [integral_eq_lintegral_of_nonneg_ae hlarge (by fun_prop), EReal.coe_ennreal_toReal
      (lintegral_exp_sub_one_levyMeasure_lt_top hθ hq.2).ne]
  have hdaughterEq :
      ((∫⁻ y in Iio (0 : ℝ), ENNReal.ofReal ((1 - Real.exp y) ^ q) ∂levyMeasure θ) : EReal) =
      ((∫ y in Iio (0 : ℝ), (1 - Real.exp y) ^ q ∂levyMeasure θ : ℝ) : EReal) := by
    rw [integral_eq_lintegral_of_nonneg_ae hdaughter (by fun_prop), EReal.coe_ennreal_toReal
      (lintegral_daughter_levyMeasure_lt_top hθ hq.1).ne]
  simp only [Characteristics.kappa, Characteristics.Psi, characteristics, NNReal.coe_zero,
    neg_zero, zero_mul, zero_div, add_zero, zero_add]
  rw [hlargeEq, hdaughterEq, ← EReal.coe_add, ← EReal.coe_add, cutoffCumulant]
  congr 1
  ring

/-- Choose the cutoff drift by matching the cumulant at `q = 2`,
as in the drift calculation following `eq:PsiTheta`. -/
noncomputable def anchoredDrift (θ : ℝ) : ℝ :=
  (kappaTheta θ 2 - cutoffCumulant θ 2) / 2

theorem characteristics_anchored_kappa_two {θ : ℝ}
    (hθ : θ ∈ Ioc (1 / 2 : ℝ) (3 / 2)) :
    (characteristics θ (Ioc_subset_Icc_self hθ) (anchoredDrift θ)).kappa 2 =
      (kappaTheta θ 2 : EReal) := by
  have hq : (2 : ℝ) ∈ Ioo θ (2 * θ + 1) := mem_Ioo.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  rw [characteristics_kappa_eq_coe (Ioc_subset_Icc_self hθ) hq,
    anchoredDrift]
  congr 1
  ring

/-- Matching at `2` leaves an equality of drift-independent real integral expressions. -/
theorem characteristics_anchored_kappa_iff {θ q : ℝ}
    (hθ : θ ∈ Ioc (1 / 2 : ℝ) (3 / 2)) (hq : q ∈ Ioo θ (2 * θ + 1)) :
    (characteristics θ (Ioc_subset_Icc_self hθ) (anchoredDrift θ)).kappa q =
      (kappaTheta θ q : EReal) ↔
    cutoffCumulant θ q - q / 2 * cutoffCumulant θ 2 =
      kappaTheta θ q - q / 2 * kappaTheta θ 2 := by
  rw [characteristics_kappa_eq_coe (Ioc_subset_Icc_self hθ) hq, EReal.coe_eq_coe_iff, anchoredDrift]
  constructor <;> intro h <;> linarith only [h, show
    (kappaTheta θ 2 - cutoffCumulant θ 2) / 2 * q =
      q / 2 * kappaTheta θ 2 - q / 2 * cutoffCumulant θ 2 by ring]

end GrowthFragmentationMartingales.KappaTheta
