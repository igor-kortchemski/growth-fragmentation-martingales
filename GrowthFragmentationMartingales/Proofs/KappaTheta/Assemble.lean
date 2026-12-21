/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.KappaTheta.RatioIntegral
public import GrowthFragmentationMartingales.Statements.Section6

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GrowthFragmentationMartingales.KappaTheta

private noncomputable def cutoffPart (q : ℝ) : ℝ → ℝ :=
  (Iic (1 : ℝ)).indicator (fun y => Real.exp (q * y) - 1 + q * (1 - Real.exp y))

noncomputable def upperPart (q : ℝ) : ℝ → ℝ :=
  (Ioi (1 : ℝ)).indicator (fun y => Real.exp (q * y) - 1)

noncomputable def daughterPart (q : ℝ) : ℝ → ℝ :=
  (Iio (0 : ℝ)).indicator (fun y => (1 - Real.exp y) ^ q)

noncomputable def correction (y : ℝ) : ℝ :=
  upperPart 1 y + daughterPart 2 y

private theorem integrable_upperPart {θ q : ℝ} (hθ : θ ∈ Icc (1 / 2 : ℝ) (3 / 2))
    (hq₀ : 0 ≤ q) (hq₂ : q < 2 * θ + 1) : Integrable (upperPart q) (levyMeasure θ) := by
  refine (integrable_indicator_iff measurableSet_Ioi).mpr
    ((lintegral_ofReal_ne_top_iff_integrable (by fun_prop) ?_).mp
      (lintegral_exp_sub_one_levyMeasure_lt_top hθ hq₂).ne)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hq₀ (zero_lt_one.trans hy).le))

private theorem integrable_daughterPart {θ q : ℝ} (hθ : θ ∈ Icc (1 / 2 : ℝ) (3 / 2))
    (hq : θ < q) : Integrable (daughterPart q) (levyMeasure θ) := by
  have hq₀ : 0 ≤ q := by linarith [hθ.1]
  refine (integrable_indicator_iff measurableSet_Iio).mpr
    ((lintegral_ofReal_ne_top_iff_integrable (by fun_prop) ?_).mp
      (lintegral_daughter_levyMeasure_lt_top hθ hq).ne)
  filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
  exact Real.rpow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hy.le)) _

private theorem cutoffPart_add {q y : ℝ} :
    cutoffPart q y + upperPart q y + daughterPart q y =
      combinedKernel q y + q * correction y := by
  by_cases hy : y ≤ 1
  · have hy' : y ∉ Ioi (1 : ℝ) := not_lt.mpr hy
    by_cases hz : y < 0
    · simp only [cutoffPart, upperPart, daughterPart, correction, combinedKernel,
        indicator_of_mem (show y ∈ Iic (1 : ℝ) from hy), indicator_of_notMem hy',
        indicator_of_mem (show y ∈ Iio (0 : ℝ) from hz), add_zero, zero_add, Real.rpow_two]
      ring
    · have hz' : y ∉ Iio (0 : ℝ) := hz
      simp only [cutoffPart, upperPart, daughterPart, correction, combinedKernel,
        indicator_of_mem (show y ∈ Iic (1 : ℝ) from hy), indicator_of_notMem hy',
        indicator_of_notMem hz', add_zero, mul_zero]
  · have hy' : y ∈ Ioi (1 : ℝ) := lt_of_not_ge hy
    have hz : y ∉ Iio (0 : ℝ) := fun h => hy ((show y < 0 from h).le.trans zero_le_one)
    simp only [cutoffPart, upperPart, daughterPart, correction, combinedKernel,
      indicator_of_notMem (show y ∉ Iic (1 : ℝ) from hy), indicator_of_mem hy',
      indicator_of_notMem hz, add_zero, zero_add, one_mul]
    ring

theorem cutoffCumulant_eq_combined {θ q : ℝ}
    (hθ : θ ∈ Icc (1 / 2 : ℝ) (3 / 2)) (hq : q ∈ Ioo θ (2 * θ + 1)) :
    cutoffCumulant θ q = (∫ y, combinedKernel q y ∂levyMeasure θ) +
      q * ∫ y, correction y ∂levyMeasure θ := by
  have hc : Integrable correction (levyMeasure θ) :=
    (integrable_upperPart hθ zero_le_one (by linarith [hθ.1])).add
      (integrable_daughterPart (q := 2) hθ (by linarith [hθ.2]))
  have hU := integrable_upperPart hθ (by linarith [hθ.1, hq.1]) hq.2
  have hD := integrable_daughterPart hθ hq.1
  have hK := (combinedKernel_integrable_integral hθ hq).1
  have hC : Integrable (cutoffPart q) (levyMeasure θ) := by
    refine (((hK.add (hc.const_mul q)).sub hD).sub hU).congr ?_
    filter_upwards with y
    change combinedKernel q y + q * correction y - daughterPart q y - upperPart q y = cutoffPart q y
    linarith only [cutoffPart_add (q := q) (y := y)]
  calc
    _ = (∫ y, cutoffPart q y ∂levyMeasure θ) + (∫ y, upperPart q y ∂levyMeasure θ) +
        (∫ y, daughterPart q y ∂levyMeasure θ) := by
      rw [cutoffCumulant, cutoffPart, upperPart, daughterPart, integral_indicator measurableSet_Iic,
        integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Iio]
    _ = ∫ y, cutoffPart q y + upperPart q y + daughterPart q y ∂levyMeasure θ := by
      have hCU : Integrable (fun y => cutoffPart q y + upperPart q y) (levyMeasure θ) := hC.add hU
      rw [integral_add hCU hD, integral_add hC hU]
    _ = ∫ y, combinedKernel q y + q * correction y ∂levyMeasure θ :=
      integral_congr_ae (Filter.Eventually.of_forall fun _ => cutoffPart_add)
    _ = _ := by rw [integral_add hK (hc.const_mul q), integral_const_mul]

/-- The locally largest characteristics realize the cumulant away from the pole
at `θ = 1`. -/
theorem isKappaThetaCell_of_ne_one {θ : ℝ} (hθ : θ ∈ Ioc (1 / 2 : ℝ) (3 / 2))
    (hne : θ ≠ 1) :
    IsKappaThetaCell θ (characteristics θ (Ioc_subset_Icc_self hθ)
      (-branchSlope θ - ∫ y, correction y ∂levyMeasure θ)) := by
  let hθ' := Ioc_subset_Icc_self hθ
  refine ⟨rfl, levyMeasure_Iio_neg_log_two _, ?_⟩
  intro q hq
  rw [characteristics_kappa_eq_coe hθ' hq, cutoffCumulant_eq_combined hθ' hq,
    (combinedKernel_integrable_integral hθ' hq).2,
    integral_branches_eq_kappaTheta_add_linear (by linarith [hθ.1])
      (by linarith [hθ.2]) hne hq.1 hq.2, EReal.coe_eq_coe_iff]
  ring

end GrowthFragmentationMartingales.KappaTheta
