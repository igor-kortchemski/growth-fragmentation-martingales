/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.CandidateMeasure
public import GrowthFragmentationMartingales.Proofs.P52.WeightedBeta
public import GrowthFragmentationMartingales.Proofs.P52.Exponent
public import GrowthFragmentationMartingales.Proofs.KappaTheta.Assemble
public import GrowthFragmentationMartingales.Proofs.T51.LevyUniqueness

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P52

open KappaTheta N2Shift

private theorem density_integral {s : Set ℝ} (hs : MeasurableSet s) {d f : ℝ → ℝ}
    (hd : Measurable d) (hn : ∀ x ∈ s, 0 ≤ d x)
    (hi : IntegrableOn (fun x => d x * f x) s) :
    Integrable f ((volume.restrict s).withDensity fun x => ENNReal.ofReal (d x)) ∧
      (∫ x, f x ∂(volume.restrict s).withDensity (fun x => ENNReal.ofReal (d x))) =
        ∫ x in s, d x * f x := by
  have hm := ENNReal.measurable_ofReal.comp hd
  have hfinite : ∀ᵐ x ∂volume.restrict s, ENNReal.ofReal (d x) < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have heq : (fun x => d x * f x) =ᵐ[volume.restrict s]
      fun x => (ENNReal.ofReal (d x)).toReal • f x := by
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [ENNReal.toReal_ofReal (hn x hx), smul_eq_mul]
  exact ⟨(integrable_withDensity_iff_integrable_smul' hm hfinite).mpr (hi.congr heq),
    (integral_withDensity_eq_integral_toReal_smul hm hfinite f).trans (integral_congr_ae heq.symm)⟩

private theorem combinedKernel_left {θ h q x : ℝ} (hx : x ∈ Ioo (1 / 2 : ℝ) 1) :
    leftDensity θ h x * combinedKernel q (Real.log x) =
      (Real.sin (Real.pi * h) * densityConstant θ) * symmetricNegative (-θ) q x := by
  have hx₀ : 0 < x := by linarith [hx.1]
  have hxq : Real.exp (q * Real.log x) = x ^ q := by
    rw [Real.rpow_def_of_pos hx₀, mul_comm]
  rw [combinedKernel, indicator_of_mem (show Real.log x ∈ Iio (0 : ℝ) from Real.log_neg hx₀ hx.2),
    Real.exp_log hx₀, hxq]
  unfold leftDensity symmetricNegative negComp negDaughter
  ring

private theorem combinedKernel_right {θ h q x : ℝ} (hx : x ∈ Ioi (1 : ℝ)) :
    rightDensity θ h x * combinedKernel q (Real.log x) =
      (Real.sin (Real.pi * (θ - h)) * densityConstant θ) * positiveKernel θ q x := by
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hxq : Real.exp (q * Real.log x) = x ^ q := by
    rw [Real.rpow_def_of_pos hx₀, mul_comm]
  rw [combinedKernel, indicator_of_notMem
    (show Real.log x ∉ Iio (0 : ℝ) from not_lt.mpr (Real.log_nonneg hx.le)),
    add_zero, Real.exp_log hx₀, hxq, positiveKernel, rightDensity]
  ring

private theorem integral_combinedKernel {θ h q : ℝ} (hθ : 0 < θ) (htwo : θ < 2)
    (hh : h ∈ Ioo (0 : ℝ) 1) (hγ : θ - h ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo θ (2 * θ + 1)) :
    (∫ y, combinedKernel q y ∂candidateLevy θ h) =
      densityConstant θ *
        (Real.sin (Real.pi * h) * (∫ x in Ioo (1 / 2 : ℝ) 1, symmetricNegative (-θ) q x) +
          Real.sin (Real.pi * (θ - h)) * (∫ x in Ioi (1 : ℝ), positiveKernel θ q x)) := by
  have hm : Measurable (combinedKernel q) := by
    have hc : Measurable (fun y => Real.exp (q * y) - 1 + q * (1 - Real.exp y)) := by fun_prop
    have hd : Measurable (fun y => (1 - Real.exp y) ^ q - q * (1 - Real.exp y) ^ 2) := by fun_prop
    exact hc.add (hd.indicator measurableSet_Iio)
  have hl : IntegrableOn (fun x => symmetricNegative (-θ) q x) (Ioo (1 / 2) 1) :=
    (integrableOn_symmetricNegative (b := -θ) (q := q)
      (by linarith) (by linarith [hq.1])).mono_set (Ioo_subset_Ioo_left (by norm_num))
  have hr := integrableOn_positiveKernel hθ htwo hq.2
  obtain ⟨hiL, heL⟩ := density_integral measurableSet_Ioo
    (d := leftDensity θ h) (f := fun x => combinedKernel q (Real.log x))
    (by unfold leftDensity; fun_prop) (fun _ hx => leftDensity_nonneg hθ hh hx)
    (IntegrableOn.congr_fun (hl.const_mul (Real.sin (Real.pi * h) * densityConstant θ))
      (fun _ hx => (combinedKernel_left hx).symm) measurableSet_Ioo)
  obtain ⟨hiR, heR⟩ := density_integral measurableSet_Ioi
    (d := rightDensity θ h) (f := fun x => combinedKernel q (Real.log x))
    (by unfold rightDensity; fun_prop) (fun _ hx => rightDensity_nonneg hθ hγ hx)
    (IntegrableOn.congr_fun (hr.const_mul (Real.sin (Real.pi * (θ - h)) * densityConstant θ))
      (fun _ hx => (combinedKernel_right hx).symm) measurableSet_Ioi)
  rw [candidateLevy, integral_map Real.measurable_log.aemeasurable hm.aestronglyMeasurable,
    candidateRatio, integral_add_measure hiL hiR, heL, heR,
    setIntegral_congr_fun measurableSet_Ioo (fun _ hx => combinedKernel_left hx),
    setIntegral_congr_fun measurableSet_Ioi (fun _ hx => combinedKernel_right hx),
    integral_const_mul, integral_const_mul]
  ring

private theorem integrable_upper {θ h q : ℝ} (hθ : 0 < θ) (htwo : θ < 2)
    (hh : h ∈ Ioo (0 : ℝ) 1) (hγ : θ - h ∈ Ioo (0 : ℝ) 1)
    (hq₀ : 0 ≤ q) (hq₂ : q < 2 * θ + 1) :
    Integrable (upperPart q) (candidateLevy θ h) := by
  refine (integrable_indicator_iff measurableSet_Ioi).mpr
    (T51.integrable_tailKernel (candidateCharacteristics hθ htwo hh hγ 0 0) hq₀ ?_)
  apply ne_of_lt
  exact lt_of_le_of_lt (lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (sub_le_self _ zero_le_one))
    (candidateLevy_exp hθ htwo hh hγ hq₂)

private theorem integrable_daughter {θ h q : ℝ} (hθ : 0 < θ) (htwo : θ < 2)
    (hh : h ∈ Ioo (0 : ℝ) 1) (hγ : θ - h ∈ Ioo (0 : ℝ) 1) (hq : θ < q) :
    Integrable (daughterPart q) (candidateLevy θ h) :=
  (integrable_indicator_iff measurableSet_Iio).mpr <|
    integrableOn_negativePower (candidateCharacteristics hθ htwo hh hγ 0 0)
      (candidateLevy_daughter hθ htwo hh hγ hq).ne

private theorem cutoff_identity (q y : ℝ) :
    (Iic (1 : ℝ)).indicator (smallIntegrand q) y + upperPart q y + daughterPart q y =
      combinedKernel q y + q * correction y := by
  by_cases hy : y ≤ 1
  · have hy' : y ∉ Ioi (1 : ℝ) := not_lt.mpr hy
    by_cases hz : y < 0
    · simp only [smallIntegrand, upperPart, daughterPart, correction, combinedKernel,
        indicator_of_mem (show y ∈ Iic (1 : ℝ) from hy), indicator_of_notMem hy',
        indicator_of_mem (show y ∈ Iio (0 : ℝ) from hz), add_zero, zero_add, Real.rpow_two]
      ring
    · simp only [smallIntegrand, upperPart, daughterPart, correction, combinedKernel,
        indicator_of_mem (show y ∈ Iic (1 : ℝ) from hy), indicator_of_notMem hy',
        indicator_of_notMem (show y ∉ Iio (0 : ℝ) from hz), add_zero, mul_zero]
  · have hy' : y ∈ Ioi (1 : ℝ) := lt_of_not_ge hy
    have hz : y ∉ Iio (0 : ℝ) := fun h => hy ((show y < 0 from h).le.trans zero_le_one)
    simp only [upperPart, daughterPart, correction, combinedKernel,
      indicator_of_notMem (show y ∉ Iic (1 : ℝ) from hy), indicator_of_mem hy',
      indicator_of_notMem hz, add_zero, zero_add, one_mul]
    ring

private theorem candidate_kappa_integrals {θ h q : ℝ} (hθ : 0 < θ) (htwo : θ < 2)
    (hh : h ∈ Ioo (0 : ℝ) 1) (hγ : θ - h ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Ioo θ (2 * θ + 1)) (b : ℝ) (k : ℝ≥0) :
    (candidateCharacteristics hθ htwo hh hγ b k).kappa q =
      ((-(k : ℝ) + b * q + (∫ y, combinedKernel q y ∂candidateLevy θ h) +
        q * ∫ y, correction y ∂candidateLevy θ h : ℝ) : EReal) := by
  let c := candidateCharacteristics hθ htwo hh hγ b k
  have hq₀ : 0 ≤ q := (hθ.trans hq.1).le
  have hl : largeMoment c q ≠ ⊤ := by
    apply ne_of_lt
    exact lt_of_le_of_lt (lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (sub_le_self _ zero_le_one))
      (candidateLevy_exp hθ htwo hh hγ hq.2)
  have hn : negativeMoment c q ≠ ⊤ := (candidateLevy_daughter hθ htwo hh hγ hq.1).ne
  have hC : Integrable ((Iic (1 : ℝ)).indicator (smallIntegrand q)) c.levy :=
    (integrable_indicator_iff measurableSet_Iic).mpr (integrable_smallIntegrand c hq₀)
  have hU : Integrable (upperPart q) c.levy := integrable_upper hθ htwo hh hγ hq₀ hq.2
  have hD : Integrable (daughterPart q) c.levy := integrable_daughter hθ htwo hh hγ hq.1
  have hc : Integrable correction c.levy :=
    (integrable_upper hθ htwo hh hγ zero_le_one (by linarith)).add
      (integrable_daughter hθ htwo hh hγ htwo)
  have hK : Integrable (combinedKernel q) c.levy := by
    refine (((hC.add hU).add hD).sub (hc.const_mul q)).congr ?_
    filter_upwards with y
    change _ + upperPart q y + daughterPart q y - q * correction y = combinedKernel q y
    rw [cutoff_identity, add_sub_cancel_right]
  have hint :
      (∫ y in Iic 1, smallIntegrand q y ∂c.levy) +
        (∫ y in Ioi 1, T51.tailKernel q y ∂c.levy) +
          (∫ y in Iio 0, negativePower q y ∂c.levy) =
        (∫ y, combinedKernel q y ∂c.levy) + q * ∫ y, correction y ∂c.levy := by
    rw [← integral_const_mul, ← integral_add hK (hc.const_mul q)]
    have he : (∫ y, (Iic (1 : ℝ)).indicator (smallIntegrand q) y +
        upperPart q y + daughterPart q y ∂c.levy) =
        ∫ y, combinedKernel q y + q * correction y ∂c.levy :=
      integral_congr_ae (Filter.Eventually.of_forall (cutoff_identity q))
    have hCU : Integrable (fun y => (Iic (1 : ℝ)).indicator (smallIntegrand q) y + upperPart q y) c.levy :=
      hC.add hU
    rw [← he, integral_add hCU hD, integral_add hC hU,
      integral_indicator measurableSet_Iic, upperPart, integral_indicator measurableSet_Ioi,
      daughterPart, integral_indicator measurableSet_Iio]
    rfl
  change c.kappa q = _
  rw [← EReal.coe_toReal ((kappa_ne_top_iff c q).mpr ⟨hl, hn⟩) (kappa_ne_bot c q),
    EReal.coe_eq_coe_iff, kappa_toReal c q hl hn, ← T51.integral_tailKernel c hq₀,
    negativeMoment_toReal_eq_integral c hn]
  change -(k : ℝ) + (0 : ℝ) * q ^ 2 / 2 + b * q + _ + _ + _ = _
  simp only [zero_mul, zero_div, add_zero]
  change _ = -(k : ℝ) + b * q + (∫ y, combinedKernel q y ∂c.levy) +
    q * ∫ y, correction y ∂c.levy
  linear_combination hint

/-- The drift cancelling the two linear compensation terms in the candidate cumulant. -/
noncomputable def candidateDrift (θ h : ℝ) : ℝ :=
  -weightedBranchSlope θ h - ∫ y, correction y ∂candidateLevy θ h

/-- The two compensated Beta branches yield the recentered cumulant, with an
explicit constant that records the chosen killing. -/
theorem candidate_kappa {θ h q : ℝ} (hθ : 0 < θ) (htwo : θ < 2) (hone : θ ≠ 1)
    (hh : h ∈ Ioo (0 : ℝ) 1) (hγ : θ - h ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Ioo θ (2 * θ + 1)) (k : ℝ≥0) :
    (candidateCharacteristics hθ htwo hh hγ (candidateDrift θ h) k).kappa q =
      ((hyperPhi 1 (θ - h) h (q - (1 + θ + h)) +
        2 * Real.cos (Real.pi * h) * Real.Gamma (2 * θ) / Real.Gamma θ - k : ℝ) : EReal) := by
  rw [candidate_kappa_integrals hθ htwo hh hγ hq, integral_combinedKernel hθ htwo hh hγ hq,
    weighted_branch_integrals hθ htwo hone hq.1 hq.2, hyperPhi_one_recenter,
    candidateDrift, EReal.coe_eq_coe_iff]
  ring

end GrowthFragmentationMartingales.P52
