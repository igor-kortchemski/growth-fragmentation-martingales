/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.LimitTests
public import GrowthFragmentationMartingales.Proofs.KappaTheta.Measure

public section

open MeasureTheory Set GrowthFragmentationMartingales.KappaTheta Filter
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P66

/-- The locally largest ratio density has the time multiplier from
Proposition 6.6 and the two coefficients of `eq:PsiTheta`. -/
theorem largest_density_constants {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) :
    cq c θ * densityConstant θ = c / Real.cos ((1 + θ) * Real.pi) ∧
    cq c θ * densityConstant θ * positiveMultiplier θ = c := by
  have hcos : positiveMultiplier θ = Real.cos ((1 + θ) * Real.pi) := by
    unfold positiveMultiplier
    rw [show (1 + θ) * Real.pi = Real.pi * (θ - 1 / 2) + Real.pi / 2 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_add_pi_div_two, neg_neg]
  have hΓ := Real.Gamma_pos_of_pos (by linarith [hq.2.2.2.1] : 0 < θ + 1)
  have hc : Real.cos ((1 + θ) * Real.pi) ≠ 0 := by
    intro hz
    have hh := cq_pos hq
    unfold cq at hh
    simp [hz] at hh
  have h : cq c θ * densityConstant θ = c / Real.cos ((1 + θ) * Real.pi) := by
    unfold cq densityConstant
    rw [add_comm 1 θ]
    field_simp [Real.pi_ne_zero, hΓ.ne']
  exact ⟨h, by rw [h, hcos, div_mul_cancel₀ _ hc]⟩

/-- The jump measure for the locally largest rule is the accelerated
canonical Lévy measure of `eq:PsiTheta`. -/
theorem perimeterJumpMeasure_largest {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) :
    perimeterJumpMeasure .largest c θ = ENNReal.ofReal (cq c θ) • levyMeasure θ := by
  obtain ⟨hn, hp⟩ := largest_density_constants hq
  let a := ENNReal.ofReal (cq c θ)
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let L (x : ℝ) := ENNReal.ofReal (densityConstant θ * x ^ (-θ - 1) * (1 - x) ^ (-θ - 1))
  let R (x : ℝ) := ENNReal.ofReal
    (densityConstant θ * positiveMultiplier θ * x ^ (-θ - 1) * (x - 1) ^ (-θ - 1))
  let U := Ioo (1 / 2 : ℝ) 1
  let V := Ioi (1 : ℝ)
  have hA : 0 ≤ cq c θ := (cq_pos hq).le
  have hC : 0 ≤ densityConstant θ := (densityConstant_pos (by linarith [hq.2.2.2.1])).le
  have hP : 0 ≤ positiveMultiplier θ := positiveMultiplier_nonneg
    ⟨hq.2.2.2.1.le, hq.2.2.2.2.1.le⟩
  have hL : Measurable L := by dsimp [L]; fun_prop
  have hR : Measurable R := by dsimp [R]; fun_prop
  have hU : MeasurableSet U := measurableSet_Ioo
  have hV : MeasurableSet V := measurableSet_Ioi
  have hUL : U ⊆ Ioi 0 := fun _ hx => (by norm_num : (0 : ℝ) < 1 / 2).trans hx.1
  have hVL : V ⊆ Ioi 0 := fun _ hx => zero_lt_one.trans hx
  have he : (fun x => ENNReal.ofReal (ratioJumpDensity .largest c θ x)) =ᵐ[μ]
      fun x => a * (U.indicator L x + V.indicator R x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, μ.ae_ne 1] with x hx h1
    have hx₀ : 0 < x := hx
    rcases lt_or_gt_of_ne h1 with h | h
    · by_cases hh : 1 / 2 < x
      · rw [indicator_of_mem (show x ∈ U from ⟨hh, h⟩),
          indicator_of_notMem (show x ∉ V from h.asymm), add_zero, ratioJumpDensity,
          ite_eq_right h.asymm]
        simp only [limitSplitFactor, ite_eq_left hh, one_mul, perimeterWeightExponent]
        dsimp only [L, a]
        rw [← ENNReal.ofReal_mul hA, ← hn]
        congr 1
        ring
      · rw [indicator_of_notMem (show x ∉ U from fun hx => hh hx.1),
          indicator_of_notMem (show x ∉ V from h.asymm), add_zero, mul_zero,
          ratioJumpDensity, ite_eq_right h.asymm]
        simp only [limitSplitFactor, ite_eq_right hh, zero_mul, ENNReal.ofReal_zero]
    · rw [indicator_of_notMem (show x ∉ U from fun hx => h.asymm hx.2),
        indicator_of_mem (show x ∈ V from h), zero_add, ratioJumpDensity, ite_eq_left h]
      dsimp only [R, a, perimeterWeightExponent]
      rw [← ENNReal.ofReal_mul hA]
      congr 1
      linear_combination -hp * (x - 1) ^ (-θ - 1) * x ^ (-θ - 1)
  have heq : μ.withDensity (fun x => ENNReal.ofReal (ratioJumpDensity .largest c θ x)) =
      a • ratioMeasure θ := by
    rw [withDensity_congr_ae he]
    ext s hs
    have hi : Measurable (fun x => U.indicator L x + V.indicator R x) :=
      (hL.indicator hU).add (hR.indicator hV)
    rw [withDensity_apply _ hs, lintegral_const_mul a hi,
      lintegral_add_left (hL.indicator hU), lintegral_indicator hU, lintegral_indicator hV]
    rw [ratioMeasure, Measure.smul_apply, smul_eq_mul, Measure.add_apply,
      withDensity_apply _ hs, withDensity_apply _ hs]
    rw [Measure.restrict_restrict hU, Measure.restrict_restrict hV]
    have hUs : U ∩ s ⊆ Ioi 0 := inter_subset_left.trans hUL
    have hVs : V ∩ s ⊆ Ioi 0 := inter_subset_left.trans hVL
    change a * ((∫⁻ x, L x ∂μ.restrict (U ∩ s)) + ∫⁻ x, R x ∂μ.restrict (V ∩ s)) =
      a * ((∫⁻ x, L x ∂(volume.restrict U).restrict s) + ∫⁻ x, R x ∂(volume.restrict V).restrict s)
    dsimp only [μ]
    rw [Measure.restrict_restrict_of_subset hUs, Measure.restrict_restrict_of_subset hVs,
      Measure.restrict_restrict hs, Measure.restrict_restrict hs, inter_comm s U, inter_comm s V]
  rw [perimeterJumpMeasure, heq, Measure.map_smul _ Real.measurable_log.aemeasurable, levyMeasure]

end GrowthFragmentationMartingales.P66
