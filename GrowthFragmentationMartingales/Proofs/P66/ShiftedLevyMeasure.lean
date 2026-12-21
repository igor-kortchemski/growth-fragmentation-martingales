/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.CellIdentification
public import GrowthFragmentationMartingales.Proofs.P66.LargestLevyMeasure
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P66

open KappaTheta N2Shift

noncomputable def negDensity (θ x : ℝ) : ℝ :=
  densityConstant θ * x ^ (-θ - 1) * (1 - x) ^ (-θ - 1)

noncomputable def posDensity (θ x : ℝ) : ℝ :=
  densityConstant θ * positiveMultiplier θ * x ^ (-θ - 1) * (x - 1) ^ (-θ - 1)

private theorem integral_reflect_ratio (F : ℝ → ℝ≥0∞) :
    (∫⁻ x in Ioo (1 / 2 : ℝ) 1, F (1 - x)) = ∫⁻ x in Ioo (0 : ℝ) (1 / 2), F x := by
  have hp : MeasurePreserving (fun x : ℝ => 1 - x) volume volume :=
    (measurePreserving_add_left (volume : Measure ℝ) 1).comp (Measure.measurePreserving_neg _)
  let e := (MeasurableEquiv.neg ℝ).trans (MeasurableEquiv.addLeft (1 : ℝ))
  have he : MeasurableEmbedding (fun x : ℝ => 1 - x) := e.measurableEmbedding
  have hs : (fun x : ℝ => 1 - x) ⁻¹' Ioo 0 (1 / 2) = Ioo (1 / 2) 1 := by
    ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> intro hx <;>
      exact ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
  rw [← hs]
  exact hp.setLIntegral_comp_preimage_emb he F _

private theorem lintegral_imageLevy_kappaTheta {θ : ℝ} {cL : Characteristics}
    (hL : cL.levy = levyMeasure θ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂imageLevy cL) =
      ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (negDensity θ x) * f (Real.log x) := by
  rw [imageLevy, lintegral_map hf measurable_jumpMap, ← lintegral_indicator measurableSet_Iio, hL]
  have hg : Measurable ((Iio (0 : ℝ)).indicator (fun y => f (jumpMap y))) :=
    (hf.comp measurable_jumpMap).indicator measurableSet_Iio
  rw [lintegral_levyMeasure θ hg]
  have he : (∫⁻ x in Ioo (1 / 2 : ℝ) 1,
      ENNReal.ofReal (negDensity θ x) *
        (Iio (0 : ℝ)).indicator (fun y => f (jumpMap y)) (Real.log x)) =
      ∫⁻ x in Ioo (1 / 2 : ℝ) 1,
        (fun z => ENNReal.ofReal (negDensity θ z) * f (Real.log z)) (1 - x) := by
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro x hx
    have hx₀ : 0 < x := by linarith [hx.1]
    have hx₁ := Real.log_neg hx₀ hx.2
    dsimp only
    rw [indicator_of_mem (show Real.log x ∈ Iio (0 : ℝ) from hx₁)]
    unfold jumpMap negDensity
    rw [Real.exp_log hx₀, sub_sub_cancel]
    congr 1
    ring
  have hz : (∫⁻ x in Ioi (1 : ℝ),
      ENNReal.ofReal (posDensity θ x) *
        (Iio (0 : ℝ)).indicator (fun y => f (jumpMap y)) (Real.log x)) = 0 := by
    rw [← lintegral_zero]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [indicator_of_notMem (show Real.log x ∉ Iio (0 : ℝ) from
      not_lt_of_ge (Real.log_pos hx).le), mul_zero]
  change (∫⁻ x in Ioo (1 / 2 : ℝ) 1,
      ENNReal.ofReal (negDensity θ x) * (Iio (0 : ℝ)).indicator
        (fun y => f (jumpMap y)) (Real.log x)) +
    (∫⁻ x in Ioi (1 : ℝ),
      ENNReal.ofReal (posDensity θ x) * (Iio (0 : ℝ)).indicator
        (fun y => f (jumpMap y)) (Real.log x)) = _
  rw [he, integral_reflect_ratio (fun z => ENNReal.ofReal (negDensity θ z) * f (Real.log z)), hz, add_zero]

/-- Reflection of the daughter measure extends the negative density of the
largest cell from the upper half of the ratio interval to the full interval. -/
theorem lintegral_baseLevy_kappaTheta {θ : ℝ} {cL : Characteristics}
    (hL : cL.levy = levyMeasure θ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂baseLevy cL) =
      (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (negDensity θ x) * f (Real.log x)) +
      (∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (posDensity θ x) * f (Real.log x)) := by
  rw [baseLevy, lintegral_add_measure, lintegral_imageLevy_kappaTheta hL hf, hL,
    lintegral_levyMeasure θ hf]
  have hs : Ioo (0 : ℝ) 1 =ᵐ[(volume : Measure ℝ)]
      Ioo 0 (1 / 2) ∪ Ioo (1 / 2) 1 := by
    filter_upwards [(volume : Measure ℝ).ae_ne (1 / 2)] with x hx
    simp only [mem_Ioo, mem_union]
    grind
  have hd : Disjoint (Ioo (0 : ℝ) (1 / 2)) (Ioo (1 / 2) 1) :=
    Set.disjoint_left.mpr fun _ h h' => h.2.asymm h'.1
  rw [setLIntegral_congr hs, Measure.restrict_union hd measurableSet_Ioo, lintegral_add_measure]
  let A := ∫⁻ x in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (negDensity θ x) * f (Real.log x)
  let B := ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (negDensity θ x) * f (Real.log x)
  let C := ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (posDensity θ x) * f (Real.log x)
  change (A + C) + B = (B + A) + C
  ac_rfl

private theorem lintegral_perimeterJumpMeasure_split {rule : PerimeterRule}
    {c θ : ℝ} {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂perimeterJumpMeasure rule c θ) =
      (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (ratioJumpDensity rule c θ x) * f (Real.log x)) +
      (∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (ratioJumpDensity rule c θ x) * f (Real.log x)) := by
  rw [perimeterJumpMeasure, lintegral_map hf Real.measurable_log]
  have hg : Measurable (fun x => f (Real.log x)) := hf.comp Real.measurable_log
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_ratioJumpDensity rule c θ).ennreal_ofReal hg]
  have hs : Ioi (0 : ℝ) =ᵐ[(volume : Measure ℝ)] Ioo 0 1 ∪ Ioi 1 := by
    filter_upwards [(volume : Measure ℝ).ae_ne 1] with x hx
    simp only [mem_Ioi, mem_Ioo, mem_union]
    grind
  have hd : Disjoint (Ioo (0 : ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr fun _ h h' => h.2.asymm h'
  rw [setLIntegral_congr hs, Measure.restrict_union hd measurableSet_Ioi, lintegral_add_measure]
  rfl

/-- After tilting by the Cramér shift, the two full-ratio densities have
exactly the coefficients from the discrete perimeter transitions. -/
theorem perimeterJumpMeasure_shift {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {rule : PerimeterRule} (hr : rule ≠ .largest) :
    perimeterJumpMeasure rule c θ =
      ENNReal.ofReal (cq c θ) • tiltedLevy cL (perimeterWeightExponent θ rule + θ + 1) := by
  let w := perimeterWeightExponent θ rule + θ + 1
  let a := ENNReal.ofReal (cq c θ)
  let r := perimeterWeightExponent θ rule
  let p := -θ - 1
  obtain ⟨hn, hp⟩ := largest_density_constants hq
  have hL' := (kappaThetaCell_data ⟨hq.2.2.2.1, hq.2.2.2.2.1⟩ hL).2
  have hA := (cq_pos hq).le
  have hC := (densityConstant_pos (by linarith [hq.2.2.2.1] : -1 < θ)).le
  have hP := positiveMultiplier_nonneg ⟨hq.2.2.2.1.le, hq.2.2.2.2.1.le⟩
  have he {x : ℝ} (hx : 0 < x) : tiltWeight w (Real.log x) = ENNReal.ofReal (x ^ w) := by
    rw [tiltWeight, Real.rpow_def_of_pos hx, mul_comm]
  have hpow {x : ℝ} (hx : 0 < x) : x ^ p * x ^ w = x ^ r := by
    rw [← Real.rpow_add hx, show p + w = r by dsimp [p, w, r]; ring]
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_perimeterJumpMeasure_split hf, tiltedLevy_eq, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_tiltWeight w) hf]
  have hg : Measurable (fun y => tiltWeight w y * f y) := (measurable_tiltWeight w).mul hf
  change _ = a * ∫⁻ y, tiltWeight w y * f y ∂baseLevy cL
  rw [lintegral_baseLevy_kappaTheta hL' hg, mul_add, ← lintegral_const_mul, ← lintegral_const_mul]
  · congr 1
    · apply setLIntegral_congr_fun measurableSet_Ioo
      intro x hx
      have hN : 0 ≤ negDensity θ x := by
        unfold negDensity
        have hx₀ := hx.1.le
        have hx₁ := sub_nonneg.mpr hx.2.le
        positivity
      have hs : limitSplitFactor rule x = 1 := by cases rule <;> simp_all [limitSplitFactor]
      dsimp only
      rw [ratioJumpDensity, ite_eq_right hx.2.asymm, hs, one_mul, he hx.1]
      change _ = a * (ENNReal.ofReal (negDensity θ x) * (ENNReal.ofReal (x ^ w) * f (Real.log x)))
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (mul_nonneg hA hN)]
      congr 2
      unfold negDensity
      change c / Real.cos ((1 + θ) * Real.pi) * (1 - x) ^ p * x ^ r =
        cq c θ * (densityConstant θ * x ^ p * (1 - x) ^ p) * x ^ w
      rw [← hn, ← hpow hx.1]
      ring
    · apply setLIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hx₀ : 0 < x := zero_lt_one.trans hx
      have hQ : 0 ≤ posDensity θ x := by
        unfold posDensity
        have hx₁ := sub_nonneg.mpr hx.le
        positivity
      dsimp only
      rw [ratioJumpDensity, ite_eq_left (show 1 < x from hx), he hx₀]
      change _ = a * (ENNReal.ofReal (posDensity θ x) * (ENNReal.ofReal (x ^ w) * f (Real.log x)))
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (mul_nonneg hA hQ)]
      congr 2
      unfold posDensity
      change c * (x - 1) ^ p * x ^ r =
        cq c θ * (densityConstant θ * positiveMultiplier θ * x ^ p * (x - 1) ^ p) * x ^ w
      rw [← hpow hx₀]
      linear_combination -hp * (x - 1) ^ p * x ^ p * x ^ w
  · exact (by unfold posDensity; fun_prop : Measurable (fun x => ENNReal.ofReal (posDensity θ x))).mul
      (hg.comp Real.measurable_log)
  · exact (by unfold negDensity; fun_prop : Measurable (fun x => ENNReal.ofReal (negDensity θ x))).mul
      (hg.comp Real.measurable_log)

/-- The three discrete jump limits are the accelerated jump measures of
the three characteristics supplied to Proposition 6.6. -/
theorem perimeterJumpMeasure_eq_characteristics {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ + 3 / 2)) (hm : cm.IsShiftOf cL (θ + 1 / 2)) :
    perimeterJumpMeasure .infinite c θ = ENNReal.ofReal (cq c θ) • cp.levy ∧
    perimeterJumpMeasure .largest c θ = ENNReal.ofReal (cq c θ) • cL.levy ∧
    perimeterJumpMeasure .pointed c θ = ENNReal.ofReal (cq c θ) • cm.levy := by
  have hθ : θ ∈ Ioo (1 / 2 : ℝ) (3 / 2) := ⟨hq.2.2.2.1, hq.2.2.2.2.1⟩
  obtain ⟨⟨_, _, hpl, _⟩, ⟨_, _, hml, _⟩⟩ := kappaTheta_shifts_data hθ hL hp hm
  refine ⟨?_, ?_, ?_⟩
  · rw [perimeterJumpMeasure_shift hq hL (by decide : PerimeterRule.infinite ≠ .largest), hpl]
    rw [perimeterWeightExponent, show 1 / 2 + θ + 1 = θ + 3 / 2 by ring]
  · rw [(kappaThetaCell_data hθ hL).2]
    exact perimeterJumpMeasure_largest hq
  · rw [perimeterJumpMeasure_shift hq hL (by decide : PerimeterRule.pointed ≠ .largest), hml]
    rw [perimeterWeightExponent, show -(1 / 2) + θ + 1 = θ + 1 / 2 by ring]

end GrowthFragmentationMartingales.P66
