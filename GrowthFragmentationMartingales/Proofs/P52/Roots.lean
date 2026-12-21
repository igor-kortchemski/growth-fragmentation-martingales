/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.ExistsKappaThetaCell
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GrowthFragmentationMartingales.P52

private theorem kappaTheta_hasDerivAt_of_cos_zero {θ q : ℝ}
    (hq : q ∈ Ioo θ (2 * θ + 1)) (hcos : Real.cos (Real.pi * (q - θ)) = 0) :
    HasDerivAt (kappaTheta θ)
      (-Real.sin (Real.pi * (q - θ)) * Real.Gamma (q - θ) * Real.Gamma (1 + 2 * θ - q)) q := by
  have harg := ((hasDerivAt_id q).sub_const θ).const_mul Real.pi
  have htrig := (Real.hasDerivAt_cos (Real.pi * (q - θ))).comp q harg
  have htrig' : HasDerivAt (fun x => Real.cos (Real.pi * (x - θ)) / Real.pi)
      (-Real.sin (Real.pi * (q - θ))) q := by
    convert htrig.div_const Real.pi using 1
    · rfl
    · field_simp [Real.pi_ne_zero]
  have hleft := (Real.hasDerivAt_Gamma_of_pos (sub_pos.mpr hq.1)).comp q
    ((hasDerivAt_id q).sub_const θ)
  have hright := (Real.hasDerivAt_Gamma_of_pos (show 0 < 1 + 2 * θ - q by linarith [hq.2])).comp q
    ((hasDerivAt_id q).const_sub (1 + 2 * θ))
  unfold kappaTheta
  simpa [Function.comp_def, hcos] using (htrig'.fun_mul hleft).fun_mul hright

/-- The two Cramér roots of the cumulant in Proposition 5.2 (prop:hyper). -/
theorem roots_of_kappaTheta {θ : ℝ} (hθ : 1 / 2 < θ) {c : Characteristics}
    (hκ : ∀ q ∈ Ioo θ (2 * θ + 1), c.kappa q = (kappaTheta θ q : EReal)) :
    c.IsUpperRoot (θ + 3 / 2) ∧ c.IsLowerRoot (θ + 1 / 2) (θ + 3 / 2) := by
  have hl : θ + 1 / 2 ∈ Ioo θ (2 * θ + 1) := ⟨by linarith, by linarith⟩
  have hu : θ + 3 / 2 ∈ Ioo θ (2 * θ + 1) := ⟨by linarith, by linarith⟩
  have heq {q : ℝ} (hq : q ∈ Ioo θ (2 * θ + 1)) :
      c.kappaReal =ᶠ[𝓝 q] kappaTheta θ := by
    filter_upwards [Ioo_mem_nhds hq.1 hq.2] with z hz
    simp [Characteristics.kappaReal, hκ z hz]
  have hcosl : Real.cos (Real.pi * (θ + 1 / 2 - θ)) = 0 := by
    rw [show Real.pi * (θ + 1 / 2 - θ) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have harg : Real.pi * (θ + 3 / 2 - θ) = Real.pi / 2 + Real.pi := by ring
  have hcosu : Real.cos (Real.pi * (θ + 3 / 2 - θ)) = 0 := by
    rw [harg, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  refine ⟨⟨by linarith, ?_, ?_, ?_⟩, ⟨by linarith, by linarith, ?_, ?_, ?_⟩⟩
  · filter_upwards [Ioo_mem_nhds hu.1 hu.2] with q hq
    simp [hκ q hq]
  · rw [hκ _ hu, kappaTheta, hcosu]
    simp
  · refine ⟨_, ?_, (kappaTheta_hasDerivAt_of_cos_zero hu hcosu).congr_of_eventuallyEq (heq hu)⟩
    rw [harg, Real.sin_add_pi, Real.sin_pi_div_two, neg_neg, one_mul]
    exact mul_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hu.1))
      (Real.Gamma_pos_of_pos (by linarith [hu.2]))
  · rw [hκ _ hl, kappaTheta, hcosl]
    simp
  · intro q hq
    have hq' : q ∈ Ioo θ (2 * θ + 1) := ⟨hl.1.trans_le hq.1, hq.2.trans_lt hu.2⟩
    simp [hκ q hq']
  · exact ⟨_, ((kappaTheta_hasDerivAt_of_cos_zero hl hcosl).congr_of_eventuallyEq
      (heq hl)).hasDerivWithinAt⟩

private theorem levyMeasure_negative_ne_zero {θ : ℝ} (hθ : -1 < θ) :
    KappaTheta.levyMeasure θ (Iio 0) ≠ 0 := by
  let s := Ioo (1 / 2 : ℝ) 1
  let f : ℝ → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (KappaTheta.densityConstant θ * x ^ (-θ - 1) * (1 - x) ^ (-θ - 1))
  have hs : s ⊆ Real.log ⁻¹' Iio 0 := by
    intro x hx
    exact Real.log_neg (by linarith [hx.1]) hx.2
  have hleft : ((volume : Measure ℝ).restrict s).withDensity f s ≠ 0 := by
    intro hzero
    have hz' := (withDensity_apply_eq_zero (by fun_prop : Measurable f)).mp hzero
    rw [Measure.restrict_apply' measurableSet_Ioo] at hz'
    have hsub : s ⊆ ({x | f x ≠ 0} ∩ s) ∩ s := by
      intro x hx
      have hf : 0 < f x := ENNReal.ofReal_pos.mpr <|
        mul_pos (mul_pos (KappaTheta.densityConstant_pos hθ)
          (Real.rpow_pos_of_pos (by linarith [hx.1]) _))
          (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)
      exact ⟨⟨hf.ne', hx⟩, hx⟩
    have hz := measure_mono_null (μ := (volume : Measure ℝ)) hsub hz'
    norm_num [s, Real.volume_Ioo] at hz
  have hratio : KappaTheta.ratioMeasure θ s ≠ 0 := by
    rw [KappaTheta.ratioMeasure, Measure.add_apply]
    exact fun h => hleft (add_eq_zero.mp h).1
  rw [KappaTheta.levyMeasure, Measure.map_apply Real.measurable_log measurableSet_Iio]
  exact fun h => hratio (measure_mono_null hs h)

/-- The explicit cell of Proposition 5.2 (prop:hyper) has both roots and is admissible. -/
theorem exists_admissible_kappaTheta_cell {θ : ℝ} (hθ : θ ∈ Ioc (1 / 2 : ℝ) (3 / 2)) :
    ∃ cL : Characteristics, IsKappaThetaCell θ cL ∧ cL.IsAdmissible (θ + 3 / 2) ∧
      cL.IsLowerRoot (θ + 1 / 2) (θ + 3 / 2) := by
  have assemble (c : Characteristics) (hc : IsKappaThetaCell θ c)
      (hm : c.levy = KappaTheta.levyMeasure θ) :
      ∃ cL : Characteristics, IsKappaThetaCell θ cL ∧ cL.IsAdmissible (θ + 3 / 2) ∧
        cL.IsLowerRoot (θ + 1 / 2) (θ + 3 / 2) := by
    obtain ⟨hu, hl⟩ := roots_of_kappaTheta hθ.1 hc.2.2
    exact ⟨c, hc, ⟨by rw [hm]; exact levyMeasure_negative_ne_zero (by linarith [hθ.1]), hu⟩, hl⟩
  by_cases h : θ = 1
  · subst θ
    exact assemble _ KappaTheta.isKappaThetaCell_one rfl
  · exact assemble _ (KappaTheta.isKappaThetaCell_of_ne_one hθ h) rfl

end GrowthFragmentationMartingales.P52
