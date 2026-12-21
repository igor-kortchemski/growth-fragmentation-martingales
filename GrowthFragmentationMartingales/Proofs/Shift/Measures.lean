/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Shift.Integrability

/-! Measure-theoretic formulas for the tilted Lévy measure. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N2Shift

/-- The pushforward part of the tilted Lévy measure, before exponential weighting. -/
noncomputable def imageLevy (c : Characteristics) : Measure ℝ :=
  (c.levy.restrict (Iio 0)).map jumpMap

/-- The original and pushforward parts before exponential weighting. -/
noncomputable def baseLevy (c : Characteristics) : Measure ℝ := c.levy + imageLevy c

/-- The exponential density in the tilted Lévy measure. -/
noncomputable def tiltWeight (ω y : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (ω * y))

lemma tiltedLevy_eq (c : Characteristics) (ω : ℝ) :
    tiltedLevy c ω = (baseLevy c).withDensity (tiltWeight ω) := rfl

lemma measurable_tiltWeight (ω : ℝ) : Measurable (tiltWeight ω) := by
  unfold tiltWeight
  fun_prop

lemma tiltWeight_toReal (ω y : ℝ) : (tiltWeight ω y).toReal = Real.exp (ω * y) := by
  exact ENNReal.toReal_ofReal (Real.exp_pos _).le

lemma imageLevy_apply_eq_zero_of_subset_Ici {c : Characteristics} {s : Set ℝ}
    (hs : MeasurableSet s) (hs0 : s ⊆ Ici 0) : imageLevy c s = 0 := by
  rw [imageLevy, Measure.map_apply measurable_jumpMap hs,
    Measure.restrict_apply (hs.preimage measurable_jumpMap)]
  have hempty : jumpMap ⁻¹' s ∩ Iio 0 = ∅ := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_empty_iff_false, iff_false]
    intro hy
    have hneg := jumpMap_neg hy.2
    exact (not_lt_of_ge (hs0 hy.1)) hneg
  rw [hempty, measure_empty]

lemma imageLevy_zero (c : Characteristics) : imageLevy c {0} = 0 := by
  apply imageLevy_apply_eq_zero_of_subset_Ici (measurableSet_singleton 0)
  intro y hy
  rw [mem_singleton_iff] at hy
  subst y
  exact mem_Ici.mpr le_rfl

lemma imageLevy_Ioi_one (c : Characteristics) : imageLevy c (Ioi 1) = 0 := by
  apply imageLevy_apply_eq_zero_of_subset_Ici measurableSet_Ioi
  intro y hy
  exact mem_Ici.mpr (le_trans (by norm_num) hy.le)

lemma imageLevy_largeMoment (c : Characteristics) (q : ℝ) :
    ∫⁻ y in Ioi 1, ENNReal.ofReal (Real.exp (q * y) - 1) ∂imageLevy c = 0 := by
  have h : (imageLevy c).restrict (Ioi 1) = 0 :=
    Measure.restrict_eq_zero.mpr (imageLevy_Ioi_one c)
  rw [h]
  simp

lemma imageLevy_restrict_Iic_one (c : Characteristics) :
    (imageLevy c).restrict (Iic 1) = imageLevy c := by
  apply Measure.restrict_eq_self_of_ae_mem
  change ∀ᵐ z ∂Measure.map jumpMap (c.levy.restrict (Iio 0)), z ≤ 1
  apply (MeasureTheory.ae_map_iff measurable_jumpMap.aemeasurable (by measurability)).2
  filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
  have hneg := jumpMap_neg (show y < 0 from hy)
  linarith

lemma tiltWeight_jumpMap {y : ℝ} (hy : y < 0) (ω : ℝ) :
    tiltWeight ω (jumpMap y) = ENNReal.ofReal ((1 - Real.exp y) ^ ω) := by
  rw [tiltWeight, exp_mul_jumpMap hy]

lemma smallIntegral_imageLevy (c : Characteristics) (ω q : ℝ) :
    ∫ z in Iic 1, (tiltWeight ω z).toReal * smallIntegrand q z ∂imageLevy c =
      ∫ y in Iio 0, (1 - Real.exp y) ^ ω *
        ((1 - Real.exp y) ^ q + q * Real.exp y - 1) ∂c.levy := by
  rw [imageLevy, setIntegral_map (f := fun z : ℝ => (tiltWeight ω z).toReal * smallIntegrand q z)
    (μ := c.levy.restrict (Iio 0)) measurableSet_Iic
    ((measurable_tiltWeight ω).ennreal_toReal.mul
      (measurable_smallIntegrand q)).aestronglyMeasurable
    measurable_jumpMap.aemeasurable]
  have hset : jumpMap ⁻¹' Iic 1 =ᵐ[c.levy.restrict (Iio 0)] (univ : Set ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
    have hneg := jumpMap_neg (show y < 0 from hy)
    simp only [mem_preimage, mem_Iic, mem_univ]
    exact eq_true (le_trans (jumpMap_neg (show y < 0 from hy)).le (show (0 : ℝ) ≤ 1 by norm_num))
  rw [setIntegral_congr_set hset, setIntegral_univ]
  apply setIntegral_congr_fun measurableSet_Iio
  intro y hy
  change y < 0 at hy
  dsimp only
  rw [tiltWeight_toReal, smallIntegrand, exp_mul_jumpMap hy ω, exp_mul_jumpMap hy q,
    exp_jumpMap hy]
  ring

lemma smallIntegral_baseLevy (c : Characteristics) (ω q : ℝ)
    (hμ : IntegrableOn (fun y => Real.exp (ω * y) * smallIntegrand q y) (Iic 1) c.levy)
    (hν : IntegrableOn (fun z => (tiltWeight ω z).toReal * smallIntegrand q z)
      (Iic 1) (imageLevy c)) :
    ∫ z in Iic 1, (tiltWeight ω z).toReal * smallIntegrand q z ∂baseLevy c =
      (∫ y in Iic 1, Real.exp (ω * y) * smallIntegrand q y ∂c.levy) +
        ∫ y in Iio 0, (1 - Real.exp y) ^ ω *
          ((1 - Real.exp y) ^ q + q * Real.exp y - 1) ∂c.levy := by
  have hμ' : IntegrableOn (fun z => (tiltWeight ω z).toReal * smallIntegrand q z)
      (Iic 1) c.levy := by
    simpa only [tiltWeight_toReal] using hμ
  rw [baseLevy, Measure.restrict_add, integral_add_measure hμ' hν, smallIntegral_imageLevy]
  simp only [tiltWeight_toReal]

/-- Tail integral of the exponentially weighted original Lévy measure. -/
noncomputable def weightedLargeMoment (c : Characteristics) (ω q : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Ioi 1, tiltWeight ω y * ENNReal.ofReal (Real.exp (q * y) - 1) ∂c.levy

lemma weightedLargeMoment_eq (c : Characteristics) (ω q : ℝ) (hq : 0 ≤ q) (hω : 0 ≤ ω) :
    largeMoment c (q + ω) = weightedLargeMoment c ω q + largeMoment c ω := by
  rw [largeMoment, weightedLargeMoment, largeMoment, ← lintegral_add_left'
    (f := fun y : ℝ => tiltWeight ω y * ENNReal.ofReal (Real.exp (q * y) - 1))
    (((measurable_tiltWeight ω).mul (by fun_prop)).aemeasurable)]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have hy0 : (0 : ℝ) < y := lt_trans zero_lt_one hy
  dsimp only
  unfold tiltWeight
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le
      (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hq hy0.le))))
      (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hω hy0.le)))]
  apply congrArg ENNReal.ofReal
  rw [show (q + ω) * y = q * y + ω * y by ring, Real.exp_add]
  ring

end GrowthFragmentationMartingales.N2Shift
