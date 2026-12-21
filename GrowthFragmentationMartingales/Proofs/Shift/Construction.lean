/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Shift.Measures

/-! Construction of the shifted characteristics. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N2Shift

lemma tiltedLevy_zero (c : Characteristics) (ω : ℝ) : tiltedLevy c ω {0} = 0 := by
  rw [tiltedLevy_eq, withDensity_apply _ (measurableSet_singleton 0), baseLevy,
    Measure.restrict_add, lintegral_add_measure]
  have hμ : c.levy.restrict {0} = 0 := Measure.restrict_eq_zero.mpr c.levy_zero
  have hν : (imageLevy c).restrict {0} = 0 := Measure.restrict_eq_zero.mpr (imageLevy_zero c)
  rw [hμ, hν]
  simp

lemma measure_Ioi_one_lt_top (c : Characteristics) : c.levy (Ioi 1) < ⊤ := by
  calc
    c.levy (Ioi 1) = ∫⁻ _y in Ioi 1, (1 : ℝ≥0∞) ∂c.levy := (setLIntegral_one _).symm
    _ = ∫⁻ y in Ioi 1, ENNReal.ofReal (min 1 (y ^ 2)) ∂c.levy := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro y hy
      dsimp only
      rw [min_eq_left (by nlinarith [show (1 : ℝ) < y from hy]), ENNReal.ofReal_one]
    _ ≤ ∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂c.levy := setLIntegral_le_lintegral _ _
    _ < ⊤ := c.lintegral_min_sq_lt_top

lemma original_weighted_min_lt_top (c : Characteristics) {ω : ℝ}
    (hω : 0 < ω) (hκ : c.kappa ω ≠ ⊤) :
    (∫⁻ y, tiltWeight ω y * ENNReal.ofReal (min 1 (y ^ 2)) ∂c.levy) < ⊤ := by
  let D : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp ω) * ENNReal.ofReal (min 1 (y ^ 2)) +
    (Ioi 1).indicator (fun z => ENNReal.ofReal (Real.exp (ω * z) - 1)) y
  have hD : (∫⁻ y, D y ∂c.levy) < ⊤ := by
    unfold D
    rw [lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_indicator measurableSet_Ioi]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      c.lintegral_min_sq_lt_top, lt_top_iff_ne_top.mpr
      (largeMoment_ne_top_of_kappa_ne_top hκ)⟩
  apply (show (∫⁻ y, D y ∂c.levy) < ⊤ from hD).trans_le' ?_
  apply lintegral_mono
  intro y
  change tiltWeight ω y * ENNReal.ofReal (min 1 (y ^ 2)) ≤ D y
  dsimp [D]
  by_cases hy1 : y ≤ 1
  · have hyw : ω * y ≤ ω := by
      by_cases hy0 : y ≤ 0
      · exact (mul_nonpos_of_nonneg_of_nonpos hω.le hy0).trans hω.le
      · nlinarith
    have hnmem : y ∉ Ioi 1 := not_lt.mpr hy1
    simp only [indicator_of_notMem hnmem, add_zero]
    exact mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hyw)) (by positivity)
  · have hy : 1 < y := lt_of_not_ge hy1
    unfold tiltWeight
    rw [min_eq_left (by nlinarith : (1 : ℝ) ≤ y ^ 2), ENNReal.ofReal_one, mul_one]
    rw [indicator_of_mem (show y ∈ Ioi 1 from hy), mul_one]
    calc
      ENNReal.ofReal (Real.exp (ω * y)) = ENNReal.ofReal (1 + (Real.exp (ω * y) - 1)) := by
        congr 1
        ring
      _ = 1 + ENNReal.ofReal (Real.exp (ω * y) - 1) := by
        rw [ENNReal.ofReal_add zero_le_one (by
          have : ω * y ≥ 0 := mul_nonneg hω.le (by linarith)
          linarith [Real.one_le_exp this]), ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal (Real.exp ω) + ENNReal.ofReal (Real.exp (ω * y) - 1) := by
        apply add_le_add _ le_rfl
        simpa only [ENNReal.ofReal_one] using
          (ENNReal.ofReal_le_ofReal (Real.one_le_exp hω.le))


lemma image_weighted_min_lt_top (c : Characteristics) {ω : ℝ}
    (hκ : c.kappa ω ≠ ⊤) :
    (∫⁻ z, tiltWeight ω z * ENNReal.ofReal (min 1 (z ^ 2)) ∂imageLevy c) < ⊤ := by
  rw [imageLevy, lintegral_map (f := fun z : ℝ =>
    tiltWeight ω z * ENNReal.ofReal (min 1 (z ^ 2)))
    ((measurable_tiltWeight ω).mul (by fun_prop)) measurable_jumpMap]
  apply (show negativeMoment c ω < ⊤ from
    lt_top_iff_ne_top.mpr (negativeMoment_ne_top_of_kappa_ne_top hκ)).trans_le' ?_
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
  rw [tiltWeight_jumpMap hy]
  calc
    ENNReal.ofReal ((1 - Real.exp y) ^ ω) * ENNReal.ofReal (min 1 (jumpMap y ^ 2))
      ≤ ENNReal.ofReal ((1 - Real.exp y) ^ ω) * 1 :=
        mul_le_mul_of_nonneg_left (by simp) (by positivity)
    _ = ENNReal.ofReal ((1 - Real.exp y) ^ ω) := mul_one _

lemma tiltedLevy_min_lt_top (c : Characteristics) {ω : ℝ}
    (hω : 0 < ω) (hκ : c.kappa ω ≠ ⊤) :
    (∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂tiltedLevy c ω) < ⊤ := by
  rw [tiltedLevy_eq, lintegral_withDensity_eq_lintegral_mul _
    (measurable_tiltWeight ω) (by fun_prop), baseLevy, lintegral_add_measure]
  exact ENNReal.add_lt_top.mpr ⟨original_weighted_min_lt_top c hω hκ,
    image_weighted_min_lt_top c hκ⟩

lemma original_weighted_exp_eq (c : Characteristics) {ω r : ℝ}
    (hω : 0 < ω) (hr : 0 < r) :
    (∫⁻ y in Ioi 1, tiltWeight ω y * ENNReal.ofReal (Real.exp (r * y)) ∂c.levy) =
      largeMoment c (r + ω) + c.levy (Ioi 1) := by
  rw [largeMoment, ← setLIntegral_one (Ioi 1), ← lintegral_add_left'
    (f := fun y : ℝ => ENNReal.ofReal (Real.exp ((r + ω) * y) - 1)) (by fun_prop)]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have hy0 : (0 : ℝ) < y := lt_trans zero_lt_one hy
  dsimp only
  unfold tiltWeight
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sub_nonneg.mpr (Real.one_le_exp
    (mul_nonneg (add_nonneg hr.le hω.le) hy0.le))) zero_le_one]
  apply congrArg ENNReal.ofReal
  rw [show (r + ω) * y = r * y + ω * y by ring, Real.exp_add]
  ring

lemma tiltedLevy_exists_exp_moment (c : Characteristics) {ω : ℝ} (hω : 0 < ω)
    (hexp : ∃ r : ℝ, 0 < r ∧ largeMoment c (r + ω) ≠ ⊤) :
    ∃ r : ℝ, 0 < r ∧ ∫⁻ y in Ioi 1,
      ENNReal.ofReal (Real.exp (r * y)) ∂tiltedLevy c ω < ⊤ := by
  obtain ⟨r, hr, hfin⟩ := hexp
  refine ⟨r, hr, ?_⟩
  rw [tiltedLevy_eq, setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _
    (measurable_tiltWeight ω) _ measurableSet_Ioi (Filter.Eventually.of_forall (fun _ =>
      ENNReal.ofReal_lt_top)), baseLevy, Measure.restrict_add, lintegral_add_measure,
    ]
  simp only [Pi.mul_apply]
  have hi : (∫⁻ y in Ioi 1, tiltWeight ω y * ENNReal.ofReal (Real.exp (r * y)) ∂imageLevy c) = 0 := by
    have h : (imageLevy c).restrict (Ioi 1) = 0 :=
      Measure.restrict_eq_zero.mpr (imageLevy_Ioi_one c)
    rw [h]
    simp
  rw [hi, add_zero, original_weighted_exp_eq c hω hr]
  exact ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hfin, measure_Ioi_one_lt_top c⟩

/-- The constructed characteristics; the hypotheses are precisely what its Lévy fields need. -/
noncomputable def shiftedCharacteristics (c : Characteristics) (ω : ℝ)
    (hω : 0 < ω) (hκ : c.kappa ω = 0)
    (hexp : ∃ r : ℝ, 0 < r ∧ largeMoment c (r + ω) ≠ ⊤) : Characteristics where
  sigmaSq := c.sigmaSq
  drift := shiftedDrift c ω
  levy := tiltedLevy c ω
  killing := 0
  levy_zero := tiltedLevy_zero c ω
  lintegral_min_sq_lt_top := tiltedLevy_min_lt_top c hω (hκ.symm ▸ EReal.zero_ne_top)
  exists_exp_moment := tiltedLevy_exists_exp_moment c hω hexp

@[simp] lemma shiftedCharacteristics_killing (c : Characteristics) (ω : ℝ)
    (hω : 0 < ω) (hκ : c.kappa ω = 0) (hexp) :
    (shiftedCharacteristics c ω hω hκ hexp).killing = 0 := rfl

@[simp] lemma shiftedCharacteristics_sigmaSq (c : Characteristics) (ω : ℝ)
    (hω : 0 < ω) (hκ : c.kappa ω = 0) (hexp) :
    (shiftedCharacteristics c ω hω hκ hexp).sigmaSq = c.sigmaSq := rfl

@[simp] lemma shiftedCharacteristics_drift (c : Characteristics) (ω : ℝ)
    (hω : 0 < ω) (hκ : c.kappa ω = 0) (hexp) :
    (shiftedCharacteristics c ω hω hκ hexp).drift = shiftedDrift c ω := rfl

@[simp] lemma shiftedCharacteristics_levy (c : Characteristics) (ω : ℝ)
    (hω : 0 < ω) (hκ : c.kappa ω = 0) (hexp) :
    (shiftedCharacteristics c ω hω hκ hexp).levy = tiltedLevy c ω := rfl

end GrowthFragmentationMartingales.N2Shift
