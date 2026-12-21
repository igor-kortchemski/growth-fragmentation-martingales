/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section5
public import GrowthFragmentationMartingales.Proofs.T51.LevyUniqueness

/-! The shift of a possibly killed cumulant for Theorem 5.1 (`thm:kappaphi`). -/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.T51

open N2Shift

lemma psi_zero (c : Characteristics) : c.Psi 0 = -(c.killing : ℝ) := by
  simp [Characteristics.Psi]

lemma psi_ne_top_of_exp_moment (c : Characteristics) {q r : ℝ} (hqr : q ≤ r)
    (hr : ∫⁻ y in Ioi 1, ENNReal.ofReal (Real.exp (r * y)) ∂c.levy < ⊤) :
    c.Psi q ≠ ⊤ := by
  apply (psi_ne_top_iff c q).mpr
  apply ne_of_lt
  refine lt_of_le_of_lt ?_ hr
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := c.levy) measurableSet_Ioi] with y hy
  exact ENNReal.ofReal_le_ofReal (le_trans (sub_le_self _ zero_le_one)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hqr (by linarith [mem_Ioi.mp hy]))))

private lemma tilted_min_lt_top (c : Characteristics) {w : ℝ}
    (hw : 0 ≤ w) (hκ : c.kappa w ≠ ⊤) :
    (∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂tiltedLevy c w) < ⊤ := by
  rcases hw.eq_or_lt with hz | hw
  · subst w
    rw [tiltedLevy_eq, show tiltWeight 0 = 1 by funext y; simp [tiltWeight],
      withDensity_one, baseLevy, lintegral_add_measure]
    have hi := image_weighted_min_lt_top c hκ
    simp only [tiltWeight, zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul] at hi
    exact ENNReal.add_lt_top.mpr ⟨c.lintegral_min_sq_lt_top, hi⟩
  · exact tiltedLevy_min_lt_top c hw hκ

private lemma tilted_exists_exp_moment (c : Characteristics) {w : ℝ} (hw : 0 ≤ w)
    (hexp : ∃ r : ℝ, 0 < r ∧ largeMoment c (r + w) ≠ ⊤) :
    ∃ r : ℝ, 0 < r ∧ ∫⁻ y in Ioi 1, ENNReal.ofReal (Real.exp (r * y)) ∂tiltedLevy c w < ∞ := by
  rcases hw.eq_or_lt with rfl | hw
  · obtain ⟨r, hr, hfin⟩ := c.exists_exp_moment
    refine ⟨r, hr, ?_⟩
    rw [tiltedLevy_eq, show tiltWeight 0 = 1 by funext y; simp [tiltWeight],
      withDensity_one, baseLevy, Measure.restrict_add, lintegral_add_measure,
      Measure.restrict_eq_zero.mpr (imageLevy_Ioi_one c), lintegral_zero_measure, add_zero]
    exact hfin
  · exact tiltedLevy_exists_exp_moment c hw hexp

private lemma tilted_tail (c d : Characteristics) (w q : ℝ)
    (hd : d.levy = tiltedLevy c w) : largeMoment d q = weightedLargeMoment c w q := by
  unfold largeMoment weightedLargeMoment
  rw [hd, tiltedLevy_eq, setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _
    (measurable_tiltWeight w) _ measurableSet_Ioi
    (.of_forall fun _ => ENNReal.ofReal_lt_top), baseLevy,
    Measure.restrict_add, lintegral_add_measure,
    Measure.restrict_eq_zero.mpr (imageLevy_Ioi_one c), lintegral_zero_measure, add_zero]
  rfl

private lemma smallIntegral_tilted_nonneg (c : Characteristics) {w q : ℝ}
    (hw : 0 ≤ w) (hq : 0 ≤ q) (hn : negativeMoment c (q + w) ≠ ⊤)
    (h0 : negativeMoment c w ≠ ⊤) :
    (∫ y in Iic 1, smallIntegrand q y ∂tiltedLevy c w) =
      (∫ y in Iic 1, smallIntegrand (q + w) y ∂c.levy) -
      (∫ y in Iic 1, smallIntegrand w y ∂c.levy) + q * cutoffDrift c w +
      (∫ y in Iio 0, negativePower (q + w) y ∂c.levy) -
      (∫ y in Iio 0, negativePower w y ∂c.levy) + q * compensationDrift c w := by
  rw [tiltedLevy_eq, setIntegral_withDensity_eq_setIntegral_toReal_smul
    (measurable_tiltWeight w) (.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Iic]
  change (∫ z in Iic 1, (tiltWeight w z).toReal * smallIntegrand q z ∂baseLevy c) = _
  rw [smallIntegral_baseLevy c w q (integrable_weighted_smallIntegrand c hq hw)
      (integrable_image_weighted_small c hn h0)]
  have hi := imageSmallIntegral_eq c hn h0
  unfold negativePower at hi ⊢
  rw [hi]
  have hsmall : (∫ y in Iic 1, Real.exp (w * y) * smallIntegrand q y ∂c.levy) =
      (∫ y in Iic 1, smallIntegrand (q + w) y ∂c.levy) -
      (∫ y in Iic 1, smallIntegrand w y ∂c.levy) + q * cutoffDrift c w := by
    rcases hw.eq_or_lt with rfl | hw
    · simp [smallIntegrand, cutoffDrift]
    · exact weightedSmallIntegral_eq c hw hq
  rw [hsmall]
  ring

lemma psi_ne_top_iff_shifted_kappa {c d : Characteristics} {w q : ℝ}
    (hw : 0 ≤ w) (hq : 0 ≤ q) (hkfin : c.kappa w ≠ ⊤)
    (hlevy : d.levy = tiltedLevy c w) : d.Psi q ≠ ⊤ ↔ c.kappa (w + q) ≠ ⊤ := by
  rw [add_comm w q, psi_ne_top_iff, kappa_ne_top_iff, tilted_tail c d w q hlevy,
    weightedLargeMoment_eq c w q hq hw, ENNReal.add_ne_top,
    and_iff_left (largeMoment_ne_top_of_kappa_ne_top hkfin),
    and_iff_left (negativeMoment_ne_top_of_kappa_ne_top_of_le hkfin (by linarith))]

/-- The finite shift identity before matching the drift and killing terms. -/
lemma psi_toReal_shift_affine {c d : Characteristics} {w q : ℝ}
    (hw : 0 ≤ w) (hq : 0 ≤ q) (hkfin : c.kappa w ≠ ⊤)
    (hσ : d.sigmaSq = c.sigmaSq) (hlevy : d.levy = tiltedLevy c w)
    (hfin : d.Psi q ≠ ⊤) :
    (d.Psi q).toReal = (c.kappa (w + q)).toReal - (c.kappa w).toReal -
      d.killing + (d.drift - shiftedDrift c w) * q := by
  rw [add_comm w q]
  have hwfin := largeMoment_ne_top_of_kappa_ne_top hkfin
  have hn := negativeMoment_ne_top_of_kappa_ne_top_of_le hkfin (by linarith : w ≤ q + w)
  have hcfin := largeMoment_ne_top_of_kappa_ne_top
    (add_comm w q ▸ (psi_ne_top_iff_shifted_kappa hw hq hkfin hlevy).mp hfin)
  have hdfin := (psi_ne_top_iff d q).mp hfin
  have hd := tilted_tail c d w q hlevy
  have htReal := congrArg ENNReal.toReal (weightedLargeMoment_eq c w q hq hw)
  rw [ENNReal.toReal_add (hd ▸ hdfin) hwfin, ← hd] at htReal
  have hdReal := psi_toReal d q hdfin
  have hcReal := kappa_toReal c (q + w) hcfin hn
  have h0 := negativeMoment_ne_top_of_kappa_ne_top hkfin
  have hkReal := kappa_toReal c w hwfin h0
  rw [hσ, hlevy, smallIntegral_tilted_nonneg c hw hq hn h0] at hdReal
  rw [negativeMoment_toReal_eq_integral c hn] at hcReal
  rw [negativeMoment_toReal_eq_integral c h0] at hkReal
  unfold shiftedDrift compensationDrift at *
  linear_combination hdReal - hcReal + hkReal - htReal

/-- Shift at a finite nonpositive value of the cumulant and preserve the extended exponent. -/
lemma exists_shifted_characteristics (c : Characteristics) {w : ℝ}
    (hw : 0 ≤ w) (hk : c.kappa w ≤ 0)
    (hexp : ∃ r : ℝ, 0 < r ∧ largeMoment c (r + w) ≠ ⊤) :
    ∃ d : Characteristics, d.sigmaSq = c.sigmaSq ∧
      d.levy = tiltedLevy c w ∧ d.drift = shiftedDrift c w ∧
      ∀ q : ℝ, 0 ≤ q → d.Psi q = c.kappa (w + q) := by
  have hkfin : c.kappa w ≠ ⊤ := by
    intro ht
    rw [ht] at hk
    exact EReal.zero_ne_top (top_le_iff.mp hk)
  let d : Characteristics :=
    { sigmaSq := c.sigmaSq
      drift := shiftedDrift c w
      levy := tiltedLevy c w
      killing := ⟨-(c.kappa w).toReal, neg_nonneg.mpr (EReal.toReal_nonpos hk)⟩
      levy_zero := tiltedLevy_zero c w
      lintegral_min_sq_lt_top := tilted_min_lt_top c hw hkfin
      exists_exp_moment := tilted_exists_exp_moment c hw hexp }
  refine ⟨d, rfl, rfl, rfl, fun q hq => ?_⟩
  have hf := psi_ne_top_iff_shifted_kappa (c := c) (d := d) hw hq hkfin rfl
  by_cases hfin : d.Psi q = ⊤
  · rw [hfin, not_ne_iff.mp (mt hf.mpr (not_ne_iff.mpr hfin))]
  · have hreal := psi_toReal_shift_affine hw hq hkfin (d := d) rfl rfl hfin
    have hkill : (d.killing : ℝ) = -(c.kappa w).toReal := rfl
    have hdrift : d.drift = shiftedDrift c w := rfl
    rw [hkill, hdrift, sub_self, zero_mul, add_zero, sub_neg_eq_add, sub_add_cancel] at hreal
    rw [← EReal.coe_toReal hfin (psi_ne_bot d q),
      ← EReal.coe_toReal (hf.mp hfin) (kappa_ne_bot c _), hreal]

/-- Every representation identifies the input exponent's Gaussian coefficient and tilted measure. -/
lemma data_of_rep {c cL : Characteristics} {w r : ℝ} (hw : 0 ≤ w) (hr : 0 < r)
    (hm : ∫⁻ y in Ioi 1, ENNReal.ofReal (Real.exp (r * y)) ∂c.levy < ⊤)
    (hrep : c.IsLocallyLargestRep w cL) :
    c.sigmaSq = cL.sigmaSq ∧ c.levy = tiltedLevy cL w ∧ c.drift = shiftedDrift cL w := by
  have hz := hrep.2 0 le_rfl
  rw [add_zero, psi_zero] at hz
  have hκ : cL.kappa w ≤ 0 := by
    rw [hz, ← EReal.coe_neg, EReal.coe_nonpos]
    exact neg_nonpos.mpr (by positivity)
  have he : ∃ r' : ℝ, 0 < r' ∧ largeMoment cL (r' + w) ≠ ⊤ := by
    refine ⟨r, hr, largeMoment_ne_top_of_kappa_ne_top ?_⟩
    rw [add_comm, hrep.2 r hr.le]
    exact psi_ne_top_of_exp_moment c le_rfl hm
  obtain ⟨d, hσ, hlevy, hd, heq⟩ := exists_shifted_characteristics cL hw hκ he
  have hcd : c = d := by
    apply psi_eqOn_injective c d (a := r / 2) (b := r) (by linarith) (by linarith)
    · exact fun _ hq => psi_ne_top_of_exp_moment c hq.2.le hm
    · intro q hq
      have hq0 : 0 ≤ q := (by linarith : 0 ≤ r / 2).trans hq.1.le
      rw [heq q hq0, hrep.2 q hq0]
  exact ⟨hcd ▸ hσ, hcd ▸ hlevy, hcd ▸ hd⟩

end GrowthFragmentationMartingales.T51
