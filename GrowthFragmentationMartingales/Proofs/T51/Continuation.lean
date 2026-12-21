/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T51.RepresentationMeasure
public import GrowthFragmentationMartingales.Proofs.T51.NegativePart

/-! Continuation of the compensated cumulant and identification of the killing rate. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace GrowthFragmentationMartingales.T51

open N2Shift

/-- The compensated kernel including the upper cutoff. -/
@[expose] noncomputable def cutoffKernel (q y : ℝ) : ℝ :=
  Real.exp (q * y) - 1 + q * (if y ≤ 1 then 1 - Real.exp y else 0)

noncomputable def positivePart (c : Characteristics) (q : ℝ) : ℝ :=
  ∫ y in Ioi 0, cutoffKernel q y ∂c.levy

/-- The part of the cumulant that continues beyond the positive-jump moment interval. -/
@[expose] noncomputable def testForm (c : Characteristics) (k b q : ℝ) : ℝ :=
  -k + c.sigmaSq * q ^ 2 / 2 + b * q + negativePart c q

lemma kappa_toReal_eq_testForm_add (c : Characteristics) {q : ℝ}
    (hq : 0 ≤ q) (hl : largeMoment c q ≠ ⊤) (hn : negativeMoment c q ≠ ⊤) :
    (c.kappa q).toReal = testForm c c.killing c.drift q + positivePart c q := by
  have heq₀ : Iic (0 : ℝ) =ᵐ[c.levy] Iio (0 : ℝ) := by
    have hz : ∀ᵐ y ∂c.levy, y ∈ ({0}ᶜ : Set ℝ) := mem_ae_iff.mpr (by simpa using c.levy_zero)
    filter_upwards [hz] with y hy
    exact propext ⟨fun h => lt_of_le_of_ne h (by simpa using hy), le_of_lt⟩
  have hs : ∫ y in Iic 1, smallIntegrand q y ∂c.levy =
      (∫ y in Ioc 0 1, smallIntegrand q y ∂c.levy) +
        ∫ y in Iio 0, smallIntegrand q y ∂c.levy := by
    have h := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi
      (integrable_smallIntegrand c hq)
    rwa [Measure.restrict_restrict measurableSet_Ioi, compl_Ioi,
      Measure.restrict_restrict measurableSet_Iic, Ioi_inter_Iic,
      inter_eq_left.mpr (Iic_subset_Iic.mpr (by norm_num)), setIntegral_congr_set heq₀,
      eq_comm] at h
  have hp : positivePart c q = (∫ y in Ioc 0 1, smallIntegrand q y ∂c.levy) +
      (largeMoment c q).toReal := by
    have hpart : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
      ext y
      simp only [mem_union, mem_Ioc, mem_Ioi]
      constructor
      · exact fun h => h.elim And.left (fun hy => zero_lt_one.trans hy)
      · intro hy
        exact (le_or_gt y 1).imp (fun h => ⟨hy, h⟩) id
    have hdis : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
      Set.disjoint_left.mpr fun _ hy hz => not_lt_of_ge hy.2 hz
    have hsmall : (∫ y in Ioc 0 1, cutoffKernel q y ∂c.levy) =
        ∫ y in Ioc 0 1, smallIntegrand q y ∂c.levy := by
      exact setIntegral_congr_fun measurableSet_Ioc fun y hy => by
        simp only [cutoffKernel, smallIntegrand, ite_eq_left hy.2]
    have htail : (∫ y in Ioi 1, cutoffKernel q y ∂c.levy) =
        ∫ y in Ioi 1, tailKernel q y ∂c.levy := by
      exact setIntegral_congr_fun measurableSet_Ioi fun y hy => by
        simp [cutoffKernel, tailKernel, not_le.mpr hy]
    have hi₁ : IntegrableOn (cutoffKernel q) (Ioc 0 1) c.levy := by
      apply ((integrable_smallIntegrand c hq).mono_set Ioc_subset_Iic_self).congr_fun _
        measurableSet_Ioc
      intro y hy
      simp only [cutoffKernel, smallIntegrand, ite_eq_left hy.2]
    have hi₂ : IntegrableOn (cutoffKernel q) (Ioi 1) c.levy := by
      apply (integrable_tailKernel c hq hl).congr_fun _ measurableSet_Ioi
      intro y hy
      simp [cutoffKernel, tailKernel, not_le.mpr hy]
    rw [positivePart, ← hpart, setIntegral_union hdis measurableSet_Ioi hi₁ hi₂, hsmall,
      htail, integral_tailKernel c hq]
  rw [kappa_toReal c q hl hn, hs, testForm, negativePart_eq c hq hn, hp]
  ring

lemma positivePart_eq_testIntegral {c cL : Characteristics} {w : ℝ}
    (hbase : c.expTiltedLevy w = baseLevy cL) (q : ℝ) :
    positivePart cL q =
      ∫ y in Ioi 0, cutoffKernel q y * Real.exp (-w * y) ∂c.levy := by
  have hpos : (c.expTiltedLevy w).restrict (Ioi 0) = cL.levy.restrict (Ioi 0) := by
    rw [hbase, baseLevy, Measure.restrict_add, Measure.restrict_eq_zero.mpr
      (imageLevy_apply_eq_zero_of_subset_Ici measurableSet_Ioi Ioi_subset_Ici_self), add_zero]
  rw [positivePart, ← hpos]
  change ∫ y in Ioi 0, cutoffKernel q y ∂c.expTiltedLevy w = _
  change ∫ y in Ioi 0, cutoffKernel q y ∂c.levy.withDensity (tiltWeight (-w)) = _
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_tiltWeight (-w))
    (.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Ioi]
  simp only [tiltWeight_toReal, smul_eq_mul, mul_comm]

lemma fTest_eq_testForm_of_rep {c cL : Characteristics} {w r : ℝ}
    (hw : 0 ≤ w) (hr : 0 < r)
    (hm : ∫⁻ y in Ioi 1, ENNReal.ofReal (Real.exp (r * y)) ∂c.levy < ⊤)
    (hrep : c.IsLocallyLargestRep w cL) :
    EqOn (c.fTest w) (testForm cL cL.killing cL.drift) (Ioo w (w + r)) := by
  obtain ⟨_, hlevy, _⟩ := data_of_rep hw hr hm hrep
  intro q hq
  have hq0 : 0 ≤ q - w := sub_nonneg.mpr hq.1.le
  have hrepq := hrep.2 (q - w) hq0
  rw [show w + (q - w) = q by ring] at hrepq
  have hfin : cL.kappa q ≠ ⊤ := by
    rw [hrepq]
    exact psi_ne_top_of_exp_moment c (by linarith [hq.2]) hm
  change (c.Psi (q - w)).toReal - (∫ y in Ioi 0, cutoffKernel q y * Real.exp (-w * y) ∂c.levy) = _
  rw [← hrepq, ← positivePart_eq_testIntegral (expTiltedLevy_eq_baseLevy hlevy),
    kappa_toReal_eq_testForm_add cL (hw.trans hq.1.le)
      (largeMoment_ne_top_of_kappa_ne_top hfin) (negativeMoment_ne_top_of_kappa_ne_top hfin),
    add_sub_cancel_right]

lemma analyticOnNhd_testForm (c : Characteristics) {w : ℝ} (hw : 0 ≤ w)
    (hs : c.levy (Iio (-Real.log 2)) = 0) (hn : negativeMoment c w ≠ ⊤) (k b : ℝ) :
    AnalyticOnNhd ℝ (testForm c k b) (Ioi (min w 2)) := by
  intro q hq
  apply AnalyticAt.add
  · fun_prop
  · exact analyticOnNhd_negativePart c hw hs hn q hq

lemma testForm_killingCombination (c : Characteristics) (k b : ℝ) :
    15 * testForm c k b 4 - 6 * testForm c k b 5 - 10 * testForm c k b 3 = k := by
  have hi {q : ℝ} (hq : 2 ≤ q) :
      IntegrableOn (fun y => splitKernel q (Real.exp y)) (Iio 0) c.levy :=
    integrable_splitKernel c (by linarith)
      (ne_of_lt ((negativeMoment_antitone hq).trans_lt (negativeMoment_ne_top_of_two c).lt_top))
  exact killingCombination_eq (hi (by norm_num)) (hi (by norm_num)) (hi (by norm_num))
    k c.sigmaSq b

lemma analyticTest_of_rep {c cL : Characteristics} {w r : ℝ}
    (hw : 0 ≤ w) (hr : 0 < r)
    (hm : ∫⁻ y in Ioi 1, ENNReal.ofReal (Real.exp (r * y)) ∂c.levy < ⊤)
    (hrep : c.IsLocallyLargestRep w cL) :
    c.AnalyticTest w r (testForm cL cL.killing cL.drift) := by
  have hk : cL.kappa w ≠ ⊤ := by
    have h := hrep.2 0 le_rfl
    rw [add_zero, psi_zero] at h
    rw [h, ← EReal.coe_neg]
    exact EReal.coe_ne_top _
  exact ⟨analyticOnNhd_testForm cL hw hrep.1 (negativeMoment_ne_top_of_kappa_ne_top hk) _ _,
    fun _ hq => fTest_eq_testForm_of_rep hw hr hm hrep hq⟩

lemma killing_of_rep {c cL : Characteristics} {w r : ℝ} {F : ℝ → ℝ}
    (hw : 0 ≤ w) (hr : 0 < r)
    (hm : ∫⁻ y in Ioi 1, ENNReal.ofReal (Real.exp (r * y)) ∂c.levy < ⊤)
    (hrep : c.IsLocallyLargestRep w cL) (hF : c.AnalyticTest w r F) :
    (cL.killing : ℝ) = 15 * F 4 - 6 * F 5 - 10 * F 3 := by
  have heq := analyticTest_eqOn hr hF (analyticTest_of_rep hw hr hm hrep)
  have heq_at {q : ℝ} (hq : 2 < q) : F q = testForm cL cL.killing cL.drift q :=
    heq ((min_le_right w 2).trans_lt hq)
  rw [heq_at (by norm_num : (2 : ℝ) < 4), heq_at (by norm_num : (2 : ℝ) < 5),
    heq_at (by norm_num : (2 : ℝ) < 3), testForm_killingCombination]

end GrowthFragmentationMartingales.T51
