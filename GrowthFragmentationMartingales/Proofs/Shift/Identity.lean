/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Shift.Construction

/-! The Lévy--Khintchine identity for the shifted characteristics. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N2Shift

lemma psi_ne_top_iff (c : Characteristics) (q : ℝ) :
    c.Psi q ≠ ⊤ ↔ largeMoment c q ≠ ⊤ := by
  rw [Characteristics.Psi, EReal.add_ne_top_iff_ne_top_right
    (EReal.coe_ne_bot _) (EReal.coe_ne_top _)]
  simp only [largeMoment, ne_eq, EReal.coe_ennreal_eq_top_iff]

lemma psi_ne_bot (c : Characteristics) (q : ℝ) : c.Psi q ≠ ⊥ := by
  unfold Characteristics.Psi
  exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, EReal.coe_ennreal_ne_bot _⟩

lemma kappa_ne_bot (c : Characteristics) (q : ℝ) : c.kappa q ≠ ⊥ := by
  unfold Characteristics.kappa
  exact EReal.add_ne_bot_iff.mpr ⟨psi_ne_bot c q, EReal.coe_ennreal_ne_bot _⟩

lemma psi_toReal (c : Characteristics) (q : ℝ) (hq : largeMoment c q ≠ ⊤) :
    (c.Psi q).toReal = -(c.killing : ℝ) + c.sigmaSq * q ^ 2 / 2 + c.drift * q +
      (∫ y in Iic 1, smallIntegrand q y ∂c.levy) + (largeMoment c q).toReal := by
  rw [Characteristics.Psi, EReal.toReal_add (EReal.coe_ne_top _)
    (EReal.coe_ne_bot _) (by change ((largeMoment c q : ℝ≥0∞) : EReal) ≠ ⊤; simpa using hq)
    (EReal.coe_ennreal_ne_bot _)]
  simp only [EReal.toReal_coe, EReal.toReal_coe_ennreal]
  rfl

lemma kappa_toReal (c : Characteristics) (q : ℝ)
    (hl : largeMoment c q ≠ ⊤) (hn : negativeMoment c q ≠ ⊤) :
    (c.kappa q).toReal = -(c.killing : ℝ) + c.sigmaSq * q ^ 2 / 2 + c.drift * q +
      (∫ y in Iic 1, smallIntegrand q y ∂c.levy) +
      (largeMoment c q).toReal + (negativeMoment c q).toReal := by
  rw [Characteristics.kappa, EReal.toReal_add ((psi_ne_top_iff c q).mpr hl) (psi_ne_bot c q)
    (by change ((negativeMoment c q : ℝ≥0∞) : EReal) ≠ ⊤; simpa using hn)
    (EReal.coe_ennreal_ne_bot _), psi_toReal c q hl,
    EReal.toReal_coe_ennreal]
  rw [show (∫⁻ y in Iio 0, ENNReal.ofReal ((1 - Real.exp y) ^ q) ∂c.levy) =
    negativeMoment c q from rfl]

lemma negativeMoment_toReal_eq_integral (c : Characteristics) {q : ℝ}
    (hq : negativeMoment c q ≠ ⊤) :
    (negativeMoment c q).toReal = ∫ y in Iio 0, negativePower q y ∂c.levy := by
  have h := congrArg EReal.toReal (negativeMoment_coe_eq_integral c hq)
  simpa only [EReal.toReal_coe_ennreal, EReal.toReal_coe] using h

lemma largeMoment_shiftedCharacteristics (c : Characteristics) (ω q : ℝ)
    (hω : 0 < ω) (hκ : c.kappa ω = 0) (hexp) :
    largeMoment (shiftedCharacteristics c ω hω hκ hexp) q = weightedLargeMoment c ω q := by
  unfold largeMoment weightedLargeMoment
  simp only [shiftedCharacteristics_levy]
  rw [tiltedLevy_eq, setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _
    (measurable_tiltWeight ω) _ measurableSet_Ioi
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)), baseLevy,
    Measure.restrict_add, lintegral_add_measure]
  simp only [Pi.mul_apply]
  have hi : (∫⁻ y in Ioi 1, tiltWeight ω y * ENNReal.ofReal (Real.exp (q * y) - 1)
      ∂imageLevy c) = 0 := by
    have h : (imageLevy c).restrict (Ioi 1) = 0 :=
      Measure.restrict_eq_zero.mpr (imageLevy_Ioi_one c)
    rw [h]
    simp
  rw [hi, add_zero]

lemma integrableOn_cutoffIntegrand (c : Characteristics) {ω : ℝ} (hω : 0 < ω) :
    IntegrableOn (fun y => (1 - Real.exp y) * (Real.exp (ω * y) - 1)) (Iic 1) c.levy := by
  have h := ((integrable_weighted_smallIntegrand c (q := 1) zero_le_one hω.le).sub
    (integrable_smallIntegrand c (q := 1 + ω) (by linarith))).add
      (integrable_smallIntegrand c hω.le)
  apply h.congr_fun _ measurableSet_Iic
  intro y _hy
  exact (cutoffIntegrand_eq_one ω y).symm

lemma weightedSmallIntegral_eq (c : Characteristics) {ω q : ℝ}
    (hω : 0 < ω) (hq : 0 ≤ q) :
    (∫ y in Iic 1, Real.exp (ω * y) * smallIntegrand q y ∂c.levy) =
      (∫ y in Iic 1, smallIntegrand (q + ω) y ∂c.levy) -
        (∫ y in Iic 1, smallIntegrand ω y ∂c.levy) + q * cutoffDrift c ω := by
  have hQ := integrable_smallIntegrand c (q := q + ω) (by linarith)
  have h0 := integrable_smallIntegrand c hω.le
  have hH := integrableOn_cutoffIntegrand c hω
  calc
    (∫ y in Iic 1, Real.exp (ω * y) * smallIntegrand q y ∂c.levy) =
        ∫ y in Iic 1, (smallIntegrand (q + ω) y - smallIntegrand ω y +
          q * ((1 - Real.exp y) * (Real.exp (ω * y) - 1))) ∂c.levy := by
      apply setIntegral_congr_fun measurableSet_Iic
      intro y _hy
      dsimp only
      unfold smallIntegrand
      rw [show (q + ω) * y = q * y + ω * y by ring, Real.exp_add]
      ring
    _ = (∫ y in Iic 1, smallIntegrand (q + ω) y ∂c.levy) -
        (∫ y in Iic 1, smallIntegrand ω y ∂c.levy) +
          q * cutoffDrift c ω := by
      rw [integral_add (f := fun y : ℝ => smallIntegrand (q + ω) y - smallIntegrand ω y)
        (g := fun y : ℝ => q * ((1 - Real.exp y) * (Real.exp (ω * y) - 1)))
        (hQ.sub h0) (hH.const_mul q),
        integral_sub (f := smallIntegrand (q + ω)) (g := smallIntegrand ω) hQ h0,
        integral_const_mul]
      rfl

lemma imageSmallIntegral_eq (c : Characteristics) {ω q : ℝ}
    (hneg : negativeMoment c (q + ω) ≠ ⊤)
    (hroot : negativeMoment c ω ≠ ⊤) :
    (∫ y in Iio 0, negativePower ω y *
        (negativePower q y + q * Real.exp y - 1) ∂c.levy) =
      (∫ y in Iio 0, negativePower (q + ω) y ∂c.levy) -
        (∫ y in Iio 0, negativePower ω y ∂c.levy) + q * compensationDrift c ω := by
  have hQ := integrableOn_negativePower c hneg
  have h0 := integrableOn_negativePower c hroot
  have hD := integrableOn_compensationIntegrand c hroot
  calc
    (∫ y in Iio 0, negativePower ω y *
        (negativePower q y + q * Real.exp y - 1) ∂c.levy) =
        ∫ y in Iio 0, (negativePower (q + ω) y - negativePower ω y +
          q * (Real.exp y * negativePower ω y)) ∂c.levy := by
      apply setIntegral_congr_fun measurableSet_Iio
      intro y hy
      dsimp only
      have hp : negativePower (q + ω) y = negativePower q y * negativePower ω y := by
        exact Real.rpow_add (one_sub_exp_pos hy) q ω
      rw [hp]
      ring
    _ = (∫ y in Iio 0, negativePower (q + ω) y ∂c.levy) -
        (∫ y in Iio 0, negativePower ω y ∂c.levy) + q * compensationDrift c ω := by
      rw [integral_add (f := fun y : ℝ => negativePower (q + ω) y - negativePower ω y)
        (g := fun y : ℝ => q * (Real.exp y * negativePower ω y)) (hQ.sub h0) (hD.const_mul q),
        integral_sub (f := negativePower (q + ω)) (g := negativePower ω) hQ h0,
        integral_const_mul]
      rfl

lemma integrable_image_weighted_small (c : Characteristics) {ω q : ℝ}
    (hneg : negativeMoment c (q + ω) ≠ ⊤)
    (hroot : negativeMoment c ω ≠ ⊤) :
    IntegrableOn (fun z => (tiltWeight ω z).toReal * smallIntegrand q z)
      (Iic 1) (imageLevy c) := by
  change Integrable _ ((imageLevy c).restrict (Iic 1))
  rw [imageLevy_restrict_Iic_one]
  unfold imageLevy
  apply (integrable_map_measure ((measurable_tiltWeight ω).ennreal_toReal.mul
    (measurable_smallIntegrand q)).aestronglyMeasurable measurable_jumpMap.aemeasurable).2
  have hQ := integrableOn_negativePower c hneg
  have h0 := integrableOn_negativePower c hroot
  have hD := integrableOn_compensationIntegrand c hroot
  apply ((hQ.sub h0).add (hD.const_mul q)).congr_fun _ measurableSet_Iio
  intro y hy
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
  change negativePower (q + ω) y - negativePower ω y + q * (Real.exp y * negativePower ω y) =
    (tiltWeight ω (jumpMap y)).toReal * smallIntegrand q (jumpMap y)
  have hp : negativePower (q + ω) y = negativePower q y * negativePower ω y := by
    exact Real.rpow_add (one_sub_exp_pos hy) q ω
  rw [tiltWeight_toReal, smallIntegrand, exp_mul_jumpMap hy ω, exp_mul_jumpMap hy q,
    exp_jumpMap hy, hp]
  unfold negativePower
  ring

lemma smallIntegral_tiltedLevy (c : Characteristics) {ω q : ℝ}
    (hω : 0 < ω) (hq : 0 ≤ q) (hneg : negativeMoment c (q + ω) ≠ ⊤)
    (hroot : negativeMoment c ω ≠ ⊤) :
    (∫ z in Iic 1, smallIntegrand q z ∂tiltedLevy c ω) =
      (∫ y in Iic 1, Real.exp (ω * y) * smallIntegrand q y ∂c.levy) +
        ∫ y in Iio 0, negativePower ω y *
          (negativePower q y + q * Real.exp y - 1) ∂c.levy := by
  rw [tiltedLevy_eq, setIntegral_withDensity_eq_setIntegral_toReal_smul
    (measurable_tiltWeight ω) (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))
    _ measurableSet_Iic]
  change (∫ z in Iic 1, (tiltWeight ω z).toReal * smallIntegrand q z ∂baseLevy c) = _
  exact smallIntegral_baseLevy c ω q (integrable_weighted_smallIntegrand c hq hω.le)
    (integrable_image_weighted_small c hneg hroot)


lemma shiftedCharacteristics_isShiftOf (c : Characteristics) (ω q : ℝ)
    (hω : 0 < ω) (hκ : c.kappa ω = 0) (hexp) (hq : 0 ≤ q) :
    (shiftedCharacteristics c ω hω hκ hexp).Psi q = c.kappa (q + ω) := by
  let c' := shiftedCharacteristics c ω hω hκ hexp
  have hkroot : c.kappa ω ≠ ⊤ := hκ.symm ▸ EReal.zero_ne_top
  have hlroot : largeMoment c ω ≠ ⊤ := largeMoment_ne_top_of_kappa_ne_top hkroot
  have hnroot : negativeMoment c ω ≠ ⊤ := negativeMoment_ne_top_of_kappa_ne_top hkroot
  have hn : negativeMoment c (q + ω) ≠ ⊤ :=
    negativeMoment_ne_top_of_kappa_ne_top_of_le hkroot (by linarith)
  have htail := weightedLargeMoment_eq c ω q hq hω.le
  by_cases htop : c.kappa (q + ω) = ⊤
  · have hl : largeMoment c (q + ω) = ⊤ := by
      by_contra hl
      exact ((kappa_ne_top_iff c (q + ω)).mpr ⟨hl, hn⟩) htop
    have hw : weightedLargeMoment c ω q = ⊤ := by
      rw [htail] at hl
      exact (ENNReal.add_eq_top.mp hl).resolve_right hlroot
    rw [Characteristics.Psi]
    change (_ : EReal) + ((largeMoment c' q : ℝ≥0∞) : EReal) = _
    rw [show largeMoment c' q = weightedLargeMoment c ω q from
      largeMoment_shiftedCharacteristics c ω q hω hκ hexp, hw]
    rw [EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), htop]
  · have hk : c.kappa (q + ω) ≠ ⊤ := htop
    have hl : largeMoment c (q + ω) ≠ ⊤ := largeMoment_ne_top_of_kappa_ne_top hk
    have hw : weightedLargeMoment c ω q ≠ ⊤ := by
      intro hw
      apply hl
      rw [htail, hw]
      simp
    have hl' : largeMoment c' q ≠ ⊤ := by
      rw [show largeMoment c' q = weightedLargeMoment c ω q from
        largeMoment_shiftedCharacteristics c ω q hω hκ hexp]
      exact hw
    have hpsi' : c'.Psi q ≠ ⊤ := (psi_ne_top_iff c' q).mpr hl'
    have hrootReal : 0 = -(c.killing : ℝ) + c.sigmaSq * ω ^ 2 / 2 + c.drift * ω +
        (∫ y in Iic 1, smallIntegrand ω y ∂c.levy) +
        (largeMoment c ω).toReal + (negativeMoment c ω).toReal := by
      calc
        0 = (c.kappa ω).toReal := by rw [hκ]; rfl
        _ = _ := kappa_toReal c ω hlroot hnroot
    rw [negativeMoment_toReal_eq_integral c hnroot] at hrootReal
    have htailReal := congrArg ENNReal.toReal htail
    rw [ENNReal.toReal_add hw hlroot] at htailReal
    have hwReal : (weightedLargeMoment c ω q).toReal =
        (largeMoment c (q + ω)).toReal - (largeMoment c ω).toReal := by
      linarith
    have hreal : (c'.Psi q).toReal = (c.kappa (q + ω)).toReal := by
      rw [psi_toReal c' q hl', kappa_toReal c (q + ω) hl hn]
      simp only [c', shiftedCharacteristics_killing, shiftedCharacteristics_sigmaSq,
        shiftedCharacteristics_drift, shiftedCharacteristics_levy]
      rw [smallIntegral_tiltedLevy c hω hq hn hnroot, weightedSmallIntegral_eq c hω hq,
        imageSmallIntegral_eq c hn hnroot,
        show largeMoment c' q = weightedLargeMoment c ω q from
          largeMoment_shiftedCharacteristics c ω q hω hκ hexp,
        negativeMoment_toReal_eq_integral c hn, hwReal]
      dsimp only [shiftedDrift]
      norm_num
      linear_combination hrootReal
    calc
      c'.Psi q = ((c'.Psi q).toReal : EReal) := (EReal.coe_toReal hpsi' (psi_ne_bot c' q)).symm
      _ = ((c.kappa (q + ω)).toReal : EReal) := congrArg (fun x : ℝ => (x : EReal)) hreal
      _ = c.kappa (q + ω) := EReal.coe_toReal hk (kappa_ne_bot c (q + ω))

end GrowthFragmentationMartingales.N2Shift
