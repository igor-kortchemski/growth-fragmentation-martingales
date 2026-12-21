/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.SpineSegments
public import GrowthFragmentationMartingales.Proofs.T42.SegmentTransition

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open BGW.Probability

namespace GrowthFragmentationMartingales.N21

open N13 (SpinePoint ZeroDriver markedSwitchLaw spineTail daughterMarkProbability)

/-- Conditional on the first physical segment of the canonical spine,
the residual spine input has the fresh input law. The first segment has
the same transition as in the tilted driving rows. -/
theorem lintegral_spineSegment_transition_restart
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
    {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} {Q : Measure ZeroDriver}
    {α x w r : ℝ} (hx : 0 < x) (hw : 0 < w) (hroot : c.kappa w = 0)
    (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) (hr : 0 < r)
    (hstrip : ∀ q ∈ Icc 0 r, c.Psi (q + w) ≠ ⊤) (hξ : IsDriver c ξ ζ μ) {hexp}
    (hη : IsDriver (N13.esscherCharacteristics c w hw (hroot.symm ▸ EReal.zero_ne_top) hexp)
      (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    {F : TagSegment × SpinePoint → ℝ≥0∞} (hF : Measurable F) :
    let rate := -(c.Psi w).toReal
    let J := daughterMarkProbability c w ⟨hw.le, hroot⟩ hneg
    let M := Q.prod (markedSwitchLaw J)
    (∫⁻ p, F (spineFirstSegment rate α x p, spineTail rate p) ∂M) =
      ∫⁻ s, ∫⁻ p, F (s, p) ∂M ∂segmentTransition hξ α ⟨hw.le, hroot⟩ hneg x := by
  let := hη.isProbabilityMeasure
  let hw' : c.IsRoot w := ⟨hw.le, hroot⟩
  let rate := -(c.Psi w).toReal
  let J := daughterMarkProbability c w hw' hneg
  let M := Q.prod (markedSwitchLaw J)
  let G (s : TagSegment) := ∫⁻ p, F (s, p) ∂M
  have hG : Measurable G := hF.lintegral_prod_right'
  have hrate : 0 < rate := neg_pos.mpr (N5.root_psi_toReal_neg hw' hneg)
  change (∫⁻ p, F (spineFirstSegment rate α x p, spineTail rate p) ∂M) =
    ∫⁻ s, G s ∂segmentTransition hξ α hw' hneg x
  rw [lintegral_spineFirstSegment_restart hrate hx J hη hF, lintegral_segmentTransition hξ α x hw' hneg hG,
    lintegral_daughterSelection_segment_eq_esscher hx hw hroot hneg hr hstrip hξ hη hG]
  let m := N13.daughterLevy c w univ
  have hm : m = ENNReal.ofReal rate := N13.daughterLevy_rate hw'
  obtain ⟨hpos, hlt⟩ := N13.daughterLevy_rate_pos_lt_top hw' hneg
  have hJ : (J : Measure ℝ) = m⁻¹ • N13.daughterLevy c w := rfl
  change (∫⁻ s, ∫⁻ f, ∫⁻ z, G (clockSegment α x s f.1 z) ∂(J : Measure ℝ) ∂Q
    ∂N13.switchTimeLaw (-rate)) = _
  rw [N13.switchTimeLaw,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  apply lintegral_congr
  intro s
  change (ENNReal.ofReal (-(-rate)) * ENNReal.ofReal (Real.exp (s * -rate))) *
      (∫⁻ f, ∫⁻ z, G (clockSegment α x s f.1 z) ∂(J : Measure ℝ) ∂Q) = _
  rw [neg_neg, ← hm, hJ]
  simp only [lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hpos.ne'), mul_comm m,
    mul_assoc, ← mul_assoc m, ENNReal.mul_inv_cancel hpos.ne' hlt.ne, one_mul]
  simp only [rate, neg_neg, clockSegment]

end GrowthFragmentationMartingales.N21
