/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T33.BirthClock
public import GrowthFragmentationMartingales.Proofs.T33.BirthRank
public import GrowthFragmentationMartingales.Proofs.T33.BirthSegment
public import GrowthFragmentationMartingales.Proofs.T33.Reduction

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal
open BGW.Skorokhod BGW.Probability
open PlanarMapsGrowthFragmentations.Xi (jumpTimes signedJump)

namespace GrowthFragmentationMartingales.N13

open N2Shift N5
open N4 (preJumpPath)

/-- The normalized `w`-power-weighted measure of physical daughter births is the
first-switch law given by the Esscher driver and the daughter marks. -/
theorem lintegral_physicalBirth_eq_esscher {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} {c : Characteristics}
    {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} {η : Ω' → Path} {ζ' : Ω' → ℝ≥0∞}
    {w r α x : ℝ} (hw : 0 < w) (hroot : c.kappa w = 0)
    (hneg : c.levy (Iio 0) ≠ 0) (hx : 0 < x)
    (hr : 0 < r) (hstrip : ∀ q ∈ Icc 0 r, c.Psi (q + w) ≠ ⊤)
    (hξ : IsDriver c ξ ζ μ) {hexp}
    (hη : IsDriver (esscherCharacteristics c w hw (hroot.symm ▸ EReal.zero_ne_top) hexp) η ζ' ν)
    {F : ℝ≥0 × ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ v, ∑' j : ℕ,
      if negJumpTime (cellProcess α x (ξ v) (ζ v)) j ≠ ⊤ then
        relativePower x w (negJumpSize (cellProcess α x (ξ v) (ζ v)) j) *
          F ((negJumpTime (cellProcess α x (ξ v) (ζ v)) j).toNNReal,
            negJumpSize (cellProcess α x (ξ v) (ζ v)) j) else 0 ∂μ) =
      ∫⁻ s in Ioi (0 : ℝ≥0), ENNReal.ofReal (Real.exp (s * (c.Psi w).toReal)) *
        (∫⁻ v, ∫⁻ z, F (eventTime α x (η v) s, x * Real.exp (η v s + z))
          ∂daughterLevy c w ∂ν) ∂lebNN := by
  let hfin : c.kappa w ≠ ⊤ := hroot.symm ▸ EReal.zero_ne_top
  obtain ⟨B, hB, hB_eq⟩ := exists_measurable_eventTime_history α x
  let H (p : (ℝ≥0 × Path) × ℝ) :=
    F (B p.1, x * Real.exp (historyLeftValue p.1 + p.2))
  have hH : Measurable H :=
    hF.comp ((hB.comp measurable_fst).prodMk
      (((measurable_historyLeftValue.comp measurable_fst).add measurable_snd).exp.const_mul x))
  have hQ : ∀ᵐ v ∂μ, jumpPowerSum (cellProcess α x (ξ v) (ζ v)) w ⊤ ≠ ⊤ := by
    have hm : Measurable (fun v => driverJumpPowerSum w (ξ v) (ζ v) ⊤) :=
      (measurable_driverJumpPowerSum w ⊤).comp
        (hξ.measurable_lifetime.prodMk (N4.measurable_driverPath hξ))
    have hmean := lintegral_driverJumpPowerSum_top hξ ⟨hw.le, hroot⟩ hneg
    filter_upwards [ae_lt_top hm (by rw [hmean]; exact ENNReal.one_ne_top)] with v hv
    rw [jumpPowerSum_top_eq_driver (hξ.cadlag v) hx]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv.ne
  calc
    _ = birthBiasedSegmentIntegral μ ξ ζ w H := by
      unfold birthBiasedSegmentIntegral
      apply lintegral_congr_ae
      filter_upwards [hQ] with v hv
      rw [tsum_daughters_eq_driver (hξ.cadlag v) hx hw.le hv
        (fun s z => relativePower x w z * F (s, z))]
      apply tsum_congr
      intro s
      by_cases hs : (s.1 : ℝ≥0∞) < ζ v ∧ signedJump (ξ v) s.1 < 0
      · simp only [hs, H, historyLeftValue_eq (hξ.cadlag v) s.2.1]
        have htime := hB_eq (N4.driverPath hξ v) s.1
        change B (s.1, preJumpPath (ξ v) s.1) = eventTime α x (ξ v) s.1 at htime
        rw [htime, Real.exp_add, exp_jumpMap hs.2, ← mul_assoc]
        have he : x * Real.exp (Function.leftLim (ξ v) s.1) *
            (1 - Real.exp (signedJump (ξ v) s.1)) / x =
            Real.exp (Function.leftLim (ξ v) s.1) * (1 - Real.exp (signedJump (ξ v) s.1)) := by
          field_simp [hx.ne']
        rw [relativePower, he]
      · simp [hs]
    _ = _ := by
      rw [birthBiasedSegmentIntegral_eq_esscher hw hfin hr hstrip hξ hη hH]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := lebNN) measurableSet_Ioi] with s hs
      congr 1
      apply lintegral_congr_ae
      filter_upwards [N4.ae_signedJump_eq_zero hη s] with v hv
      have hv' : Function.leftLim (η v) s = η v s := (sub_eq_zero.mp hv).symm
      have htime := hB_eq (N4.driverPath hη v) s
      change B (s, preJumpPath (η v) s) = eventTime α x (η v) s at htime
      simp only [H, htime, historyLeftValue_eq (hη.cadlag v) hs, hv']

end GrowthFragmentationMartingales.N13
