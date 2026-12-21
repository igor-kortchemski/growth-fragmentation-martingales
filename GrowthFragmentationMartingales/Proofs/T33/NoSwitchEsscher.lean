/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T33.NoSwitch

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Probability

namespace GrowthFragmentationMartingales.N13

open N5 N2Shift
open N4 (preJumpPath)

/-- The power-biased mother observation agrees with the Esscher observation restricted to
times before the first switch. The time density is the exponential of rate
`-(c.Psi w).toReal` after the daughter mark is integrated out. -/
theorem lintegral_live_relativePower_eq_esscher {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} {c : Characteristics}
    {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} {η : Ω' → Path} {ζ' : Ω' → ℝ≥0∞}
    {w r α x : ℝ} (hw : 0 < w) (hroot : c.kappa w = 0)
    (hneg : c.levy (Iio 0) ≠ 0) (hx : 0 < x)
    (hr : 0 < r) (hstrip : ∀ q ∈ Icc 0 r, c.Psi (q + w) ≠ ⊤)
    (hξ : IsDriver c ξ ζ μ) {hexp}
    (hη : IsDriver (esscherCharacteristics c w hw (hroot.symm ▸ EReal.zero_ne_top) hexp) η ζ' ν)
    (t : ℝ≥0) {F : ℝ → ℝ≥0∞} (hF : Measurable F) (hF1 : ∀ y, F y ≤ 1) :
    (∫⁻ v, if 0 < cellProcess α x (ξ v) (ζ v) t then
      relativePower x w (cellProcess α x (ξ v) (ζ v) t) * F (cellProcess α x (ξ v) (ζ v) t)
      else 0 ∂μ) =
      ∫⁻ s in Ioi (0 : ℝ≥0), ENNReal.ofReal (Real.exp (s * (c.Psi w).toReal)) *
        (∫⁻ v, if t < eventTime α x (η v) s then
          F (cellProcess α x (η v) ⊤ t) * daughterLevy c w univ else 0 ∂ν) ∂lebNN := by
  let hfin : c.kappa w ≠ ⊤ := hroot.symm ▸ EReal.zero_ne_top
  obtain ⟨B, hB, hB_eq⟩ := exists_measurable_eventTime_history α x
  obtain ⟨P, hP, hP_eq⟩ := exists_measurable_cellProcess_history (α := α) hx t
  let H (p : (ℝ≥0 × Path) × ℝ) := if t < B p.1 then F (P p.1) else 0
  have hH : Measurable H := (hF.comp (hP.comp measurable_fst)).ite
    (measurableSet_lt measurable_const (hB.comp measurable_fst)) measurable_const
  rw [lintegral_live_relativePower_eq_futureJumps hξ ⟨hw.le, hroot⟩ hneg hx t hF hF1]
  calc
    _ = birthBiasedSegmentIntegral μ ξ ζ w H := by
      unfold birthBiasedSegmentIntegral
      apply lintegral_congr
      intro v
      apply tsum_congr
      intro s
      have hB' := hB_eq (N4.driverPath hξ v) s.1
      change B (s.1, preJumpPath (ξ v) s.1) = eventTime α x (ξ v) s.1 at hB'
      by_cases hs : (s.1 : ℝ≥0∞) < ζ v
      · by_cases hb : t < eventTime α x (ξ v) s.1
        · have he := hP_eq (N4.driverPath hξ v) s.1 (ζ v) hs hb
          change P (s.1, preJumpPath (ξ v) s.1) = cellProcess α x (ξ v) (ζ v) t at he
          simp [H, hs, hb, hB', he]
        · simp [H, hs, hb, hB']
      · simp [hs]
    _ = _ := by
      rw [birthBiasedSegmentIntegral_eq_esscher hw hfin hr hstrip hξ hη hH]
      apply lintegral_congr
      intro s
      congr 1
      apply lintegral_congr
      intro v
      have hB' := hB_eq (N4.driverPath hη v) s
      change B (s, preJumpPath (η v) s) = eventTime α x (η v) s at hB'
      by_cases hb : t < eventTime α x (η v) s
      · have he := hP_eq (N4.driverPath hη v) s ⊤ ENNReal.coe_lt_top hb
        change P (s, preJumpPath (η v) s) = cellProcess α x (η v) ⊤ t at he
        simp [H, hB', hb, he, lintegral_const]
      · simp [H, hB', hb]

end GrowthFragmentationMartingales.N13
