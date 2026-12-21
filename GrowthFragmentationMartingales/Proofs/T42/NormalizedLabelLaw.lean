/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.SwitchKernel
public import GrowthFragmentationMartingales.Proofs.T42.WeightedLabelLaw

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

open N6

theorem measurable_labelSwitchMean {x : ℝ} (α : ℝ) (hx : 0 < x)
    (M : Measure DrivingArray) [IsProbabilityMeasure M] (S : Finset ℕ)
    {T : SwitchHistory × DrivingArray → ℝ≥0∞} (hT : Measurable T)
    {B : ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞} (hB : ∀ j, Measurable (B j)) :
    Measurable (labelSwitchMean α hx M S T B) := by
  have he : labelSwitchMean α hx M S T B = fun H =>
      ∫⁻ D, labelSwitchTest α hx S T B (H, D)
        ∂(M.prod (M.prod (Measure.infinitePi fun _ : ℕ => M))) :=
    funext fun H => (lintegral_labelSwitchTest α hx M S hT hB H).symm
  rw [he]
  exact (measurable_labelSwitchTest α hx S hT hB).lintegral_prod_right'

theorem labelSwitchMean_mul_history {x : ℝ} (α : ℝ) (hx : 0 < x)
    (M : Measure DrivingArray) (S : Finset ℕ) {T : SwitchHistory × DrivingArray → ℝ≥0∞}
    (hT : Measurable T) (B : ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞)
    (g : SwitchHistory → ℝ≥0∞) (H : SwitchHistory) :
    labelSwitchMean α hx M S (fun p => g p.1 * T p) B H =
      g H * labelSwitchMean α hx M S T B H := by
  have hm : Measurable (fun D => T (H, D)) := hT.comp (measurable_const.prodMk measurable_id)
  simp only [labelSwitchMean, lintegral_const_mul _ hm]
  split_ifs <;> simp [mul_assoc]

/-- At the root, divide the birth-weighted test by the root mass to the
power of the root exponent. The resulting P7 factorization uses the
probability transition on stopped histories. -/
theorem lintegral_normalizedRootRankLabelTest {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (D₀ : DrivingArray)
    (x : PositiveMass) {α q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (e : ℕ → JumpCutIndex) (he : Function.Surjective e) (S : Finset ℕ)
    {T : TagSegment × DrivingArray → ℝ≥0∞} (hT : Measurable T)
    {B : ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞} (hB : ∀ j, Measurable (B j)) :
    let Y := drivingArray hξ
    let M := μ.map Y
    let T₀ (p : SwitchHistory × DrivingArray) := T (switchBirthSegment α x.2 p.1, p.2)
    (ENNReal.ofReal (x.1 ^ q))⁻¹ *
      (∫⁻ w, ∑' j, N20.daughterBirthWeight α q x.1 (Y w []) j *
        rootRankLabelTest α x.1 S T B (Y w) j ∂μ) =
      ∫⁻ H, labelSwitchMean α x.2 M S T₀ B H ∂switchHistoryKernel (hξ.isDriver []) e α q x := by
  let := (hξ.isDriver []).isProbabilityMeasure
  let M := μ.map (drivingArray hξ)
  let : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (μ.map _))
  let T₀ (p : SwitchHistory × DrivingArray) := T (switchBirthSegment α x.2 p.1, p.2)
  have hT₀ : Measurable T₀ := hT.comp
    (((measurable_switchBirthSegment α x.2).comp measurable_fst).prodMk measurable_snd)
  have hm := measurable_labelSwitchMean α x.2 M S hT₀ hB
  have hd : Measurable (fun H => (ENNReal.ofReal (x.1 ^ q))⁻¹ * switchBirthWeight α q x.2 H) :=
    measurable_const.mul (measurable_switchBirthWeight α q x.2)
  dsimp only
  rw [lintegral_rootRankLabelTest hξ D₀ x.2 hq hneg e he S hT hB, switchHistoryKernel_apply,
    lintegral_withDensity_eq_lintegral_mul _ hd hm, cutHistoryMeasure, lintegral_sum_measure,
    ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  let H (w : Ω) := jumpCutHistory (e n) (drivingArray hξ w []).1
  let ν := (μ.restrict {w | firstLiveJump e n (drivingArray hξ w [])}).map H
  let K (H : SwitchHistory) := labelSwitchMean α x.2 M S T₀ B H
  let W := switchBirthWeight α q x.2
  let z := (ENNReal.ofReal (x.1 ^ q))⁻¹
  change z * (∫⁻ H, labelSwitchMean α x.2 M S (fun p => W p.1 * T₀ p) B H ∂ν) =
    ∫⁻ H, (z * W H) * K H ∂ν
  have heq (H : SwitchHistory) : labelSwitchMean α x.2 M S (fun p => W p.1 * T₀ p) B H =
      W H * K H := labelSwitchMean_mul_history α x.2 M S hT₀ B W H
  rw [lintegral_congr heq]
  have hWK : Measurable (fun H => W H * K H) := (measurable_switchBirthWeight α q x.2).mul hm
  have he' : (∫⁻ H, z * (W H * K H) ∂ν) = z * ∫⁻ H, W H * K H ∂ν := lintegral_const_mul z hWK
  rw [← he']
  simp only [mul_assoc]

end GrowthFragmentationMartingales.N21
