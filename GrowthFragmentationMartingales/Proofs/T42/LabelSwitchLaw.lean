/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.LabelSwitchTest
public import GrowthFragmentationMartingales.Proofs.T42.WeightedPopulation

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N21

open N6

/-- Conditional expectation of the label-indexed test under the independent
fresh driving arrays at fixed stopped history. -/
@[expose] noncomputable def labelSwitchMean {x : ℝ} (α : ℝ) (hx : 0 < x)
    (M : Measure DrivingArray) (S : Finset ℕ)
    (T : (ℝ≥0 × DLoc) × DrivingArray → ℝ≥0∞)
    (B : ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞) (H : ℝ≥0 × DLoc) : ℝ≥0∞ :=
  let f := (switchPrefix α hx H).1
  let s := switchAge α x H
  open Classical in
  if ∃ k, negJumpTime f k = (s : ℝ≥0∞) then
    (∫⁻ D, T (H, D) ∂M) *
      ∏ j ∈ S, if prefixSideIndex s f j = 0 then B j 0 else
        arrayPopMean α M (B j) (prefixLabelJumpSize s f j)
  else 0

/-- On one live enumerated cut, a test of the history and the tagged
subtree factors from the P7 side tests. -/
theorem lintegral_originalLabelSwitchTest {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (D₀ : DrivingArray)
    {α x q : ℝ} (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (e : ℕ → JumpCutIndex) (n : ℕ) (S : Finset ℕ)
    {T : (ℝ≥0 × DLoc) × DrivingArray → ℝ≥0∞} (hT : Measurable T)
    {B : ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞} (hB : ∀ j, Measurable (B j)) :
    let d (w : Ω) : KilledDriver := drivingArray hξ w []
    let D (w : Ω) (j : ℕ) (u : Ulam) := drivingArray hξ w (u ++ [j])
    let U := {w | firstLiveJump e n (d w)}
    let H (w : Ω) := jumpCutHistory (e n) (d w).1
    let M := μ.map (drivingArray hξ)
    (∫⁻ w in U, labelSwitchTest α hx S T B
      (H w, originalSwitchTrees α hx D₀ (e n) (d w) (D w)) ∂μ) =
      ∫⁻ H, labelSwitchMean α hx M S T B H ∂(μ.restrict U).map H := by
  let := (hξ.isDriver []).isProbabilityMeasure
  let M := μ.map (drivingArray hξ)
  let : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (μ.map _))
  let H (d : KilledDriver) := jumpCutHistory (e n) d.1
  let F (p : KilledDriver × (ℕ → DrivingArray)) :=
    labelSwitchTest α hx S T B (H p.1, originalSwitchTrees α hx D₀ (e n) p.1 p.2)
  have hH : Measurable H := (measurable_jumpCutHistory (e n)).comp measurable_fst
  have ht := measurable_labelSwitchTest α hx S hT hB
  have hF : Measurable F := ht.comp ((hH.comp measurable_fst).prodMk
    (measurable_originalSwitchTrees α hx D₀ (e n)))
  refine (lintegral_rootRows_firstLiveJump hξ e n hF).trans ?_
  refine (lintegral_liveSwitchTrees hξ D₀ hx hq hneg e n ht
    (fun H R _ _ h => labelSwitchTest_congr α hx S T B H R h)).trans ?_
  rw [lintegral_prod _ ht.aemeasurable]
  exact lintegral_congr (lintegral_labelSwitchTest α hx M S hT hB)

/-- Sum the label-indexed conditional product at first live cuts with the
daughter birth weight. -/
theorem tsum_lintegral_weightedLabelSwitchTest {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (D₀ : DrivingArray)
    {α x q : ℝ} (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (e : ℕ → JumpCutIndex) (S : Finset ℕ)
    {T : (ℝ≥0 × DLoc) × DrivingArray → ℝ≥0∞} (hT : Measurable T)
    {B : ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞} (hB : ∀ j, Measurable (B j)) :
    let d (w : Ω) : KilledDriver := drivingArray hξ w []
    let D (w : Ω) (j : ℕ) (u : Ulam) := drivingArray hξ w (u ++ [j])
    let U (n : ℕ) := {w | firstLiveJump e n (d w)}
    let H (n : ℕ) (w : Ω) := jumpCutHistory (e n) (d w).1
    let M := μ.map (drivingArray hξ)
    let T' (p : (ℝ≥0 × DLoc) × DrivingArray) := switchBirthWeight α q hx p.1 * T p
    (∑' n, ∫⁻ w in U n, labelSwitchTest α hx S T' B
      (H n w, originalSwitchTrees α hx D₀ (e n) (d w) (D w)) ∂μ) =
      ∑' n, ∫⁻ H, labelSwitchMean α hx M S T' B H ∂(μ.restrict (U n)).map (H n) := by
  dsimp only
  exact tsum_congr fun n => lintegral_originalLabelSwitchTest hξ D₀ hx hq hneg e n S
    (((measurable_switchBirthWeight α q hx).comp measurable_fst).mul hT) hB

end GrowthFragmentationMartingales.N21
