/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.OriginalSwitchLaw
public import GrowthFragmentationMartingales.Proofs.T42.WeightedCuts

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N21

open N6

/-- Select the original rows and assemble the three tree components for a
specific cut of a given mother. -/
@[expose] noncomputable def originalSwitchTrees {x : ℝ} (α : ℝ) (hx : 0 < x)
    (D₀ : DrivingArray) (i : JumpCutIndex) (d : KilledDriver) (D : ℕ → DrivingArray) :
    DrivingArray × DrivingArray × (ℕ → DrivingArray) :=
  let H := jumpCutHistory i d.1
  let R := jumpRestart i d
  switchTrees R (selectSwitchRows D₀ (switchAge α x H) (switchPrefix α hx H).1
    (motherPath α (switchMass x H) R) (negJumpTime (motherPath α x d)) D)

theorem measurable_originalSwitchTrees {x : ℝ} (α : ℝ) (hx : 0 < x)
    (D₀ : DrivingArray) (i : JumpCutIndex) :
    Measurable (fun p : KilledDriver × (ℕ → DrivingArray) => originalSwitchTrees α hx D₀ i p.1 p.2) := by
  let H (d : KilledDriver) := jumpCutHistory i d.1
  let R (d : KilledDriver) := jumpRestart i d
  have hH : Measurable H := (measurable_jumpCutHistory i).comp measurable_fst
  have hR : Measurable R := measurable_jumpRestart i
  have hs := (measurable_switchAge α x).comp hH
  have hb (j : ℕ) := (measurable_rankedNegJump_dloc j).1.comp ((measurable_switchPrefix α hx).comp hH)
  have ha (j : ℕ) := (measurable_ranked_cellProcess ((measurable_switchMass x).comp hH)
    hR.fst hR.snd α j).1
  have ht (j : ℕ) := (measurable_ranked_cellProcess (x := fun _ => x) measurable_const
    measurable_fst measurable_snd α j).1
  exact measurable_switchTrees.comp ((hR.comp measurable_fst).prodMk
    (measurable_selectSwitchRows D₀ hs hb ha ht))

/-- The product identity summed over the first cut representatives with the
daughter birth weight. The set of ordinary daughters is in prefix ranks. -/
theorem tsum_lintegral_weightedSwitchPopulationProduct {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (D₀ : DrivingArray)
    {α x q : ℝ} (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (e : ℕ → JumpCutIndex) (J : Finset ℕ)
    {T : (ℝ≥0 × DLoc) × DrivingArray → ℝ≥0∞} (hT : Measurable T)
    {A : (ℝ≥0 → Measure ℝ) → ℝ≥0∞} (hA : Measurable A)
    {B : ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞} (hB : ∀ j, Measurable (B j)) :
    let d (w : Ω) : KilledDriver := drivingArray hξ w []
    let D (w : Ω) (j : ℕ) (u : Ulam) := drivingArray hξ w (u ++ [j])
    let U (n : ℕ) := {w | firstLiveJump e n (d w)}
    let H (n : ℕ) (w : Ω) := jumpCutHistory (e n) (d w).1
    let T' (p : (ℝ≥0 × DLoc) × DrivingArray) := switchBirthWeight α q hx p.1 * T p
    let M := μ.map (drivingArray hξ)
    (∑' n, ∫⁻ w in U n, switchPopulationTest α hx J T' A B
      (H n w, originalSwitchTrees α hx D₀ (e n) (d w) (D w)) ∂μ) =
      ∑' n, ∫⁻ H, (open Classical in
        if ∃ k, negJumpTime (switchPrefix α hx H).1 k = (switchAge α x H : ℝ≥0∞) then
          ((∫⁻ D, T' (H, D) ∂M) * arrayPopMean α M A (switchMass x H)) *
            ∏ j ∈ J,
              if negJumpTime (switchPrefix α hx H).1 j < (switchAge α x H : ℝ≥0∞) then
                arrayPopMean α M (B j) (negJumpSize (switchPrefix α hx H).1 j) else B j 0
        else 0) ∂(μ.restrict (U n)).map (H n) := by
  dsimp only
  apply tsum_congr
  intro n
  exact lintegral_originalSwitchPopulationProduct hξ D₀ hx hq hneg e n J
    (((measurable_switchBirthWeight α q hx).comp measurable_fst).mul hT) hA hB

end GrowthFragmentationMartingales.N21
