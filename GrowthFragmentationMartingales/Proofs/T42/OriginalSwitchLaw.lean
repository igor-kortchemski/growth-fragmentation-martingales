/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.SwitchReadback

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N21

open N6

/-- An observation of the original root and daughter rows on the first live
jump event can use a separate independent array of ordinary daughter trees. -/
theorem lintegral_rootRows_firstLiveJump {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (e : ℕ → JumpCutIndex) (n : ℕ)
    {F : KilledDriver × (ℕ → DrivingArray) → ℝ≥0∞} (hF : Measurable F) :
    let d (w : Ω) : KilledDriver := drivingArray hξ w []
    let D (w : Ω) (j : ℕ) (u : Ulam) := drivingArray hξ w (u ++ [j])
    let U := {w | firstLiveJump e n (d w)}
    let M := μ.map (drivingArray hξ)
    (∫⁻ w in U, F (d w, D w) ∂μ) =
      ∫⁻ p, F (d p.1, p.2) ∂((μ.restrict U).prod (Measure.infinitePi fun _ : ℕ => M)) := by
  let := (hξ.isDriver []).isProbabilityMeasure
  let d (w : Ω) : KilledDriver := drivingArray hξ w []
  let D (w : Ω) (j : ℕ) (u : Ulam) := drivingArray hξ w (u ++ [j])
  let W (w : Ω) := (d w, D w)
  let A := {d | firstLiveJump e n d}
  let U := d ⁻¹' A
  let M := μ.map (drivingArray hξ)
  let V : Measure (ℕ → DrivingArray) := Measure.infinitePi fun _ => M
  have hd : Measurable d := (measurable_pi_apply []).comp (measurable_drivingArray hξ)
  have hD : Measurable D := measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun u =>
    (measurable_pi_apply (u ++ [j])).comp (measurable_drivingArray hξ)
  have hW : Measurable W := hd.prodMk hD
  have hA : MeasurableSet A := measurableSet_firstLiveJump e n
  have hWmap : μ.map W = (μ.map d).prod V := map_root_daughterArrays hξ
  have hleft : (μ.restrict U).map W = ((μ.map d).restrict A).prod V := by
    have hu : W ⁻¹' (A ×ˢ (univ : Set (ℕ → DrivingArray))) = U := by
      ext w
      simp [W, U]
    rw [← hu, ← Measure.restrict_map hW (hA.prod MeasurableSet.univ), hWmap,
      ← Measure.restrict_prod_eq_prod_univ]
  have hright : ((μ.restrict U).prod V).map (Prod.map d id) = ((μ.map d).restrict A).prod V := by
    rw [← Measure.map_prod_map _ _ hd measurable_id, Measure.map_id, Measure.restrict_map hd hA]
  change (∫⁻ w, F (W w) ∂μ.restrict U) =
    ∫⁻ p, F (Prod.map d id p) ∂((μ.restrict U).prod V)
  rw [← lintegral_map hF hW, ← lintegral_map hF (hd.prodMap measurable_id), hleft, hright]

/-- Joint finite-product identity on the original tree at a live enumerated
switch, with an arbitrary test of the history and its tagged daughter row. -/
theorem lintegral_originalSwitchPopulationProduct {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (D₀ : DrivingArray)
    {α x q : ℝ} (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (e : ℕ → JumpCutIndex) (n : ℕ) (J : Finset ℕ)
    {T : (ℝ≥0 × DLoc) × DrivingArray → ℝ≥0∞} (hT : Measurable T)
    {A : (ℝ≥0 → Measure ℝ) → ℝ≥0∞} (hA : Measurable A)
    {B : ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞} (hB : ∀ j, Measurable (B j)) :
    let d (w : Ω) : KilledDriver := drivingArray hξ w []
    let D (w : Ω) (j : ℕ) (u : Ulam) := drivingArray hξ w (u ++ [j])
    let U := {w | firstLiveJump e n (d w)}
    let H (w : Ω) := jumpCutHistory (e n) (d w).1
    let R (w : Ω) := jumpRestart (e n) (d w)
    let s (w : Ω) := switchAge α x (H w)
    let before (w : Ω) := (switchPrefix α hx (H w)).1
    let after (w : Ω) := motherPath α (switchMass x (H w)) (R w)
    let time (w : Ω) := negJumpTime (motherPath α x (d w))
    let M := μ.map (drivingArray hξ)
    (∫⁻ w in U, switchPopulationTest α hx J T A B (H w, switchTrees (R w)
        (selectSwitchRows D₀ (s w) (before w) (after w) (time w) (D w))) ∂μ) =
    ∫⁻ H, (open Classical in
      if ∃ k, negJumpTime (switchPrefix α hx H).1 k = (switchAge α x H : ℝ≥0∞) then
        ((∫⁻ D, T (H, D) ∂M) * arrayPopMean α M A (switchMass x H)) *
          ∏ j ∈ J,
            if negJumpTime (switchPrefix α hx H).1 j < (switchAge α x H : ℝ≥0∞) then
              arrayPopMean α M (B j) (negJumpSize (switchPrefix α hx H).1 j) else B j 0
      else 0) ∂(μ.restrict U).map H := by
  let H (d : KilledDriver) := jumpCutHistory (e n) d.1
  let R (d : KilledDriver) := jumpRestart (e n) d
  let F (p : KilledDriver × (ℕ → DrivingArray)) :=
    switchPopulationTest α hx J T A B (H p.1, switchTrees (R p.1)
      (selectSwitchRows D₀ (switchAge α x (H p.1)) (switchPrefix α hx (H p.1)).1
        (motherPath α (switchMass x (H p.1)) (R p.1)) (negJumpTime (motherPath α x p.1)) p.2))
  have hH : Measurable H := (measurable_jumpCutHistory (e n)).comp measurable_fst
  have hR : Measurable R := measurable_jumpRestart (e n)
  have hs := (measurable_switchAge α x).comp hH
  have hb (j : ℕ) := (measurable_rankedNegJump_dloc j).1.comp ((measurable_switchPrefix α hx).comp hH)
  have ha (j : ℕ) := (measurable_ranked_cellProcess ((measurable_switchMass x).comp hH)
    hR.fst hR.snd α j).1
  have ht (j : ℕ) := (measurable_ranked_cellProcess (x := fun _ => x) measurable_const
    measurable_fst measurable_snd α j).1
  have hsel := measurable_selectSwitchRows D₀ hs hb ha ht
  have hF : Measurable F := (measurable_switchPopulationTest α hx J hT hA hB).comp
    ((hH.comp measurable_fst).prodMk
      (measurable_switchTrees.comp ((hR.comp measurable_fst).prodMk hsel)))
  exact (lintegral_rootRows_firstLiveJump hξ e n hF).trans
    (lintegral_liveSwitchPopulationProduct hξ D₀ hx hq hneg e n J hT hA hB)

end GrowthFragmentationMartingales.N21
