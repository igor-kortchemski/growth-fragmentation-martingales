/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.LiveSwitchLaw
public import GrowthFragmentationMartingales.Proofs.T42.FreshSwitchRows

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N21

open N6

/-- Assemble the relinquished mother subtree from the centered driver and the
late daughter rows, while retaining the tagged and early subtrees. -/
@[expose] def switchTrees (R : KilledDriver) (D : SwitchSlot → DrivingArray) :
    DrivingArray × DrivingArray × (ℕ → DrivingArray) :=
  (assembleDrivers R (fun j => D (.late j)), D .tagged, fun j => D (.early j))

theorem measurable_switchTrees : Measurable (fun p : KilledDriver × (SwitchSlot → DrivingArray) =>
    switchTrees p.1 p.2) :=
  (measurable_assembleDrivers.comp (measurable_fst.prodMk
      (measurable_pi_iff.mpr fun j => (measurable_pi_apply (SwitchSlot.late j)).comp measurable_snd))).prodMk
    (((measurable_pi_apply SwitchSlot.tagged).comp measurable_snd).prodMk
      (measurable_pi_iff.mpr fun j => (measurable_pi_apply (SwitchSlot.early j)).comp measurable_snd))

/-- Joint one-step factorization for the retained tagged subtree, the
relinquished mother subtree, and the earlier daughters. Every subtree on
the right is sampled from the ordinary driving-array law. -/
theorem lintegral_liveSwitchTrees {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (D₀ : DrivingArray)
    {α x q : ℝ} (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (e : ℕ → JumpCutIndex) (n : ℕ)
    {F : (ℝ≥0 × DLoc) × (DrivingArray × DrivingArray × (ℕ → DrivingArray)) → ℝ≥0∞}
    (hF : Measurable F)
    (hrows : ∀ (H : ℝ≥0 × DLoc) (R : KilledDriver) (D D' : SwitchSlot → DrivingArray),
      (∀ k, switchActive (switchAge α x H) (switchPrefix α hx H).1
        (motherPath α (switchMass x H) R) k → D k = D' k) →
        F (H, switchTrees R D) = F (H, switchTrees R D')) :
    let d (w : Ω) : KilledDriver := drivingArray hξ w []
    let U := {w | firstLiveJump e n (d w)}
    let H (w : Ω) := jumpCutHistory (e n) (d w).1
    let R (w : Ω) := jumpRestart (e n) (d w)
    let s (w : Ω) := switchAge α x (H w)
    let before (w : Ω) := (switchPrefix α hx (H w)).1
    let after (w : Ω) := motherPath α (switchMass x (H w)) (R w)
    let time (w : Ω) := negJumpTime (motherPath α x (d w))
    let M := μ.map (drivingArray hξ)
    (∫⁻ p, F (H p.1, switchTrees (R p.1)
        (selectSwitchRows D₀ (s p.1) (before p.1) (after p.1) (time p.1) p.2))
      ∂((μ.restrict U).prod (Measure.infinitePi fun _ : ℕ => M))) =
    ∫⁻ p, F p ∂(((μ.restrict U).map H).prod (M.prod (M.prod (Measure.infinitePi fun _ : ℕ => M)))) := by
  let := (hξ.isDriver []).isProbabilityMeasure
  let d (w : Ω) : KilledDriver := drivingArray hξ w []
  let U := {w | firstLiveJump e n (d w)}
  let H (w : Ω) := jumpCutHistory (e n) (d w).1
  let M := μ.map (drivingArray hξ)
  let : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (μ.map _))
  let Q : Measure KilledDriver := μ.map d
  let V : Measure (SwitchSlot → DrivingArray) := Measure.infinitePi fun _ => M
  let L : Measure (ℝ≥0 × DLoc) := (μ.restrict U).map H
  let G (p : ((ℝ≥0 × DLoc) × KilledDriver) × (SwitchSlot → DrivingArray)) :=
    F (p.1.1, switchTrees p.1.2 p.2)
  have hG : Measurable G := hF.comp (measurable_fst.fst.prodMk
    (measurable_switchTrees.comp (measurable_fst.snd.prodMk measurable_snd)))
  have ht := lintegral_liveSwitchFactorization (hξ.isDriver []) M D₀ hx hq hneg e n (F := G)
    hG hrows
  refine ht.trans ?_
  change (∫⁻ p, G p ∂((L.prod Q).prod V)) = _
  let a : (((ℝ≥0 × DLoc) × KilledDriver) × (SwitchSlot → DrivingArray)) ≃ᵐ
      ((ℝ≥0 × DLoc) × (KilledDriver × (SwitchSlot → DrivingArray))) :=
    MeasurableEquiv.prodAssoc
  have ha : (∫⁻ p, G p ∂((L.prod Q).prod V)) =
      ∫⁻ p, G (a.symm p) ∂(L.prod (Q.prod V)) := by
    have hl : ((L.prod Q).prod V).map a = L.prod (Q.prod V) := Measure.prodAssoc_prod
    rw [← hl]
    have hm := lintegral_map (μ := (L.prod Q).prod V) (hG.comp a.symm.measurable) a.measurable
    simpa only [Function.comp_apply, a.symm_apply_apply] using hm.symm
  rw [ha]
  let f (p : (ℝ≥0 × DLoc) × (KilledDriver × (SwitchSlot → DrivingArray))) :=
    (p.1, switchTrees p.2.1 p.2.2)
  have hf : Measurable f := measurable_fst.prodMk (measurable_switchTrees.comp measurable_snd)
  change (∫⁻ p, F (f p) ∂(L.prod (Q.prod V))) = _
  rw [← lintegral_map hF hf]
  change (∫⁻ p, F p ∂((L.prod (Q.prod V)).map (Prod.map id
    (fun p => switchTrees p.1 p.2)))) = _
  rw [← Measure.map_prod_map _ _ measurable_id measurable_switchTrees, Measure.map_id]
  exact congrArg (fun N => ∫⁻ p, F p ∂L.prod N) (map_freshSwitchTrees hξ)

end GrowthFragmentationMartingales.N21
