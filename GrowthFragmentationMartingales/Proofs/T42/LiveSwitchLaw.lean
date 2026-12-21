/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.SwitchFactorization
public import GrowthFragmentationMartingales.Proofs.T42.SwitchAlignment

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N21

open N6

/-- At the first representative of a live jump, the stopped history, the
restarted driver, and the fresh rows give the joint test law. In particular
the tagged daughter row is among the fresh coordinates. -/
theorem lintegral_liveSwitchFactorization
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (ν : Measure E) [IsProbabilityMeasure ν] (D₀ : E)
    {α x q : ℝ} (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (e : ℕ → JumpCutIndex) (n : ℕ)
    {F : ((ℝ≥0 × DLoc) × KilledDriver) × (SwitchSlot → E) → ℝ≥0∞} (hF : Measurable F)
    (hrows : ∀ (H : ℝ≥0 × DLoc) (R : KilledDriver) (D D' : SwitchSlot → E),
      (∀ k, switchActive (switchAge α x H) (switchPrefix α hx H).1
        (motherPath α (switchMass x H) R) k → D k = D' k) → F ((H, R), D) = F ((H, R), D')) :
    let d (w : Ω) : KilledDriver := (N4.driverPath hξ w, ζ w)
    let U := {w | firstLiveJump e n (d w)}
    let H (w : Ω) := jumpCutHistory (e n) (d w).1
    let R (w : Ω) := jumpRestart (e n) (d w)
    let s (w : Ω) := switchAge α x (H w)
    let before (w : Ω) := (switchPrefix α hx (H w)).1
    let after (w : Ω) := motherPath α (switchMass x (H w)) (R w)
    let time (w : Ω) := negJumpTime (motherPath α x (d w))
    (∫⁻ p, F ((H p.1, R p.1), selectSwitchRows D₀ (s p.1) (before p.1) (after p.1) (time p.1) p.2)
      ∂((μ.restrict U).prod (Measure.infinitePi fun _ : ℕ => ν))) =
    ∫⁻ p, F p ∂((((μ.restrict U).map H).prod (μ.map d)).prod
      (Measure.infinitePi fun _ : SwitchSlot => ν)) := by
  let := hξ.isProbabilityMeasure
  let d (w : Ω) : KilledDriver := (N4.driverPath hξ w, ζ w)
  let U := {w | firstLiveJump e n (d w)}
  let H (w : Ω) := jumpCutHistory (e n) (d w).1
  let R (w : Ω) := jumpRestart (e n) (d w)
  have hd : Measurable d := (N4.measurable_driverPath hξ).prodMk hξ.measurable_lifetime
  have hU : MeasurableSet U := hd (measurableSet_firstLiveJump e n)
  have hH : Measurable H := (measurable_jumpCutHistory (e n)).comp hd.fst
  have hR : Measurable R := (measurable_jumpRestart (e n)).comp hd
  have hs := (measurable_switchAge α x).comp hH
  have hb (k : ℕ) := (measurable_rankedNegJump_dloc k).1.comp ((measurable_switchPrefix α hx).comp hH)
  have ha (k : ℕ) := (measurable_ranked_cellProcess ((measurable_switchMass x).comp hH)
    hR.fst hR.snd α k).1
  have ht (k : ℕ) := (measurable_ranked_cellProcess (x := fun _ => x) measurable_const hd.fst hd.snd α k).1
  have hprod := map_killedHistory_jumpRestart_first hξ e n
  apply lintegral_switchFactorization μ ν D₀ hs hb ha ht hU hH hR (μ.map d) hprod hF
  have hfin : ∀ᵐ w ∂μ, jumpPowerSum (motherPath α x (d w)) q ⊤ ≠ ⊤ := by
    have hm : Measurable (fun w => N5.driverJumpPowerSum q (ξ w) (ζ w) ⊤) :=
      (N5.measurable_driverJumpPowerSum q ⊤).comp
        (hξ.measurable_lifetime.prodMk (N4.measurable_driverPath hξ))
    have hmean := N5.lintegral_driverJumpPowerSum_top hξ hq hneg
    filter_upwards [ae_lt_top hm (by rw [hmean]; exact ENNReal.one_ne_top)] with w hw
    change jumpPowerSum (cellProcess α x (ξ w) (ζ w)) q ⊤ ≠ ⊤
    rw [N5.jumpPowerSum_top_eq_driver (hξ.cadlag w) hx]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw.ne
  filter_upwards [ae_restrict_mem hU, ae_restrict_of_ae hfin (s := U)] with w hw hf D
  apply hrows
  intro k hk
  have hlive : jumpCut (e n) (d w).1.1 < (d w).2 := hw.2
  have hsel := (switchSelected_iff_active hx hq.1 (e n) (d w) hlive hf k).mpr hk
  unfold maskSwitchRows
  exact ite_eq_left hsel

end GrowthFragmentationMartingales.N21
