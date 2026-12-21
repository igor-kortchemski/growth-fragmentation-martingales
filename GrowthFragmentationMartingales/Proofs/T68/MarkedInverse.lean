/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.ClockCoupling
public import GrowthFragmentationMartingales.Proofs.T68.UnboundedInverse

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations K4InverseSampling
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68

/-- Inverse sampling on a coupling needs the absorption-tail conditions
only at finite height endpoints. -/
theorem tendstoInLaw_cycleHeight_of_coupling_with_endpoint {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {a c : ℕ → ℝ≥0}
    (ha : Tendsto a atTop atTop) (hc : Tendsto c atTop atTop)
    (h : ℕ → Ω → ℕ → ℕ) (u : ℕ → Ω → ℕ → ℝ)
    (x : Ω → ℝ≥0 → ℝ) (ζ B : Ω → ℝ≥0∞) (b : Ω → ℝ≥0 → ℝ≥0)
    (Z : Ω → ℝ≥0 → ℝ)
    (hY : ∀ l, AEPath μ (fun w => sampledPath (c l) (h l w) (u l w)))
    (hZ : AEPath μ Z)
    (hScaling : ∀ᵐ w ∂μ, J1Tendsto (fun l => meshPath (a l) (u l w)) (x w))
    (hClock : ∀ᵐ w ∂μ,
      (∀ l, Monotone (h l w)) ∧ IsCadlag (x w) ∧
      (∀ T ∈ beforeAbsorption (ζ w),
        TendstoUniformlyOn (fun l => meshPath (a l) (fun j => (h l w j : ℝ≥0) / c l))
          (b w) atTop (Set.Iic T)) ∧
      ContinuousOn (b w) (beforeAbsorption (ζ w)) ∧ b w 0 = 0 ∧
      StrictMonoOn (b w) (beforeAbsorption (ζ w)) ∧ IsClockEndpoint (ζ w) (B w) (b w) ∧
      (B w < ⊤ → SmallAfterEntrance (fun l => u l w)) ∧
      (B w < ⊤ → SmallBeforeAbsorption (ζ w) (x w)))
    (hInverse : ∀ᵐ w ∂μ, inverseClockPath (ζ w) (b w) (x w) = Z w) :
    TendstoInLaw atTop (fun _ => μ)
      (fun l w => sampledPath (c l) (h l w) (u l w)) μ Z := by
  unfold TendstoInLaw
  apply tendstoInLawJoint_of_ae_tendsto hY (fun _ => aemeasurable_const) hZ aemeasurable_const
  filter_upwards [hScaling, hClock, hInverse] with w hs hclock hinv
  obtain ⟨hm, hx, hb, hbc, hb0, hbm, hB, hsmall, hEnd⟩ := hclock
  refine ⟨hinv ▸ (show J1Tendsto _ _ from ?_), tendsto_const_nhds⟩
  by_cases hfin : B w < ⊤
  · exact j1Tendsto_inverseSampling ha hc hm hx hs hb hbc hb0 hbm hB (hsmall hfin) hEnd
  · have htop : B w = ⊤ := le_antisymm le_top (le_of_not_gt hfin)
    exact j1Tendsto_inverseSampling_unbounded ha hc hm hx hs hb hbc hb0 hbm (htop ▸ hB)


theorem tendstoInLaw_cycleHeight_of_reciprocalClock_with_endpoint
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {θ : ℝ} {a d : ℕ → ℝ≥0}
    (ha : Tendsto a atTop atTop) (hd : Tendsto d atTop atTop)
    {qtime speed : ℝ≥0} (hq : 0 < qtime) (hspeed : 0 < speed)
    (h : ℕ → Ω → ℕ → ℕ) (u : ℕ → Ω → ℕ → ℝ)
    (y : Ω → Path) (ζ : Ω → ℝ≥0∞) :
    let τ w := lampertiTotal (-θ) (y w) (ζ w) / (qtime : ℝ≥0∞)
    let B w := lampertiTotal (1 - θ) (y w) (ζ w) / (speed : ℝ≥0∞)
    let X w t := cellProcess (-θ) 1 (y w) (ζ w) (qtime*t)
    let Z w t := cellProcess (1 - θ) 1 (y w) (ζ w) (speed*t)
    let Y l w := sampledPath (d l) (h l w) (u l w)
    let U l w := meshPath (a l) (u l w)
    let H l w := meshPath (a l) (fun j => (h l w j : ℝ≥0) / d l)
    (∀ l, AEPath μ (Y l)) → AEPath μ Z →
    (∀ᵐ w ∂μ, J1Tendsto (fun l => U l w) (X w)) →
    (∀ᵐ w ∂μ, IsCadlag (y w) ∧ IsCadlag (cellProcess (-θ) 1 (y w) (ζ w)) ∧
      (∀ l, Monotone (h l w) ∧ IsCadlag (U l w)) ∧
      (B w < ⊤ → SmallAfterEntrance (fun l => u l w)) ∧
      (B w < ⊤ → SmallBeforeAbsorption (τ w) (X w))) →
    (∀ᵐ w ∂μ, ∀ T ∈ beforeAbsorption (τ w),
      TendstoUniformlyOn (fun l t => (H l w t : ℝ) - ((qtime : ℝ) / speed) *
        ∫ s in (0 : ℝ)..(t : ℝ), 1 / U l w s.toNNReal) (fun _ => 0) atTop (Iic T)) →
    TendstoInLaw atTop (fun _ => μ) Y μ Z := by
  dsimp only
  intro hY hZ hScaling hPath hApprox
  refine tendstoInLaw_cycleHeight_of_coupling_with_endpoint ha hd h u _
    (fun w => lampertiTotal (-θ) (y w) (ζ w) / (qtime : ℝ≥0∞))
    (fun w => lampertiTotal (1 - θ) (y w) (ζ w) / (speed : ℝ≥0∞))
    (fun w => calibratedHeight θ (y w) qtime speed) _ hY hZ hScaling ?_ ?_
  · filter_upwards [hScaling, hPath, hApprox] with w hs hp he
    obtain ⟨hy, hcell, hmesh, htail, hEnd⟩ := hp
    obtain ⟨hcont, hmono, hzero⟩ := calibratedHeight_regular (ζ := ζ w) hy hq hspeed
    have hc : IsCadlag (fun t => cellProcess (-θ) 1 (y w) (ζ w) (qtime*t)) :=
      isCadlag_comp_monotone hcell (continuous_const.mul continuous_id)
        (fun a b hab => mul_le_mul_of_nonneg_left hab qtime.2)
    refine ⟨fun l => (hmesh l).1, hc, ?_, hcont, hzero, hmono,
      calibratedHeight_endpoint hy hq hspeed, htail, hEnd⟩
    intro T hT
    obtain ⟨ε, hε, hl, hln⟩ := eventually_live_lower_bound hy hq hT hs
    exact tendstoUniformlyOn_accumulatedHeight hy hcell hq hspeed hT
      (fun l => meshPath (a l) (u l w)) (fun l => (hmesh l).2) hs hε hl hln
      (fun l => meshPath (a l) (fun j => (h l w j : ℝ≥0) / d l)) (he T hT)
  · filter_upwards [hPath] with w hw
    exact inverseClockPath_calibratedHeight hw.1 hq hspeed

end GrowthFragmentationMartingales.T68
