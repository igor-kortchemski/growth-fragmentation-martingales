/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import GrowthFragmentationMartingales.Proofs.P22.Clock
public import GrowthFragmentationMartingales.Statements.Section6
public import PlanarMapsGrowthFragmentations.Paths.InverseSamplingClock
public import PlanarMapsGrowthFragmentations.Paths.LawRepresentation

public section

open Filter MeasureTheory PlanarMapsGrowthFragmentations
open PlanarMapsGrowthFragmentations.K4InverseSampling
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68

/-- The inverse-sampling step in `eq:cycleheight` on a common probability
space. Peeling-time convergence on that coupling is an explicit input.
The remaining inputs specify clock convergence before absorption, small
perimeters near absorption, and the identification of the inverse clock. -/
theorem tendstoInLaw_cycleHeight_of_coupling {Ω : Type*} [MeasurableSpace Ω]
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
      SmallAfterEntrance (fun l => u l w) ∧
      (B w < ⊤ → SmallBeforeAbsorption (ζ w) (x w)))
    (hInverse : ∀ᵐ w ∂μ, inverseClockPath (ζ w) (b w) (x w) = Z w) :
    TendstoInLaw atTop (fun _ => μ)
      (fun l w => sampledPath (c l) (h l w) (u l w)) μ Z := by
  unfold TendstoInLaw
  apply tendstoInLawJoint_of_ae_tendsto hY (fun _ => aemeasurable_const) hZ aemeasurable_const
  filter_upwards [hScaling, hClock, hInverse] with w hs hclock hinv
  obtain ⟨hm, hx, hb, hbc, hb0, hbm, hB, hsmall, hEnd⟩ := hclock
  exact ⟨hinv ▸ j1Tendsto_inverseSampling ha hc hm hx hs hb hbc hb0 hbm hB hsmall hEnd,
    tendsto_const_nhds⟩

/-- If the accumulated height clock is calibrated at Lamperti event times,
its inverse changes the index from `-θ` to `1 - θ`. The time multiplier
`speed` may be instantiated with `2 * cq c θ / aq q γ`. -/
theorem inverseClockPath_eq_cycleHeight {θ : ℝ} {y : Path} (hy : IsCadlag y)
    {ζ ζx B : ℝ≥0∞} {qtime speed : ℝ≥0} (hspeed : 0 < speed) {b : ℝ≥0 → ℝ≥0}
    (hB : IsClockEndpoint ζx B b) (hbc : ContinuousOn b (beforeAbsorption ζx))
    (hbm : StrictMonoOn b (beforeAbsorption ζx)) (hb0 : b 0 = 0)
    (hEndpoint : ∀ t : ℝ≥0, (t : ℝ≥0∞) < B ↔ ((speed * t : ℝ≥0) : ℝ≥0∞) <
      lampertiTotal (1 - θ) y ζ)
    (hCalibration : ∀ s : ℝ≥0, (s : ℝ≥0∞) < ζ →
      let time := N5.eventTime (-θ) 1 y s / qtime
      time ∈ beforeAbsorption ζx ∧ speed * b time = N5.eventTime (1 - θ) 1 y s)
    (hqtime : 0 < qtime) :
    inverseClockPath ζx b (fun t => cellProcess (-θ) 1 y ζ (qtime * t)) =
      fun t => cellProcess (1 - θ) 1 y ζ (speed * t) := by
  classical
  have hscale : N5.clockScale (1 - θ) 1 = 1 := by simp [N5.clockScale]
  funext t
  by_cases ht : (t : ℝ≥0∞) < B
  · have hs : ((N5.clockScale (1 - θ) 1 * (speed * t) : ℝ≥0) : ℝ≥0∞) <
        lampertiTotal (1 - θ) y ζ := by simpa only [hscale, one_mul] using (hEndpoint t).mp ht
    let s := LampertiPath.inverseClock (-(1 - θ)) y (N5.clockScale (1 - θ) 1 * (speed * t))
    have he : N5.eventTime (1 - θ) 1 y s = speed * t :=
      N5.eventTime_inverseClock hy zero_lt_one hs
    have hζ : (s : ℝ≥0∞) < ζ := by
      apply (N5.clock_lt_lampertiTotal_iff (α := 1 - θ) hy s).mp
      rw [LampertiPath.clock_inverseClock hy (N5.inverseClock_lt_lifetime hy hs)]
      exact hs
    obtain ⟨hl, hv⟩ := hCalibration s hζ
    have hv' : b (N5.eventTime (-θ) 1 y s / qtime) = t :=
      (mul_right_inj' hspeed.ne').mp (hv.trans he)
    conv_lhs => rw [← hv', inverseClockPath_apply hbm hl]
    rw [mul_div_cancel₀ _ hqtime.ne', N5.cellProcess_eventTime hy zero_lt_one hζ,
      ← he, N5.cellProcess_eventTime hy zero_lt_one hζ]
  · have hn := mt ((exists_clockTime_iff hB hbc hbm hb0 t).mp) ht
    rw [inverseClockPath, dite_eq_right hn, N5.cellProcess_eq_inverse hy zero_lt_one,
      hscale, one_mul, ite_eq_right (mt (hEndpoint t).2 ht)]

/-- Coupled form of `eq:cycleheight` for the meshes and speed of Theorem 6.8.
The peeling-time scaling limit is supplied as `hScaling`. The discrete
clock and inverse-clock calibration are supplied separately. -/
theorem tendstoInLaw_cycleHeight_of_calibrated_clock
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {θ c γ : ℝ} {q : ℕ → ℝ≥0} (hθ : 1 < θ)
    (hqtime : 0 < Real.toNNReal (cq c θ)) (hspeed : 0 < Real.toNNReal (2 * cq c θ / aq q γ))
    (h : ℕ → Ω → ℕ → ℕ) (u : ℕ → Ω → ℕ → ℝ)
    (y : Ω → Path) (ζ ζx B : Ω → ℝ≥0∞) (b : Ω → ℝ≥0 → ℝ≥0) :
    let a (l : ℕ) := Real.toNNReal ((l : ℝ) ^ θ)
    let d (l : ℕ) := Real.toNNReal ((l : ℝ) ^ (θ - 1))
    let qtime := Real.toNNReal (cq c θ)
    let speed := Real.toNNReal (2 * cq c θ / aq q γ)
    let X w t := cellProcess (-θ) 1 (y w) (ζ w) (qtime * t)
    let Z w t := cellProcess (1 - θ) 1 (y w) (ζ w) (speed * t)
    (∀ l, AEPath μ (fun w => sampledPath (d l) (h l w) (u l w))) →
    AEPath μ Z →
    (∀ᵐ w ∂μ, J1Tendsto (fun l => meshPath (a l) (u l w)) (X w)) →
    (∀ᵐ w ∂μ,
      (∀ l, Monotone (h l w)) ∧ IsCadlag (X w) ∧
      (∀ T ∈ beforeAbsorption (ζx w),
        TendstoUniformlyOn (fun l => meshPath (a l) (fun j => (h l w j : ℝ≥0) / d l))
          (b w) atTop (Set.Iic T)) ∧
      ContinuousOn (b w) (beforeAbsorption (ζx w)) ∧ b w 0 = 0 ∧
      StrictMonoOn (b w) (beforeAbsorption (ζx w)) ∧ IsClockEndpoint (ζx w) (B w) (b w) ∧
      SmallAfterEntrance (fun l => u l w) ∧
      (B w < ⊤ → SmallBeforeAbsorption (ζx w) (X w))) →
    (∀ᵐ w ∂μ, IsCadlag (y w) ∧
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < B w ↔ ((speed * t : ℝ≥0) : ℝ≥0∞) <
        lampertiTotal (1 - θ) (y w) (ζ w)) ∧
      (∀ s : ℝ≥0, (s : ℝ≥0∞) < ζ w →
        let time := N5.eventTime (-θ) 1 (y w) s / qtime
        time ∈ beforeAbsorption (ζx w) ∧ speed * b w time = N5.eventTime (1 - θ) 1 (y w) s)) →
    TendstoInLaw atTop (fun _ => μ)
      (fun l w => sampledPath (d l) (h l w) (u l w)) μ Z := by
  dsimp only
  intro hY hZ hScaling hClock hCalibration
  have ha : Tendsto (fun l : ℕ => Real.toNNReal ((l : ℝ) ^ θ)) atTop atTop :=
    Real.tendsto_toNNReal_atTop.comp ((tendsto_rpow_atTop (zero_lt_one.trans hθ)).comp
      tendsto_natCast_atTop_atTop)
  have hc : Tendsto (fun l : ℕ => Real.toNNReal ((l : ℝ) ^ (θ - 1))) atTop atTop :=
    Real.tendsto_toNNReal_atTop.comp ((tendsto_rpow_atTop (sub_pos.mpr hθ)).comp
      tendsto_natCast_atTop_atTop)
  refine tendstoInLaw_cycleHeight_of_coupling ha hc h u _ ζx B b _ hY hZ hScaling hClock ?_
  filter_upwards [hClock, hCalibration] with w hC he
  obtain ⟨_, _, _, hbc, hb0, hbm, hB, _, _⟩ := hC
  exact inverseClockPath_eq_cycleHeight he.1 hspeed hB hbc hbm hb0 he.2.1 he.2.2 hqtime

end GrowthFragmentationMartingales.T68
