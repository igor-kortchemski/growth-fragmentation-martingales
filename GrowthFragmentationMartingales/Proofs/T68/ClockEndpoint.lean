/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.ClockCalibration

public section

open MeasureTheory Set Filter Topology PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.T68

open LampertiPath K4InverseSampling

/-- The calibrated height clock is continuous, strictly increasing while
the peeling-time limit is alive, and starts at zero. -/
theorem calibratedHeight_regular {θ : ℝ} {y : Path} (hy : IsCadlag y) {ζ : ℝ≥0∞}
    {qtime speed : ℝ≥0} (hq : 0 < qtime) (hspeed : 0 < speed) :
    let b := calibratedHeight θ y qtime speed
    let D := beforeAbsorption (lampertiTotal (-θ) y ζ / qtime)
    ContinuousOn b D ∧ StrictMonoOn b D ∧ b 0 = 0 := by
  dsimp only
  let D := beforeAbsorption (lampertiTotal (-θ) y ζ / qtime)
  have hlive (t : ℝ≥0) (ht : t ∈ D) : ((qtime*t : ℝ≥0) : ℝ≥0∞) < lifetime θ y := by
    simpa only [neg_neg] using N5.inverseClock_lt_lifetime hy ((before_div_iff hq).mp ht)
  have hscale : N5.clockScale (1 - θ) 1 = 1 := by simp [N5.clockScale]
  refine ⟨?_, ?_, ?_⟩
  · have hi := (continuousOn_inverseClock (γ := θ) hy).comp
      (continuous_const.mul continuous_id).continuousOn hlive
    have hc := (continuous_clock (γ := -(1 - θ)) hy).continuousOn.comp hi (mapsTo_univ _ _)
    have hb := ENNReal.continuousOn_toNNReal.comp hc fun _ _ => clock_ne_top hy _
    apply (hb.mul (continuousOn_const : ContinuousOn (fun _ : ℝ≥0 => speed⁻¹) D)).congr
    intro t _
    simp only [calibratedHeight, N5.eventTime, hscale, div_eq_mul_inv, inv_one, mul_one,
      Function.comp_apply, Pi.mul_apply, id_eq]
  · intro s hs t ht hst
    apply (div_lt_div_iff_of_pos_right hspeed).mpr
    apply N5.eventTime_strictMono hy zero_lt_one
    exact strictMonoOn_inverseClock hy (hlive s hs) (hlive t ht) (mul_lt_mul_of_pos_left hst hq)
  · have h := inverseClock_clock (γ := θ) hy 0
    rw [clock_zero, ENNReal.toNNReal_zero] at h
    simp [calibratedHeight, h]

/-- The live range of the calibrated clock is exactly the live range of
the height process in rescaled units. -/
theorem calibratedHeight_range {θ : ℝ} {y : Path} (hy : IsCadlag y) {ζ : ℝ≥0∞}
    {qtime speed : ℝ≥0} (hq : 0 < qtime) (hspeed : 0 < speed) :
    calibratedHeight θ y qtime speed '' beforeAbsorption (lampertiTotal (-θ) y ζ / qtime) =
      beforeAbsorption (lampertiTotal (1 - θ) y ζ / speed) := by
  have hc (α : ℝ) (s : ℝ≥0) : (N5.eventTime α 1 y s : ℝ≥0∞) = clock (-α) y s := by
    simpa [N5.clockScale] using N5.clockScale_eventTime (α := α) hy zero_lt_one s
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    let s := inverseClock θ y (qtime * u)
    have hl := (before_div_iff hq).mp hu
    have he : clock θ y s = ((qtime * u : ℝ≥0) : ℝ≥0∞) :=
      clock_inverseClock hy (by simpa only [neg_neg] using N5.inverseClock_lt_lifetime hy hl)
    have hs : (s : ℝ≥0∞) < ζ := by
      apply (N5.clock_lt_lampertiTotal_iff (α := -θ) hy s).mp
      rwa [neg_neg, he]
    rw [before_div_iff hspeed, calibratedHeight, mul_div_cancel₀ _ hspeed.ne', hc]
    exact (N5.clock_lt_lampertiTotal_iff hy s).mpr hs
  · intro ht
    let s := inverseClock (-(1 - θ)) y (speed * t)
    have ht' := (before_div_iff hspeed).mp ht
    have he : clock (-(1 - θ)) y s = ((speed*t : ℝ≥0) : ℝ≥0∞) :=
      clock_inverseClock hy (N5.inverseClock_lt_lifetime hy ht')
    have hs : (s : ℝ≥0∞) < ζ := by
      apply (N5.clock_lt_lampertiTotal_iff (α := 1 - θ) hy s).mp
      rwa [he]
    obtain ⟨hstart, hend⟩ := calibratedHeight_at_event hy hq hspeed hs
    have hEnd : N5.eventTime (1 - θ) 1 y s = speed*t :=
      ENNReal.coe_injective ((hc (1 - θ) s).trans he)
    exact ⟨_, hstart, mul_left_cancel₀ hspeed.ne' (hend.trans hEnd)⟩

/-- The height endpoint in the inverse-clock theorem is the Lamperti height
lifetime divided by its time multiplier. -/
theorem calibratedHeight_endpoint {θ : ℝ} {y : Path} (hy : IsCadlag y) {ζ : ℝ≥0∞}
    {qtime speed : ℝ≥0} (hq : 0 < qtime) (hspeed : 0 < speed) :
    IsClockEndpoint (lampertiTotal (-θ) y ζ / qtime) (lampertiTotal (1 - θ) y ζ / speed)
      (calibratedHeight θ y qtime speed) := by
  unfold IsClockEndpoint
  change IsLUB (((fun t : ℝ≥0 => (t : ℝ≥0∞)) ∘ calibratedHeight θ y qtime speed) ''
    beforeAbsorption (lampertiTotal (-θ) y ζ / qtime)) _
  rw [Set.image_comp, calibratedHeight_range hy hq hspeed]
  let B := lampertiTotal (1 - θ) y ζ / (speed : ℝ≥0∞)
  change IsLUB ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' beforeAbsorption B) B
  refine ⟨?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ht.le
  · intro a ha
    by_contra hn
    obtain ⟨b, hb, hB⟩ := exists_between (lt_of_not_ge hn)
    have hb' : b ≠ ⊤ := ne_of_lt (hB.trans_le le_top)
    have e : ((b.toNNReal : ℝ≥0) : ℝ≥0∞) = b := ENNReal.coe_toNNReal hb'
    exact hb.not_ge (ha ⟨b.toNNReal, by change ↑b.toNNReal < B; rwa [e], e⟩)

/-- The calibrated reciprocal clock yields exactly the height-time cell
process, including the zero path after its lifetime. -/
theorem inverseClockPath_calibratedHeight {θ : ℝ} {y : Path} (hy : IsCadlag y) {ζ : ℝ≥0∞}
    {qtime speed : ℝ≥0} (hq : 0 < qtime) (hspeed : 0 < speed) :
    inverseClockPath (lampertiTotal (-θ) y ζ / qtime) (calibratedHeight θ y qtime speed)
      (fun t => cellProcess (-θ) 1 y ζ (qtime*t)) =
      fun t => cellProcess (1 - θ) 1 y ζ (speed*t) := by
  obtain ⟨hcont, hmono, hzero⟩ := calibratedHeight_regular (ζ := ζ) hy hq hspeed
  exact inverseClockPath_eq_cycleHeight hy hspeed
    (calibratedHeight_endpoint hy hq hspeed) hcont hmono hzero
    (fun _ => before_div_iff hspeed)
    (fun _ hs => calibratedHeight_at_event hy hq hspeed hs) hq

end GrowthFragmentationMartingales.T68
