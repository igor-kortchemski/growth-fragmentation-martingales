/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.SegmentKernel
public import GrowthFragmentationMartingales.Proofs.T33.SpineRegeneration

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)
open PlanarMapsGrowthFragmentations (clock)
open PlanarMapsGrowthFragmentations.CellMeasurable (measurable_clock)

namespace GrowthFragmentationMartingales.N21

open N4 (preJumpPath)
open N5 (eventTime clockScale driverPrefix)
open N13 (SpinePoint ZeroDriver firstSwitch spineTail markedSwitchLaw switchTimeLaw)

/-- The physical segment from the Esscher mother at the chosen Lévy time,
with its jump into the next segment specified by a logarithmic mark. -/
@[expose] noncomputable def clockSegment (α x : ℝ) (s : ℝ≥0) (f : DLoc) (z : ℝ) : TagSegment :=
  let b := eventTime α x f.1 s
  ((b, preJumpPath (cellProcess α x f.1 ⊤) b), x * Real.exp (f.1 s + z))

theorem measurable_clockSegment (α : ℝ) :
    Measurable (fun p : ℝ × ℝ≥0 × DLoc × ℝ => clockSegment α p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let T := ℝ × ℝ≥0 × DLoc × ℝ
  let b (p : T) := eventTime α p.1 p.2.2.1.1 p.2.1
  have hb : Measurable b := by
    exact (((measurable_clock (fun f : DLoc => f.2) DLoc.measurable_eval (-α)).comp
      (measurable_snd.snd.fst.prodMk measurable_snd.fst)).ennreal_toNNReal).div
      (measurable_real_toNNReal.comp (measurable_fst.pow_const α))
  have hpre : Measurable (fun p : T => preJumpPath (cellProcess α p.1 p.2.2.1.1 ⊤) (b p)) :=
    Measurable.of_eval fun t =>
      (N6.measurable_cellProcess_eval measurable_fst measurable_snd.snd.fst measurable_const
        measurable_const α).ite (measurableSet_lt measurable_const hb) measurable_const
  have hz : Measurable (fun p : T => p.1 * Real.exp (p.2.2.1.1 p.2.1 + p.2.2.2)) :=
    measurable_fst.mul (((DLoc.measurable_eval₂.comp
      (measurable_snd.snd.fst.prodMk measurable_snd.fst)).add measurable_snd.snd.snd).exp)
  exact (hb.prodMk hpre).prodMk hz

theorem clockSegment_driverPrefix {α x : ℝ} (hx : 0 < x) (s : ℝ≥0) (f : DLoc) (z : ℝ) :
    clockSegment α x s (driverPrefix s f) z = clockSegment α x s f z := by
  have hb : eventTime α x (driverPrefix s f).1 s = eventTime α x f.1 s := by
    unfold eventTime
    rw [N5.clock_driverPrefix f le_rfl]
  have hz : (driverPrefix s f).1 s = f.1 s := by
    change f.1 (min s s) = f.1 s
    rw [min_self]
  have hp : preJumpPath (cellProcess α x (driverPrefix s f).1 ⊤) (eventTime α x f.1 s) =
      preJumpPath (cellProcess α x f.1 ⊤) (eventTime α x f.1 s) := by
    funext t
    by_cases ht : t < eventTime α x f.1 s
    · have hclock : ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < clock (-α) f.1 s := by
        rw [← N5.clockScale_eventTime f.2 hx]
        exact ENNReal.coe_lt_coe.mpr (mul_lt_mul_of_pos_left ht (N5.clockScale_pos hx))
      simp only [preJumpPath, ht, ite_true]
      exact (N5.cellProcess_eq_prefix hx f hclock ENNReal.coe_lt_top).symm
    · simp [preJumpPath, ht]
  simp only [clockSegment, hb, hz, hp]

/-- First segment of the canonical marked spine. -/
@[expose] noncomputable def spineFirstSegment (rate α x : ℝ) (p : SpinePoint) : TagSegment :=
  clockSegment α x (firstSwitch rate p.2.1) p.1.1 (p.2.2 0)

theorem measurable_spineFirstSegment (rate α : ℝ) :
    Measurable (fun p : ℝ × SpinePoint => spineFirstSegment rate α p.1 p.2) := by
  let input (p : ℝ × SpinePoint) : ℝ × ℝ≥0 × DLoc × ℝ :=
    (p.1, firstSwitch rate p.2.2.1, p.2.1.1, p.2.2.2 0)
  have hi : Measurable input := measurable_fst.prodMk
    (((N13.measurable_firstSwitch rate).comp measurable_snd.snd.fst).prodMk
      ((measurable_subtype_coe.comp measurable_snd.fst).prodMk
        ((measurable_pi_apply 0).comp measurable_snd.snd.snd)))
  let segment (p : ℝ × ℝ≥0 × DLoc × ℝ) := clockSegment α p.1 p.2.1 p.2.2.1 p.2.2.2
  have hs : Measurable segment := measurable_clockSegment α
  change Measurable (segment ∘ input)
  exact hs.comp hi

/-- The first physical segment of the canonical spine and the fresh tail have
the Esscher first-switch law times the original spine-input law. -/
theorem lintegral_spineFirstSegment_restart {rate α x : ℝ} (hr : 0 < rate) (hx : 0 < x)
    (J : ProbabilityMeasure ℝ) {Q : Measure ZeroDriver} {d : Characteristics}
    (h : IsDriver d (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    {F : TagSegment × SpinePoint → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (spineFirstSegment rate α x p, spineTail rate p) ∂Q.prod (markedSwitchLaw J)) =
      ∫⁻ s, ∫⁻ f, ∫⁻ z, ∫⁻ p, F (clockSegment α x s f.1 z, p)
        ∂Q.prod (markedSwitchLaw J) ∂(J : Measure ℝ) ∂Q ∂switchTimeLaw (-rate) := by
  let G (p : ℝ≥0 × DLoc × ℝ × SpinePoint) := F (clockSegment α x p.1 p.2.1 p.2.2.1, p.2.2.2)
  have hG : Measurable G := hF.comp
    (((measurable_clockSegment α).comp (measurable_const.prodMk
      (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)))).prodMk
      measurable_snd.snd.snd)
  simpa only [G, clockSegment_driverPrefix hx, spineFirstSegment] using
    N13.lintegral_spine_first_restart hr J h hG

end GrowthFragmentationMartingales.N21
