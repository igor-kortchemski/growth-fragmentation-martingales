/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P22.Clock
public import PlanarMapsGrowthFragmentations.Limit.LampertiRestart

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open PlanarMapsGrowthFragmentations (clock lifetime)
open PlanarMapsGrowthFragmentations.LampertiPath
open PlanarMapsGrowthFragmentations.LampertiRestart
open PlanarMapsGrowthFragmentations.TailAtomless (futurePath)

namespace GrowthFragmentationMartingales.N6

open N5

private theorem cadlag_futurePath {y : Path} (hy : IsCadlag y) (a : ℝ≥0) :
    IsCadlag (futurePath y a) :=
  (PlanarMapsGrowthFragmentations.isCadlag_comp_monotone hy (continuous_const.add continuous_id)
    (fun _ _ h => add_le_add_right h a)).sub IsCadlag.const

/-- At a cut before killing, the remaining clock is transported by the centered driver
and the residual killing time. -/
theorem lampertiTotal_restart {α : ℝ} {y : Path} {ζ : ℝ≥0∞}
    (hy : IsCadlag y) {a : ℝ≥0} (ha : (a : ℝ≥0∞) < ζ) :
    lampertiTotal α y ζ = clock (-α) y a +
      (timeFactor (-α) y a : ℝ≥0∞) * lampertiTotal α (futurePath y a) (ζ - a) := by
  by_cases hζ : ζ = ⊤
  · rw [hζ, ENNReal.top_sub_coe, lampertiTotal_top, lampertiTotal_top,
      lifetime_eq_elapsed_add hy, elapsedTime, ENNReal.coe_toNNReal (clock_ne_top hy a)]
  · have hr : ζ - (a : ℝ≥0∞) ≠ ⊤ := ne_top_of_le_ne_top hζ tsub_le_self
    have he : a + (ζ - (a : ℝ≥0∞)).toNNReal = ζ.toNNReal := by
      apply ENNReal.coe_injective
      rw [ENNReal.coe_add, ENNReal.coe_toNNReal hr, ENNReal.coe_toNNReal hζ,
        add_comm, tsub_add_cancel_of_le ha.le]
    rw [lampertiTotal_eq_clock hζ, lampertiTotal_eq_clock hr, ← he, clock_add hy]

/-- Restart a living cell at the physical time of a cut in its driver. -/
theorem cellProcess_restart_eventTime {α x : ℝ} {y : Path} {ζ : ℝ≥0∞}
    (hy : IsCadlag y) (hx : 0 < x) {a : ℝ≥0} (ha : (a : ℝ≥0∞) < ζ) (s : ℝ≥0) :
    cellProcess α x y ζ (eventTime α x y a + s) =
      cellProcess α (x * Real.exp (y a)) (futurePath y a) (ζ - a) s := by
  have hz : 0 < x * Real.exp (y a) := mul_pos hx (Real.exp_pos _)
  have hy' := cadlag_futurePath hy a
  have hscale : clockScale α x =
      timeFactor (-α) y a * clockScale α (x * Real.exp (y a)) := by
    apply NNReal.eq
    rw [NNReal.coe_mul]
    change ((x ^ α).toNNReal : ℝ) =
      Real.exp (-α * y a) * (((x * Real.exp (y a)) ^ α).toNNReal : ℝ)
    rw [Real.coe_toNNReal _ (Real.rpow_pos_of_pos hx _).le,
      Real.coe_toNNReal _ (Real.rpow_pos_of_pos hz _).le,
      Real.mul_rpow hx.le (Real.exp_pos _).le, ← Real.exp_mul, mul_left_comm,
      ← Real.exp_add]
    rw [show -α * y a + y a * α = 0 by ring, Real.exp_zero, mul_one]
  have htime : clockScale α x * (eventTime α x y a + s) =
      elapsedTime (-α) y a + timeFactor (-α) y a *
        (clockScale α (x * Real.exp (y a)) * s) := by
    have he := congrArg ENNReal.toNNReal (clockScale_eventTime (α := α) hy hx a)
    simp only [ENNReal.toNNReal_coe] at he
    rw [mul_add, he, ← mul_assoc, ← hscale]
    rfl
  have hf : (↑(timeFactor (-α) y a) : ℝ≥0∞) ≠ 0 := by
    apply ENNReal.coe_ne_zero.mpr
    intro he
    have hr := congrArg NNReal.toReal he
    exact (Real.exp_pos (-α * y a)).ne' hr
  have hlive :
      ((clockScale α x * (eventTime α x y a + s) : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y ζ ↔
      ((clockScale α (x * Real.exp (y a)) * s : ℝ≥0) : ℝ≥0∞) <
        lampertiTotal α (futurePath y a) (ζ - a) := by
    rw [htime, ENNReal.coe_add, ENNReal.coe_mul, elapsedTime,
      ENNReal.coe_toNNReal (clock_ne_top hy a), lampertiTotal_restart hy ha,
      ENNReal.add_lt_add_iff_left (clock_ne_top hy a)]
    refine ⟨?_, ENNReal.mul_lt_mul_right hf ENNReal.coe_ne_top⟩
    intro h
    by_contra! hn
    exact h.not_ge (by gcongr)
  rw [cellProcess_eq_inverse hy hx, cellProcess_eq_inverse hy' hz]
  by_cases hs : ((clockScale α (x * Real.exp (y a)) * s : ℝ≥0) : ℝ≥0∞) <
      lampertiTotal α (futurePath y a) (ζ - a)
  · rw [ite_eq_left (hlive.mpr hs), ite_eq_left hs, htime, inverseClock_elapsed_add hy (inverseClock_lt_lifetime hy' hs)]
    simp only [futurePath]
    rw [mul_assoc, ← Real.exp_add]
    rw [add_sub_cancel]
  · rw [ite_eq_right (mt hlive.mp hs), ite_eq_right hs]

/-- Restart at an arbitrary physical time at which the cell is alive. -/
theorem cellProcess_restart {α x : ℝ} {y : Path} {ζ : ℝ≥0∞}
    (hy : IsCadlag y) (hx : 0 < x) {t : ℝ≥0}
    (ht : 0 < cellProcess α x y ζ t) (s : ℝ≥0) :
    let a := inverseClock (-α) y (clockScale α x * t)
    cellProcess α x y ζ (t + s) =
      cellProcess α (cellProcess α x y ζ t) (futurePath y a) (ζ - a) s := by
  classical
  dsimp only
  have hclock : ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y ζ := by
    by_contra hn
    rw [cellProcess_eq_inverse hy hx, ite_eq_right hn] at ht
    exact (lt_irrefl 0) ht
  have ha : ((inverseClock (-α) y (clockScale α x * t) : ℝ≥0) : ℝ≥0∞) < ζ := by
    rw [← clock_lt_lampertiTotal_iff hy, clock_inverseClock hy (inverseClock_lt_lifetime hy hclock)]
    exact hclock
  have h := cellProcess_restart_eventTime (α := α) hy hx ha s
  rw [eventTime_inverseClock hy hx hclock] at h
  rw [cellProcess_eq_inverse hy hx t, ite_eq_left hclock]
  exact h

end GrowthFragmentationMartingales.N6
