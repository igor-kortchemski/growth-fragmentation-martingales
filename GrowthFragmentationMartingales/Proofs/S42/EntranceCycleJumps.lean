/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.CycleJumpBounds
public import GrowthFragmentationMartingales.Proofs.Entrance.EquilibriumPath

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N28

open N17 N5

private theorem cellProcess_zero_of_driver_zero {α x : ℝ} {y : DLoc}
    (hx : 0 < x) (hY : y.1 0 = 0) : cellProcess α x y.1 ⊤ 0 = x := by
  simpa [hY] using cellProcess_eventTime (α := α) y.2 hx
    (s := 0) (ζ := ⊤) ENNReal.coe_lt_top

/-- Each physical splice agrees with the preceding Lamperti segment at its
right endpoint, where the endpoint mass becomes the next initial mass. -/
theorem jumpPowerSum_le_physicalCycleSegments {β x₀ : ℝ} (hβ : 0 ≤ β) (hx₀ : 0 < x₀)
    {y₀ : DLoc} (hy₀ : Tendsto y₀.1 atTop atTop) (hy₀z : y₀.1 0 = 0)
    {x : ℕ → ℝ} (hx : ∀ n, 0 < x n)
    {y : ℕ → DLoc} (hy : ∀ n, Tendsto (y n).1 atTop atTop) (hyz : ∀ n, (y n).1 0 = 0)
    {a : ℕ → ℝ}
    (hd : ∀ n, 0 < physicalCycleDuration (-β) x y a n)
    (hs : (∑' n, (physicalCycleDuration (-β) x y a n : ℝ≥0∞)) < ⊤)
    (hxend : ∀ n, x n * Real.exp ((y n).1 (upperPassage (a n) (y n).1).toNNReal) =
      (match n with | 0 => x₀ | k + 1 => x k))
    {Z : Path} (hZcad : IsCadlag Z)
    (hZ : ∀ n t, pastClockCut (physicalCycleDuration (-β) x y a) n < t →
      Z t = cycleTails (pastClockCut (physicalCycleDuration (-β) x y a))
        (physicalCycleSegments (-β) x y a x₀ y₀) n t)
    (q : ℝ) (t : ℝ≥0) :
    jumpPowerSum Z q t ≤ jumpPowerSum (cellProcess (-β) x₀ y₀.1 ⊤) q t +
      ∑' n, jumpPowerSum (cellProcess (-β) (x n) (y n).1 ⊤) q
        (physicalCycleDuration (-β) x y a n) := by
  let d := physicalCycleDuration (-β) x y a
  let τ := pastClockCut d
  let S := physicalCycleSegments (-β) x y a x₀ y₀
  have hτ := pastClockCut_strictAnti hd hs
  have hdiff (n : ℕ) : τ n - τ (n + 1) = d n := by
    rw [show τ n = d n + τ (n + 1) from pastClockCut_eq_add hs n, add_tsub_cancel_right]
  have hstart (n : ℕ) : cycleTails τ S n (τ n) =
      (match n with | 0 => x₀ | k + 1 => x k) := by
    cases n with
    | zero =>
      change cellProcess (-β) x₀ y₀.1 ⊤ (τ 0 - τ 0) = x₀
      rw [tsub_self, cellProcess_zero_of_driver_zero hx₀ hy₀z]
    | succ n =>
      rw [cycleTails, prependCycle, ite_eq_left (hτ (Nat.lt_succ_self n))]
      change cellProcess (-β) (x n) (y n).1 ⊤ (τ (n + 1) - τ (n + 1)) = x n
      rw [tsub_self, cellProcess_zero_of_driver_zero (hx n) (hyz n)]
  have hpast (n : ℕ) (r : ℝ≥0) (hr : r ∈ Ioc (τ (n + 1)) (τ n)) :
      Z r = cellProcess (-β) (x n) (y n).1 ⊤ (r - τ (n + 1)) := by
    rw [hZ (n + 1) r hr.1, cycleTails, prependCycle]
    rcases hr.2.lt_or_eq with h | h
    · rw [ite_eq_left h]
      rfl
    · subst r
      rw [ite_eq_right (lt_irrefl _)]
      rw [hstart, hdiff]
      change _ = cellProcess (-β) (x n) (y n).1 ⊤
        (eventTime (-β) (x n) (y n).1 (upperPassage (a n) (y n).1).toNNReal)
      rw [cellProcess_eventTime (y n).2 (hx n) ENNReal.coe_lt_top, hxend]
  have h := jumpPowerSum_le_sum_segments (b := τ) hZcad
    (isCadlag_cellProcess_of_infiniteClock y₀.2 hx₀ (lampertiTotal_eq_top_of_tendsto hβ hy₀))
    (fun n => isCadlag_cellProcess_of_infiniteClock (y n).2 (hx n)
      (lampertiTotal_eq_top_of_tendsto hβ (hy n))) hτ (pastClockCut_tendsto hs)
    (fun r hr => hZ 0 r hr) hpast q t
  simpa only [hdiff] using h

end GrowthFragmentationMartingales.N28
