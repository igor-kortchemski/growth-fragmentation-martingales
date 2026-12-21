/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.CycleConcatenation
public import GrowthFragmentationMartingales.Proofs.Entrance.LampertiTail

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N17

/-- Absolute time of the joint immediately to the right of backward cycle
`n`, given their physical durations. -/
@[expose] noncomputable def pastClockCut (d : ℕ → ℝ≥0) (n : ℕ) : ℝ≥0 :=
  (∑' j, (d (j + n) : ℝ≥0∞)).toNNReal

theorem pastClockCut_tendsto {d : ℕ → ℝ≥0} (hs : (∑' n, (d n : ℝ≥0∞)) < ⊤) :
    Tendsto (pastClockCut d) atTop (𝓝 0) := by
  have ht := ENNReal.tendsto_sum_nat_add (fun n => (d n : ℝ≥0∞)) hs.ne
  change Tendsto (fun n => (∑' j, (d (j + n) : ℝ≥0∞)).toNNReal) atTop (𝓝 0)
  simpa only [ENNReal.toNNReal_zero, Function.comp_def] using
    (ENNReal.tendsto_toNNReal ENNReal.zero_ne_top).comp ht

theorem pastClockCut_eq_add {d : ℕ → ℝ≥0} (hs : (∑' n, (d n : ℝ≥0∞)) < ⊤) (n : ℕ) :
    pastClockCut d n = d n + pastClockCut d (n + 1) := by
  have hfin : (∑' j, (d (j + (n + 1)) : ℝ≥0∞)) ≠ ⊤ :=
    ne_top_of_le_ne_top hs.ne (ENNReal.tsum_comp_le_tsum_of_injective
      (add_left_injective (n + 1)) (fun j => (d j : ℝ≥0∞)))
  unfold pastClockCut
  conv_lhs => rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [zero_add, Nat.add_right_comm _ 1 _, Nat.add_assoc]
  rw [ENNReal.toNNReal_add ENNReal.coe_ne_top hfin, ENNReal.toNNReal_coe]

theorem pastClockCut_strictAnti {d : ℕ → ℝ≥0} (hd : ∀ n, 0 < d n)
    (hs : (∑' n, (d n : ℝ≥0∞)) < ⊤) : StrictAnti (pastClockCut d) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  exact (lt_add_of_pos_left (pastClockCut d (n + 1)) (hd n)).trans_eq
    (pastClockCut_eq_add hs n).symm

/-- Physical duration of a cycle from its positive initial mass to its
trigger crossing in the driver. -/
@[expose] noncomputable def physicalCycleDuration (α : ℝ) (x : ℕ → ℝ)
    (y : ℕ → DLoc) (a : ℕ → ℝ) (n : ℕ) : ℝ≥0 :=
  N5.eventTime α (x n) (y n).1 (upperPassage (a n) (y n).1).toNNReal

/-- The future path begins at the rightmost cut. Each past path starts at
the left endpoint of its own physical time interval. -/
@[expose] noncomputable def physicalCycleSegments (α : ℝ) (x : ℕ → ℝ)
    (y : ℕ → DLoc) (a : ℕ → ℝ) (x₀ : ℝ) (y₀ : DLoc) : ℕ → Path :=
  let τ := pastClockCut (physicalCycleDuration α x y a)
  fun
    | 0 => fun t => cellProcess α x₀ y₀.1 ⊤ (t - τ 0)
    | n + 1 => fun t => cellProcess α (x n) (y n).1 ⊤ (t - τ (n + 1))

/-- Deterministic backward Lamperti assembly. Summable positive cycle durations
place the cuts at times decreasing to zero. The first-passage bounds control
the size near zero. The driver path (y₀) governs the continuation. -/
theorem isCadlag_physicalCycleEntrance {β x₀ : ℝ} (hβ : 0 ≤ β) (hx₀ : 0 < x₀)
    {y₀ : DLoc} (hy₀ : Tendsto y₀.1 atTop atTop)
    {x : ℕ → ℝ} (hx : ∀ n, 0 < x n)
    {y : ℕ → DLoc} (hy : ∀ n, Tendsto (y n).1 atTop atTop) {a : ℕ → ℝ}
    (hd : ∀ n, 0 < physicalCycleDuration (-β) x y a n)
    (hs : (∑' n, (physicalCycleDuration (-β) x y a n : ℝ≥0∞)) < ⊤)
    (hsmall : Tendsto (fun n => x n * Real.exp (a n)) atTop (𝓝 0)) :
    IsCadlag (concatenateEntrance (pastClockCut (physicalCycleDuration (-β) x y a))
      (physicalCycleSegments (-β) x y a x₀ y₀) (pastClockCut_tendsto hs)) := by
  let d := physicalCycleDuration (-β) x y a
  let τ := pastClockCut d
  have hshift (f : Path) (hf : IsCadlag f) (s : ℝ≥0) :
      IsCadlag (fun t => f (t - s)) :=
    PlanarMapsGrowthFragmentations.isCadlag_comp_monotone hf
      (by fun_prop) (fun _ _ h => tsub_le_tsub_right h _)
  apply isCadlag_concatenateEntrance (pastClockCut_strictAnti hd hs)
  · intro j
    cases j with
    | zero =>
      exact hshift _ (isCadlag_cellProcess_of_infiniteClock y₀.2 hx₀
        (lampertiTotal_eq_top_of_tendsto hβ hy₀)) _
    | succ n =>
      exact hshift _ (isCadlag_cellProcess_of_infiniteClock (y n).2 (hx n)
        (lampertiTotal_eq_top_of_tendsto hβ (hy n))) _
  · intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hsmall.eventually (Iio_mem_nhds hε))
    refine ⟨N, fun n hn t h₁ h₂ => ?_⟩
    change τ (n + 1) ≤ t at h₁
    change t < τ n at h₂
    have htime : t - τ (n + 1) < d n := by
      apply (tsub_lt_iff_right h₁).mpr
      exact h₂.trans_eq (pastClockCut_eq_add hs n)
    have hle := cellProcess_le_before_passage (y n).2 (hx n)
      (upperPassage_lt_top (a := a n) (hy n)) htime
    have hpos : 0 < cellProcess (-β) (x n) (y n).1 ⊤ (t - τ (n + 1)) :=
      (N5.cellProcess_pos_iff (y n).2 (hx n) _).mpr (by
        rw [lampertiTotal_eq_top_of_tendsto hβ (hy n)]
        exact ENNReal.coe_lt_top)
    change |cellProcess (-β) (x n) (y n).1 ⊤ (t - τ (n + 1))| < ε
    rw [abs_of_pos hpos]
    exact hle.trans_lt (hN n hn)

theorem measurable_pastClockCut {Ω : Type*} [MeasurableSpace Ω] {d : Ω → ℕ → ℝ≥0}
    (hd : ∀ n, Measurable fun w => d w n) (n : ℕ) :
    Measurable (fun w => pastClockCut (d w) n) :=
  ENNReal.measurable_toNNReal.comp (Measurable.tsum fun k =>
    measurable_coe_nnreal_ennreal.comp (hd (k + n)))

theorem measurable_physicalCycleDuration {Ω : Type*} [MeasurableSpace Ω]
    {x : Ω → ℕ → ℝ} {y : Ω → ℕ → DLoc} {a : Ω → ℕ → ℝ}
    (hx : ∀ n, Measurable fun w => x w n) (hy : ∀ n, Measurable fun w => y w n)
    (ha : ∀ n, Measurable fun w => a w n) (α : ℝ) (n : ℕ) :
    Measurable (fun w => physicalCycleDuration α (x w) (y w) (a w) n) := by
  have ht := measurable_upperPassage (ha n) (fun s => (DLoc.measurable_eval s).comp (hy n))
    (fun w => (y w n).2)
  have hc := (PlanarMapsGrowthFragmentations.CellMeasurable.measurable_clock
    (fun f : DLoc => f.2) DLoc.measurable_eval (-α)).comp
      ((hy n).prodMk (ENNReal.measurable_toNNReal.comp ht))
  have hs : Measurable (fun w => N5.clockScale α (x w n)) :=
    measurable_real_toNNReal.comp ((measurable_id.pow_const α).comp (hx n))
  exact hc.ennreal_toNNReal.div hs

theorem measurable_physicalCycleSegments {Ω : Type*} [MeasurableSpace Ω]
    {x : Ω → ℕ → ℝ} {y : Ω → ℕ → DLoc} {a : Ω → ℕ → ℝ} {x₀ : Ω → ℝ} {y₀ : Ω → DLoc}
    (hx : ∀ n, Measurable fun w => x w n) (hxpos : ∀ w n, 0 < x w n)
    (hy : ∀ n, Measurable fun w => y w n) (ha : ∀ n, Measurable fun w => a w n)
    (hxm : Measurable x₀) (hx₀ : ∀ w, 0 < x₀ w) (hy₀ : Measurable y₀)
    (α : ℝ) (t : ℝ≥0) (n : ℕ) :
    Measurable (fun w => physicalCycleSegments α (x w) (y w) (a w) (x₀ w) (y₀ w) n t) := by
  have hcut (j : ℕ) := measurable_pastClockCut (measurable_physicalCycleDuration hx hy ha α) j
  cases n with
  | zero =>
    exact measurable_cellProcess_top hy₀ hxm hx₀ (measurable_const.sub (hcut 0)) α
  | succ n =>
    exact measurable_cellProcess_top (hy n) (hx n) (fun w => hxpos w n)
      (measurable_const.sub (hcut (n + 1))) α

end GrowthFragmentationMartingales.N17
