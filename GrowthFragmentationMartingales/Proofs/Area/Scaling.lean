/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P41.BirthMass
public import GrowthFragmentationMartingales.Proofs.L32.JumpTransport

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open PlanarMapsGrowthFragmentations.Xi (signedJump)

namespace GrowthFragmentationMartingales.N26

open N5 N6 N20

private noncomputable def driverBirthSize (y : Path) (s : ℝ≥0) : ℝ :=
  Real.exp (Function.leftLim y s) * (1 - Real.exp (signedJump y s))

private theorem negJump_eventTime_eq_mul {α x : ℝ} {y : Path} {l : ℝ≥0∞}
    (hy : IsCadlag y) (hx : 0 < x) {s : ℝ≥0} (hs : 0 < s) (hsl : (s : ℝ≥0∞) < l)
    (hj : signedJump y s < 0) :
    negJump (cellProcess α x y l) (eventTime α x y s) = x * driverBirthSize y s := by
  rw [negJump_eventTime hy hx hs hsl, ite_eq_left hj, driverBirthSize, mul_assoc]

private theorem isRankedNegJump_eventTime_iff {α x z : ℝ} {y : Path} {l : ℝ≥0∞}
    (hy : IsCadlag y) (hx : 0 < x) (hz : 0 < z) {s : ℝ≥0} (hs : 0 < s)
    (hsl : (s : ℝ≥0∞) < l) (hj : signedJump y s < 0) (j : ℕ) :
    IsRankedNegJump (cellProcess α x y l) j (eventTime α x y s) ↔
    IsRankedNegJump (cellProcess α z y l) j (eventTime α z y s) := by
  let B : Set ℝ≥0 := {r | 0 < r ∧ (r : ℝ≥0∞) < l ∧ signedJump y r < 0 ∧
    (driverBirthSize y s < driverBirthSize y r ∨ (driverBirthSize y r = driverBirthSize y s ∧ s < r))}
  have he (a : ℝ) (ha : 0 < a) :
      {t | negJump (cellProcess α a y l) (eventTime α a y s) < negJump (cellProcess α a y l) t ∨
        (negJump (cellProcess α a y l) t = negJump (cellProcess α a y l) (eventTime α a y s) ∧
          eventTime α a y s < t)} = eventTime α a y '' B := by
    have hpos := (negJump_eventTime_pos_iff (α := α) hy ha hs hsl).mpr hj
    have hc (r : ℝ≥0) (hr : 0 < r) (hrl : (r : ℝ≥0∞) < l) (hrj : signedJump y r < 0) :
        (negJump (cellProcess α a y l) (eventTime α a y s) <
            negJump (cellProcess α a y l) (eventTime α a y r) ∨
          (negJump (cellProcess α a y l) (eventTime α a y r) =
            negJump (cellProcess α a y l) (eventTime α a y s) ∧ eventTime α a y s < eventTime α a y r)) ↔
          (driverBirthSize y s < driverBirthSize y r ∨
            (driverBirthSize y r = driverBirthSize y s ∧ s < r)) := by
      rw [negJump_eventTime_eq_mul hy ha hs hsl hj, negJump_eventTime_eq_mul hy ha hr hrl hrj,
        mul_lt_mul_iff_right₀ ha, (mul_right_injective₀ ha.ne').eq_iff]
      rw [(eventTime_strictMono hy ha).lt_iff_lt]
    ext t
    constructor
    · intro ht
      have ht' : 0 < negJump (cellProcess α a y l) t :=
        ht.elim (fun h => hpos.trans h) (fun h => h.1.symm ▸ hpos)
      have ht0 : 0 < t := by
        by_contra! h
        rw [le_antisymm h zero_le, negJump_zero] at ht'
        exact lt_irrefl _ ht'
      obtain ⟨r, hr, hrl, hrj, rfl⟩ := exists_eventTime_of_negJump_pos hy ha ht0 ht'
      exact ⟨r, ⟨hr, hrl, hrj, (hc r hr hrl hrj).mp ht⟩, rfl⟩
    · rintro ⟨r, ⟨hr, hrl, hrj, hc'⟩, rfl⟩
      exact (hc r hr hrl hrj).mpr hc'
  unfold IsRankedNegJump
  rw [he x hx, he z hz, (eventTime_strictMono hy hx).injective.encard_image,
    (eventTime_strictMono hy hz).injective.encard_image,
    negJump_eventTime_pos_iff hy hx hs hsl, negJump_eventTime_pos_iff hy hz hs hsl]

/-- Starting size multiplies the daughter masses and preserves their ranks. -/
theorem negJumpSize_cellProcess_eq_mul {α x : ℝ} {y : Path} {l : ℝ≥0∞}
    (hy : IsCadlag y) (hx : 0 ≤ x) (j : ℕ) :
    negJumpSize (cellProcess α x y l) j = x * negJumpSize (cellProcess α 1 y l) j := by
  classical
  rcases hx.eq_or_lt with rfl | hx
  · have h : ¬∃ t, IsRankedNegJump (cellProcess α 0 y l) j t := by
      rintro ⟨t, ht⟩
      have hz : cellProcess α 0 y l = 0 := by ext a; simp [cellProcess]
      simpa [hz, negJump] using ht.1
    simp [negJumpSize, h]
  have hex (a : ℝ) (ha : 0 < a) {t : ℝ≥0} (ht : IsRankedNegJump (cellProcess α a y l) j t) :
      ∃ s : ℝ≥0, 0 < s ∧ (s : ℝ≥0∞) < l ∧ signedJump y s < 0 ∧ eventTime α a y s = t := by
    apply exists_eventTime_of_negJump_pos hy ha _ ht.1
    by_contra! h
    have hj := ht.1
    rw [le_antisymm h zero_le, negJump_zero] at hj
    exact lt_irrefl _ hj
  by_cases h : ∃ t, IsRankedNegJump (cellProcess α x y l) j t
  · obtain ⟨t, ht⟩ := h
    obtain ⟨s, hs, hsl, hj, rfl⟩ := hex x hx ht
    have h1 := (isRankedNegJump_eventTime_iff hy hx zero_lt_one hs hsl hj j).mp ht
    rw [negJumpSize_of_rank ht, negJumpSize_of_rank h1, negJump_eventTime_eq_mul hy hx hs hsl hj,
      negJump_eventTime_eq_mul hy zero_lt_one hs hsl hj, one_mul]
  · have h1 : ¬∃ t, IsRankedNegJump (cellProcess α 1 y l) j t := by
      rintro ⟨t, ht⟩
      obtain ⟨s, hs, hsl, hj, rfl⟩ := hex 1 zero_lt_one ht
      exact h ⟨_, (isRankedNegJump_eventTime_iff hy hx zero_lt_one hs hsl hj j).mpr ht⟩
    simp [negJumpSize, h, h1]

theorem initialSize_nonneg {α x : ℝ} (hx : 0 ≤ x) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) (u : Ulam) :
    0 ≤ initialSize α x y l u := by
  cases u with
  | nil => exact hx
  | cons j u =>
    rcases negJumpSize_eq_zero_or_pos (cell α x y l u) j with h | h
    · simp [initialSize, h]
    · exact h.le

/-- All sizes at birth are linear in the Eve cell's initial size. -/
theorem initialSize_eq_mul {α x : ℝ} (hx : 0 ≤ x) {y : Ulam → Path} {l : Ulam → ℝ≥0∞}
    (hy : ∀ u, IsCadlag (y u)) (u : Ulam) :
    initialSize α x y l u = x * initialSize α 1 y l u := by
  induction u with
  | nil => simp [initialSize]
  | cons j u ih =>
    have he (z : ℝ) : cell α z y l u = cellProcess α (initialSize α z y l u) (y u) (l u) :=
      by cases u <;> rfl
    rw [initialSize, initialSize, he x, he 1,
      negJumpSize_cellProcess_eq_mul (hy u) (initialSize_nonneg hx y l u),
      negJumpSize_cellProcess_eq_mul (hy u) (initialSize_nonneg zero_le_one y l u), ih, mul_assoc]

end GrowthFragmentationMartingales.N26
