/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P22.Clock
public import GrowthFragmentationMartingales.Proofs.P22.JumpMoments

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open PlanarMapsGrowthFragmentations.LampertiPath
open PlanarMapsGrowthFragmentations.Xi (jumpTimes signedJump)

namespace GrowthFragmentationMartingales.N5

variable {α x : ℝ} {y : Path} {ζ : ℝ≥0∞}

/-- At a positive live time, Lamperti's clock turns a negative driver jump into the
corresponding positive drop of the cell. -/
theorem negJump_eventTime (hy : IsCadlag y) (hx : 0 < x) {s : ℝ≥0} (hs0 : 0 < s)
    (hs : (s : ℝ≥0∞) < ζ) :
    negJump (cellProcess α x y ζ) (eventTime α x y s) =
      if signedJump y s < 0 then
        x * Real.exp (Function.leftLim y s) * (1 - Real.exp (signedJump y s)) else 0 := by
  classical
  rw [negJump, cellProcess_eventTime hy hx hs, leftLim_cellProcess_eventTime hy hx hs0 hs]
  simp only [mul_pos hx (Real.exp_pos _), true_and, mul_lt_mul_iff_right₀ hx,
    Real.exp_lt_exp, signedJump, sub_neg]
  split_ifs
  · rw [Real.exp_sub]
    field_simp [(Real.exp_pos (Function.leftLim y s)).ne']
  · rfl

theorem negJump_eventTime_pos_iff (hy : IsCadlag y) (hx : 0 < x) {s : ℝ≥0} (hs0 : 0 < s)
    (hs : (s : ℝ≥0∞) < ζ) :
    0 < negJump (cellProcess α x y ζ) (eventTime α x y s) ↔ signedJump y s < 0 := by
  rw [negJump_eventTime hy hx hs0 hs]
  split_ifs with h
  · exact iff_of_true (mul_pos (mul_pos hx (Real.exp_pos _)) (N2Shift.one_sub_exp_pos h)) h
  · exact iff_of_false (lt_irrefl _) h

/-- Each strictly positive drop of the cell comes from a strictly negative driver jump
before killing. -/
theorem exists_eventTime_of_negJump_pos (hy : IsCadlag y) (hx : 0 < x) {t : ℝ≥0}
    (ht0 : 0 < t) (hjump : 0 < negJump (cellProcess α x y ζ) t) :
    ∃ s : ℝ≥0, 0 < s ∧ (s : ℝ≥0∞) < ζ ∧ signedJump y s < 0 ∧ eventTime α x y s = t := by
  classical
  have ht : ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y ζ := by
    by_contra hn
    have hz : cellProcess α x y ζ t = 0 := by
      rw [cellProcess_eq_inverse hy hx t, ite_eq_right hn]
    simp [negJump, hz] at hjump
  let s := inverseClock (-α) y (clockScale α x * t)
  have he : eventTime α x y s = t := eventTime_inverseClock hy hx ht
  have hs0 : 0 < s := by
    apply pos_of_ne_zero
    intro hz
    rw [hz, eventTime_zero] at he
    exact ht0.ne' he.symm
  have hs : (s : ℝ≥0∞) < ζ := by
    rw [← clock_lt_lampertiTotal_iff hy]
    exact (clock_inverseClock hy (inverseClock_lt_lifetime hy ht)).symm ▸ ht
  have hj : signedJump y s < 0 :=
    (negJump_eventTime_pos_iff (α := α) hy hx hs0 hs).mp (he.symm ▸ hjump)
  exact ⟨s, hs0, hs, hj, he⟩

/-- Every finite or infinite physical-time jump-power sum is the sum over the
live driver jumps whose clock readings lie in the same time window. -/
theorem jumpPowerSum_eq_driver (hy : IsCadlag y) (hx : 0 < x) (q : ℝ) (u : ℝ≥0∞) :
    jumpPowerSum (cellProcess α x y ζ) q u =
      ENNReal.ofReal (x ^ q) * ∑' s : jumpTimes y,
        if (s.1 : ℝ≥0∞) < ζ ∧ (eventTime α x y s.1 : ℝ≥0∞) ≤ u then
          ENNReal.ofReal (Real.exp (q * Function.leftLim y s.1)) *
            negativeMarkPower q (signedJump y s.1) else 0 := by
  classical
  let X := cellProcess α x y ζ
  let A : Set ℝ≥0 := {t | 0 < t ∧ (t : ℝ≥0∞) ≤ u ∧ 0 < negJump X t}
  let B : Set (jumpTimes y) := {s | (s.1 : ℝ≥0∞) < ζ ∧
    (eventTime α x y s.1 : ℝ≥0∞) ≤ u ∧ signedJump y s.1 < 0}
  have hB (s : B) : eventTime α x y s.1.1 ∈ A := by
    have hs0 := s.1.2.1
    have hs := s.2.1
    have hpos : 0 < eventTime α x y s.1.1 := by
      simpa using eventTime_strictMono (α := α) hy hx hs0
    exact ⟨hpos, s.2.2.1, (negJump_eventTime_pos_iff hy hx hs0 hs).mpr s.2.2.2⟩
  let g (s : B) : A := ⟨eventTime α x y s.1.1, hB s⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      exact (eventTime_strictMono hy hx).injective (congrArg Subtype.val hab)
    · intro t
      obtain ⟨s, hs0, hs, hj, he⟩ := exists_eventTime_of_negJump_pos hy hx t.2.1 t.2.2.2
      let sj : jumpTimes y := ⟨s, hs0, hj.ne⟩
      have hsB : sj ∈ B := ⟨hs, by rw [he]; exact t.2.2.1, hj⟩
      exact ⟨⟨sj, hsB⟩, Subtype.ext he⟩
  let e : B ≃ A := Equiv.ofBijective g hg
  let W (s : jumpTimes y) := ENNReal.ofReal (Real.exp (q * Function.leftLim y s.1)) *
    negativeMarkPower q (signedJump y s.1)
  have hL : jumpPowerSum X q u = ∑' t : A, ENNReal.ofReal (negJump X t.1 ^ q) := by
    rw [tsum_subtype A (fun t => ENNReal.ofReal (negJump X t ^ q))]
    unfold jumpPowerSum
    apply tsum_congr
    intro t
    simp only [Set.indicator, A, mem_ofPred_eq]
  have hR : (∑' s : jumpTimes y,
      if (s.1 : ℝ≥0∞) < ζ ∧ (eventTime α x y s.1 : ℝ≥0∞) ≤ u then W s else 0) =
      ∑' s : B, W s.1 := by
    rw [tsum_subtype B]
    apply tsum_congr
    intro s
    by_cases h : (s.1 : ℝ≥0∞) < ζ ∧ (eventTime α x y s.1 : ℝ≥0∞) ≤ u
    · by_cases hj : signedJump y s.1 < 0
      · simp [B, h.1, h.2, hj]
      · simp [B, h.1, h.2, hj, W, negativeMarkPower]
    · have hn : s ∉ B := fun hs => h ⟨hs.1, hs.2.1⟩
      simp [h, hn]
  change jumpPowerSum X q u = ENNReal.ofReal (x ^ q) * _
  rw [hL, hR, ← e.tsum_eq, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro s
  change ENNReal.ofReal (negJump X (eventTime α x y s.1.1) ^ q) =
    ENNReal.ofReal (x ^ q) * W s.1
  have hj : signedJump y s.1.1 < 0 := s.2.2.2
  rw [negJump_eventTime hy hx s.1.2.1 s.2.1, ite_eq_left hj,
    Real.mul_rpow (mul_nonneg hx.le (Real.exp_pos _).le) (N2Shift.one_sub_exp_pos hj).le,
    Real.mul_rpow hx.le (Real.exp_pos _).le,
    ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg (Real.exp_pos _).le _)),
    ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _), ← mul_assoc]
  simp [negativeMarkPower, hj, Real.exp_mul, mul_comm q]

theorem jumpPowerSum_top_eq_driver (hy : IsCadlag y) (hx : 0 < x) (q : ℝ) :
    jumpPowerSum (cellProcess α x y ζ) q ⊤ =
      ENNReal.ofReal (x ^ q) * driverJumpPowerSum q y ζ ⊤ := by
  rw [jumpPowerSum_eq_driver hy hx]
  simp only [driverJumpPowerSum, le_top, and_true]

/-- The root case of `eq:berGFlem4` in physical time. -/
theorem lintegral_cell_jumpPowerSum_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} {c : Characteristics} (hξ : IsDriver c ξ ζ μ) {q : ℝ}
    (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) (hx : 0 < x) :
    (∫⁻ w, jumpPowerSum (cellProcess α x (ξ w) (ζ w)) q ⊤ ∂μ) = ENNReal.ofReal (x ^ q) := by
  calc
    _ = ∫⁻ w, ENNReal.ofReal (x ^ q) * driverJumpPowerSum q (ξ w) (ζ w) ⊤ ∂μ :=
      lintegral_congr fun w => jumpPowerSum_top_eq_driver (hξ.cadlag w) hx q
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_driverJumpPowerSum_top hξ hq hneg, mul_one]

end GrowthFragmentationMartingales.N5
