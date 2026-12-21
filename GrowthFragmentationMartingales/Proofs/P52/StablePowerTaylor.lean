/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.StablePowerCutoff
public import Mathlib.Analysis.Calculus.Taylor

public section

open Set Filter
open scoped ContDiff Topology NNReal ENNReal ZeroAtInfty
open BGW.Probability.Levy

namespace GrowthFragmentationMartingales.P52

/-- A second-derivative bound only on the jump segment controls the compensated
increment, so a moving cutoff needs bounds only away from the killing boundary. -/
theorem norm_compensated_jump_le {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {x y K : ℝ} (hK : 0 ≤ K) (hb : ∀ z ∈ uIcc x (x + y), ‖deriv (deriv f) z‖ ≤ K) :
    ‖f (x + y) - f x - deriv f x * y‖ ≤ K * y ^ 2 := by
  by_cases hy0 : y = 0
  · simp [hy0]
  have hne : x ≠ x + y := fun he => hy0 (by linarith)
  have hc1 : ContDiffOn ℝ 1 f (uIcc x (x + y)) := hf.contDiffOn.of_le (by norm_num)
  have hc2 : ContDiffOn ℝ 2 f (uIcc x (x + y)) := hf.contDiffOn.of_le (by norm_num)
  have hd : DifferentiableOn ℝ (iteratedDerivWithin 1 f (uIcc x (x + y))) (uIoo x (x + y)) :=
    (hc2.differentiableOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_uIcc hne)).mono
      uIoo_subset_uIcc_self
  obtain ⟨z, hz, he⟩ := taylor_mean_remainder_cauchy hne hc1 hd
  have hx : x ∈ uIcc x (x + y) := by simp
  have hz' : z ∈ uIcc x (x + y) := uIoo_subset_uIcc_self hz
  have hderiv : iteratedDerivWithin 1 f (uIcc x (x + y)) x = deriv f x := by
    have hh : ContDiff ℝ 1 f := hf.of_le (by norm_num)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne) hh.contDiffAt hx, iteratedDeriv_one]
  have htaylor : taylorWithinEval f 1 (uIcc x (x + y)) x (x + y) = f x + deriv f x * y := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval]
    simp only [Nat.factorial_zero, Nat.cast_one, hderiv]
    ring
  rw [htaylor] at he
  have hsecond : iteratedDerivWithin 2 f (uIcc x (x + y)) z = deriv (deriv f) z := by
    have hh : ContDiff ℝ 2 f := hf.of_le (by norm_num)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne) hh.contDiffAt hz']
    simp only [show 2 = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_zero]
  have hdist : |x + y - z| ≤ |y| := by
    calc
      _ = dist z (x + y) := by rw [Real.dist_eq, abs_sub_comm]
      _ ≤ dist x (x + y) := Real.dist_right_le_of_mem_uIcc hz'
      _ = _ := by rw [Real.dist_eq, show x - (x + y) = -y by ring, abs_neg]
  calc
    _ = ‖f (x + y) - (f x + deriv f x * y)‖ := by ring_nf
    _ = ‖iteratedDerivWithin 2 f (uIcc x (x + y)) z‖ * |x + y - z| * |y| := by
      rw [he]
      simp [Real.norm_eq_abs]
    _ ≤ K * |y| * |y| := by rw [hsecond]; gcongr; exact hb z hz'
    _ = _ := by rw [← sq_abs y]; ring

/-- Uniform local compensation for the approximating tests on a fixed positive
half-line and for jumps smaller than half its distance from zero. -/
theorem stablePowerTest_small_jump_bound {q : ℝ} (hq : q < 1) {a : ℝ} (ha : 0 < a) :
    ∃ K > 0, ∀ᶠ n in atTop, ∀ x ≥ a, ∀ y : ℝ, |y| ≤ a / 2 →
      ‖stablePowerTest q n (x + y) - stablePowerTest q n x -
        deriv (stablePowerTest q n) x * y‖ ≤ K * y ^ 2 := by
  obtain ⟨K, hK, hb⟩ := stablePowerTest_deriv_bounds hq (half_pos ha)
  refine ⟨K, hK, hb.mono fun n hn x hx y hy => ?_⟩
  have hf := (mem_levyTestSet_of_mem_levyCore _ (stablePowerTest_mem_core q n)).1
  refine norm_compensated_jump_le hf hK.le fun z hz => (hn z ?_).2
  have hmin : a / 2 ≤ min x (x + y) :=
    le_min (by linarith) (by linarith [(abs_le.mp hy).1])
  exact hmin.trans hz.1

/-- The compensated jump expression for the killed power at a positive size. -/
@[expose] noncomputable def compensatedKilledPower (q x y : ℝ) : ℝ :=
  killedPower q (x + y) - killedPower q x -
    (Icc (-1 : ℝ) 1).indicator (fun z => (q * x ^ (q - 1)) * z) y

/-- Smooth cutoff compensation converges pointwise, including jumps that cross
the killing boundary. The slope at the pre-jump size is eventually exact. -/
theorem tendsto_compensatedStablePowerTest {q : ℝ} (hq : 0 < q) {x : ℝ} (hx : 0 < x)
    (y : ℝ) :
    Tendsto (fun n => stablePowerTest q n (x + y) - stablePowerTest q n x -
      (Icc (-1 : ℝ) 1).indicator (fun z => deriv (stablePowerTest q n) x * z) y)
      atTop (𝓝 (compensatedKilledPower q x y)) := by
  have he : killedPower q =ᶠ[𝓝 x] fun z => z ^ q := by
    filter_upwards [lt_mem_nhds hx] with z hz
    simp only [killedPower, max_eq_right hz.le]
  have hs : ∀ᶠ n in atTop, deriv (stablePowerTest q n) x = q * x ^ (q - 1) :=
    (stablePowerTest_eventuallyEq (q := q) hx).mono fun n hn => by
      rw [hn.deriv_eq, he.deriv_eq, Real.deriv_rpow_const]
  have hi : ∀ᶠ n in atTop,
      (Icc (-1 : ℝ) 1).indicator (fun z => deriv (stablePowerTest q n) x * z) y =
      (Icc (-1 : ℝ) 1).indicator (fun z => (q * x ^ (q - 1)) * z) y := hs.mono fun _ h => by rw [h]
  exact ((stablePowerTest_tendsto hq (x + y)).sub (stablePowerTest_tendsto hq x)).sub
    (tendsto_const_nhds.congr' (hi.mono fun _ h => h.symm))

private theorem killedPower_jump_bound {q : ℝ} (hq : 0 < q) {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    killedPower q (x + y) ≤ (2 : ℝ) ^ q * (killedPower q x + |y| ^ q) := by
  have hh : max 0 (x + y) ≤ 2 * max x |y| := by
    refine max_le (by have := le_max_left x |y|; linarith) ?_
    linarith [le_max_left x |y|, le_max_right x |y|, le_abs_self y]
  refine (Real.rpow_le_rpow (le_max_left _ _) hh hq.le).trans ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (hx.trans (le_max_left _ _)),
    killedPower, max_eq_right hx]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
  rcases le_total |y| x with hy | hy
  · rw [max_eq_left hy]
    exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg y) _)
  · rw [max_eq_right hy]
    exact le_add_of_nonneg_left (Real.rpow_nonneg hx _)

/-- Away from the small-jump cutoff a polynomial envelope controls the smooth
compensated tests uniformly at positive surviving sizes. -/
theorem stablePowerTest_jump_tail_bound {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) {a : ℝ} (ha : 0 < a) :
    ∃ B > 0, ∀ᶠ n in atTop, ∀ x ≥ a, ∀ y : ℝ,
      ‖stablePowerTest q n (x + y) - stablePowerTest q n x -
        (Icc (-1 : ℝ) 1).indicator (fun z => deriv (stablePowerTest q n) x * z) y‖ ≤
      B * (1 + killedPower q x + |y| ^ q) := by
  obtain ⟨K, hK, hb⟩ := stablePowerTest_deriv_bounds hq.2 ha
  let B := (2 : ℝ) ^ q + K + 1
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, hb.mono fun n hn x hx y => ?_⟩
  have hterm : ‖(Icc (-1 : ℝ) 1).indicator (fun z => deriv (stablePowerTest q n) x * z) y‖ ≤ K := by
    by_cases hy : y ∈ Icc (-1 : ℝ) 1
    · rw [indicator_of_mem hy, norm_mul, Real.norm_eq_abs y]
      exact (mul_le_of_le_one_right (norm_nonneg _) (abs_le.mpr hy)).trans (hn x hx).1
    · rw [indicator_of_notMem hy, norm_zero]
      exact hK.le
  obtain ⟨hl, hh⟩ := stablePowerTest_bounds q n (x + y)
  obtain ⟨hl', hh'⟩ := stablePowerTest_bounds q n x
  have hap : 0 ≤ killedPower q x := Real.rpow_nonneg (le_max_left _ _) _
  have hay : 0 ≤ |y| ^ q := Real.rpow_nonneg (abs_nonneg _) _
  have hpow : 0 ≤ (2 : ℝ) ^ q := Real.rpow_nonneg (by norm_num) _
  calc
    _ ≤ ‖stablePowerTest q n (x + y)‖ + ‖stablePowerTest q n x‖ +
      ‖(Icc (-1 : ℝ) 1).indicator (fun z => deriv (stablePowerTest q n) x * z) y‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ ((2 : ℝ) ^ q * (killedPower q x + |y| ^ q)) + killedPower q x + K := by
      rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg hl']
      exact add_le_add (add_le_add (hh.trans (killedPower_jump_bound hq.1 (ha.le.trans hx) y)) hh') hterm
    _ ≤ _ := by
      dsimp [B]
      nlinarith [mul_nonneg hK.le hap, mul_nonneg hK.le hay]

end GrowthFragmentationMartingales.P52
