/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace GrowthFragmentationMartingales.N28

/-- A nonnegative nonincreasing function with an integrated superlinear
dissipation bound decays polynomially. Only the interval inequality obtained
by bounding the integrand below by its value at the right endpoint is needed. -/
theorem exists_power_decay_of_dissipation {u : ℝ → ℝ} (hu : Antitone u)
    (hu₀ : ∀ t, 0 ≤ u t) {c p : ℝ} (hc : 0 < c) (hp : 0 < p)
    (hstep : ∀ s t : ℝ, 0 < s → s ≤ t → c * (t - s) * u t ^ (1 + p) ≤ u s) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ≥ 1, u t ≤ C * t ^ (-1 / p) := by
  let a := 1 / p
  let L := (2 : ℝ) ^ (a * (1 + p)) / c
  let K := max 1 (max (u 1) (L ^ a))
  let v (t : ℝ) := t ^ a * u t
  have ha : 0 < a := one_div_pos.mpr hp
  have hp' : 0 < 1 + p := by positivity
  have hap : a * p = 1 := one_div_mul_cancel hp.ne'
  have hex : a * (1 + p) = a + 1 := by linarith [mul_add a 1 p]
  have hL : 0 < L := by dsimp [L]; positivity
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hLk : L ≤ K ^ p := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hL.le a)
      ((le_max_right (u 1) (L ^ a)).trans (le_max_right 1 _)) hp.le
    rwa [← Real.rpow_mul hL.le, hap, Real.rpow_one] at h
  have hrec (s : ℝ) (hs : 0 < s) : v (2 * s) ^ (1 + p) ≤ L * v s := by
    have hstep' : u (2 * s) ^ (1 + p) ≤ u s / (c * s) := by
      apply (le_div_iff₀ (mul_pos hc hs)).mpr
      simpa only [show 2 * s - s = s by ring, mul_comm (u (2 * s) ^ (1 + p)) (c * s)]
        using hstep s (2 * s) hs (by linarith)
    change ((2 * s) ^ a * u (2 * s)) ^ (1 + p) ≤ L * v s
    rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (hu₀ _), ← Real.rpow_mul (by positivity),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hs.le]
    refine mul_le_mul_of_nonneg_left hstep' (by positivity) |>.trans_eq ?_
    have he : s ^ (a * (1 + p)) = s ^ a * s := by rw [hex, Real.rpow_add hs, Real.rpow_one]
    rw [he]
    change (2 : ℝ) ^ (a * (1 + p)) * (s ^ a * s) * (u s / (c * s)) =
      ((2 : ℝ) ^ (a * (1 + p)) / c) * (s ^ a * u s)
    field_simp [hc.ne', hs.ne']
  have hgrid (n : ℕ) : v ((2 : ℝ) ^ n) ≤ K := by
    induction n with
    | zero =>
      simpa only [pow_zero, v, Real.one_rpow, one_mul] using
        (le_max_left (u 1) (L ^ a)).trans (le_max_right 1 (max (u 1) (L ^ a)))
    | succ n ih =>
      rw [pow_succ']
      apply (Real.rpow_le_rpow_iff (mul_nonneg (Real.rpow_nonneg (by positivity) _) (hu₀ _))
        hK.le hp').mp
      calc
        _ ≤ L * v ((2 : ℝ) ^ n) := hrec _ (by positivity)
        _ ≤ L * K := mul_le_mul_of_nonneg_left ih hL.le
        _ ≤ K ^ p * K := mul_le_mul_of_nonneg_right hLk hK.le
        _ = K ^ (1 + p) := by rw [add_comm, Real.rpow_add hK, Real.rpow_one]
  refine ⟨K * (2 : ℝ) ^ a, mul_pos hK (Real.rpow_pos_of_pos (by norm_num) _), fun t ht => ?_⟩
  have hEx : ∃ n : ℕ, t < (2 : ℝ) ^ n := pow_unbounded_of_one_lt t one_lt_two
  have hN : Nat.find hEx ≠ 0 := by
    intro hz
    have hN := Nat.find_spec hEx
    exact ht.not_gt (by simpa only [hz, pow_zero] using hN)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hN
  have hLower : (2 : ℝ) ^ n ≤ t := le_of_not_gt (Nat.find_min hEx (by rw [hn]; exact Nat.lt_succ_self _))
  have hUpper : t < 2 * (2 : ℝ) ^ n := by
    have hh := Nat.find_spec hEx
    rwa [hn, pow_succ'] at hh
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hva : t ^ a * u t ≤ K * 2 ^ a := by
    calc
      _ ≤ (2 * (2 : ℝ) ^ n) ^ a * u ((2 : ℝ) ^ n) :=
        mul_le_mul (Real.rpow_le_rpow ht₀.le hUpper.le ha.le) (hu hLower) (hu₀ _) (by positivity)
      _ = 2 ^ a * v ((2 : ℝ) ^ n) := by
        change _ = 2 ^ a * (((2 : ℝ) ^ n) ^ a * u ((2 : ℝ) ^ n))
        rw [Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
      _ ≤ _ := by rw [mul_comm K]; exact mul_le_mul_of_nonneg_left (hgrid n) (by positivity)
  have htPow : 0 < t ^ a := Real.rpow_pos_of_pos ht₀ _
  have h : u t ≤ K * 2 ^ a / t ^ a := (le_div_iff₀ htPow).2 (by
    rw [mul_comm]
    exact hva)
  have he : -a = -1 / p := by simp [a, neg_div]
  simpa only [div_eq_mul_inv, ← Real.rpow_neg ht₀.le, he] using h

end GrowthFragmentationMartingales.N28
