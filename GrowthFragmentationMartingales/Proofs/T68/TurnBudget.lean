/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

public section

open MeasureTheory Set

namespace GrowthFragmentationMartingales.T68

/-- The reciprocal clock error is bounded by the sum of the normalized turn
length errors, the accumulated within-turn reciprocal variation, and the
unfinished turn. Here one completed turn contributes height `heightUnit`. -/
theorem accumulated_turn_clock_error
    {f : ℝ → ℝ} {a : ℕ → ℝ} {t heightUnit coefficient : ℝ}
    (hmon : Monotone a) (h0 : a 0 = 0) {n : ℕ} (ht : a n ≤ t)
    (hc : 0 ≤ coefficient) (hint : IntervalIntegrable f volume 0 t)
    (v E : ℕ → ℝ) (M : ℝ)
    (hvar : ∀ i < n, ∀ s ∈ Ioc (a i) (a (i+1)), |f s - v i| ≤ E i)
    (hrest : ∀ s ∈ Ioc (a n) t, |f s| ≤ M) :
    |(n : ℝ) * heightUnit - coefficient * (∫ s in (0:ℝ)..t, f s)| ≤
      (∑ i ∈ Finset.range n, |heightUnit - coefficient * ((a (i+1)-a i) * v i)|) +
        coefficient * ((∑ i ∈ Finset.range n, (a (i+1)-a i) * E i) + (t-a n)*M) := by
  have hseg (i : ℕ) (hi : i < n) :
      IntervalIntegrable f volume (a i) (a (i+1)) := by
    have H := hmon (Nat.le_succ i)
    refine hint.mono_set ?_
    rw [uIcc_of_le H, uIcc_of_le (h0 ▸ (hmon (Nat.zero_le n)).trans ht)]
    exact Icc_subset_Icc (h0 ▸ hmon (Nat.zero_le i)) ((hmon hi).trans ht)
  have han : 0 ≤ a n := h0 ▸ hmon (Nat.zero_le n)
  have hleft : IntervalIntegrable f volume 0 (a n) :=
    hint.mono_set (by rw [uIcc_of_le han, uIcc_of_le (han.trans ht)]; exact Icc_subset_Icc_right ht)
  have hright : IntervalIntegrable f volume (a n) t :=
    hint.mono_set (by rw [uIcc_of_le ht, uIcc_of_le (han.trans ht)]; exact Icc_subset_Icc_left han)
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals hseg
  rw [h0] at hsplit
  have hsum : (∫ s in (0:ℝ)..t, f s) =
      (∑ i ∈ Finset.range n, ∫ s in a i..a (i+1), f s) + ∫ s in a n..t, f s := by
    rw [hsplit, intervalIntegral.integral_add_adjacent_intervals hleft hright]
  let I (i : ℕ) := ∫ s in a i..a (i+1), f s
  let R (i : ℕ) := (a (i+1)-a i) * v i
  have hnorm (i : ℕ) (hi : i < n) : |I i - R i| ≤ (a (i+1)-a i) * E i := by
    have hle := hmon (Nat.le_succ i)
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a i) (b := a (i+1)) (f := fun s => f s - v i) (C := E i) (by
        intro s hs
        rw [Real.norm_eq_abs]
        exact hvar i hi s ((uIoc_of_le hle).symm ▸ hs))
    rw [intervalIntegral.integral_sub (hseg i hi) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)] at H
    simpa only [I, R, mul_comm (E i)] using H
  have hend : |∫ s in a n..t, f s| ≤ (t-a n)*M := by
    have H := intervalIntegral.norm_integral_le_of_norm_le_const (a := a n) (b := t) (f := f)
      (C := M) (by intro s hs; rw [Real.norm_eq_abs]; exact hrest s ((uIoc_of_le ht).symm ▸ hs))
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht), mul_comm M] using H
  have hbridge : (n : ℝ) * heightUnit - coefficient * (∫ s in (0:ℝ)..t, f s) =
      (∑ i ∈ Finset.range n, (heightUnit - coefficient * R i)) +
        coefficient * ((∑ i ∈ Finset.range n, (R i - I i)) - ∫ s in a n..t, f s) := by
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
    dsimp only [I]
    ring
  rw [hbridge]
  apply (abs_add_le ..).trans
  gcongr
  · exact Finset.abs_sum_le_sum_abs _ _
  · rw [abs_mul, abs_of_nonneg hc]
    gcongr
    apply (abs_sub _ _).trans
    gcongr
    · apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_sub_comm]
      exact hnorm i (Finset.mem_range.mp hi)

/-- On a compact live interval, a successful turn bounds reciprocal
variation by the relative window divided by the size floor. Failed turns
are charged only their duration times the reciprocal size floor. -/
theorem accumulated_turn_clock_error_of_window
    {u : ℝ → ℝ} {a : ℕ → ℝ} {t heightUnit coefficient floor δ : ℝ}
    (hmon : Monotone a) (h0 : a 0 = 0) {n : ℕ} (ht : a n ≤ t)
    (hc : 0 ≤ coefficient) (hfloor : 0 < floor) (hδ : 0 ≤ δ)
    (hint : IntervalIntegrable (fun s => 1 / u s) volume 0 t)
    (x : ℕ → ℝ) (good : ℕ → Prop) [DecidablePred good]
    (hsize : ∀ s ∈ Ioc (0 : ℝ) t, floor ≤ u s)
    (hx : ∀ i < n, floor ≤ x i)
    (hwin : ∀ i < n, good i → ∀ s ∈ Ioc (a i) (a (i+1)), |u s / x i - 1| ≤ δ) :
    |(n : ℝ) * heightUnit - coefficient * (∫ s in (0:ℝ)..t, 1 / u s)| ≤
      (∑ i ∈ Finset.range n, |heightUnit - coefficient * ((a (i+1)-a i) * (1 / x i))|) +
        coefficient * ((δ / floor) * a n +
          (∑ i ∈ (Finset.range n).filter (fun i => ¬ good i), (a (i+1)-a i) / floor) +
          (t-a n) * (1 / floor)) := by
  let E (i : ℕ) := if good i then δ / floor else 1 / floor
  have inv_le (y : ℝ) (hy : floor ≤ y) : 1 / y ≤ 1 / floor :=
    one_div_le_one_div_of_le hfloor hy
  have hvar (i : ℕ) (hi : i < n) (s : ℝ) (hs : s ∈ Ioc (a i) (a (i+1))) :
      |1 / u s - 1 / x i| ≤ E i := by
    have hu := hsize s ⟨(h0 ▸ hmon (Nat.zero_le i)).trans_lt hs.1,
      hs.2.trans ((hmon (Nat.succ_le_of_lt hi)).trans ht)⟩
    have hup := hfloor.trans_le hu
    have hxp := hfloor.trans_le (hx i hi)
    by_cases h : good i
    · have he : 1 / u s - 1 / x i = - (u s / x i - 1) / u s := by
        field_simp [hup.ne', hxp.ne']
        ring
      rw [show E i = δ / floor from ite_eq_left h, he, abs_div, abs_neg, abs_of_pos hup]
      exact (div_le_div_of_nonneg_right (hwin i hi h s hs) hup.le).trans
        (div_le_div_of_nonneg_left hδ hfloor hu)
    · rw [show E i = 1 / floor from ite_eq_right h, abs_sub_le_iff]
      exact ⟨sub_le_self _ (by positivity) |>.trans (inv_le _ hu),
        sub_le_self _ (by positivity) |>.trans (inv_le _ (hx i hi))⟩
  have hrest (s : ℝ) (hs : s ∈ Ioc (a n) t) : |1 / u s| ≤ 1 / floor := by
    have hu := hsize s ⟨(h0 ▸ hmon (Nat.zero_le n)).trans_lt hs.1, hs.2⟩
    rw [abs_of_pos (one_div_pos.mpr (hfloor.trans_le hu))]
    exact inv_le _ hu
  refine (accumulated_turn_clock_error hmon h0 ht hc hint (fun i => 1 / x i) E
    (1 / floor) hvar hrest).trans ?_
  gcongr
  calc
    _ ≤ ∑ i ∈ Finset.range n, ((a (i+1)-a i) * (δ / floor) +
        if ¬ good i then (a (i+1)-a i) / floor else 0) := by
      apply Finset.sum_le_sum
      intro i _
      have hlen : 0 ≤ a (i+1)-a i := sub_nonneg.mpr (hmon (Nat.le_succ i))
      by_cases hg : good i
      · simp [E,hg]
      · simp [E,hg,div_eq_mul_inv]
        exact mul_nonneg hlen (mul_nonneg hδ (inv_nonneg.mpr hfloor.le))
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_mul, Finset.sum_range_sub,
        h0, sub_zero, mul_comm (a n)]

end GrowthFragmentationMartingales.T68
