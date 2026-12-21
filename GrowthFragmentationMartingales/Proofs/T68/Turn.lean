/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.StrongLaw

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace GrowthFragmentationMartingales.T68

/-- The nonnegative continuation of the perimeter cap permits an unrestricted reference walk. -/
@[expose] noncomputable def turnRemainder (p : ℕ) (walk consumption : ℕ → ℝ) : ℕ → ℝ
  | 0 => 2 * p
  | n + 1 => min (max 0 (2 * ((p : ℝ) + walk (n + 1))))
      (max 0 (turnRemainder p walk consumption n - consumption n))

/-- The sum before step `n`. -/
@[expose] def partialSum (x : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, x i

theorem turnRemainder_bounds (p : ℕ) (walk consumption : ℕ → ℝ)
    (hC : ∀ i, 0 ≤ consumption i) {N : ℕ} {E : ℝ} (hE : 0 ≤ E)
    (hW : ∀ n ≤ N, -E ≤ 2 * walk n) (n : ℕ) (hn : n ≤ N) :
    max 0 (2 * p - partialSum consumption n - E) ≤ turnRemainder p walk consumption n ∧
      turnRemainder p walk consumption n ≤ max 0 (2 * p - partialSum consumption n) := by
  induction n with
  | zero =>
    simp only [turnRemainder, partialSum, Finset.range_zero, Finset.sum_empty, sub_zero]
    have hp : (0 : ℝ) ≤ 2 * p := by positivity
    exact ⟨max_le hp (by linarith), le_max_right ..⟩
  | succ n ih =>
    obtain ⟨hl, hu⟩ := ih (Nat.le_of_succ_le hn)
    have hS (i : ℕ) : 0 ≤ partialSum consumption i :=
      Finset.sum_nonneg fun j _ => hC j
    rw [turnRemainder, partialSum, Finset.sum_range_succ]
    change max 0 (2 * p - (partialSum consumption n + consumption n) - E) ≤ _ ∧
      _ ≤ max 0 (2 * p - (partialSum consumption n + consumption n))
    constructor
    · apply le_min
      · apply max_le_max le_rfl
        linarith [hW (n + 1) hn, hS n, hC n]
      · apply max_le_max le_rfl
        linarith [(le_max_right 0 (2 * (p : ℝ) - partialSum consumption n - E)).trans hl]
    · apply (min_le_right _ _).trans
      apply max_le (le_max_left ..)
      refine (sub_le_sub_right hu _).trans ?_
      rw [← max_sub_sub_right]
      exact max_le ((sub_nonpos.mpr (hC n)).trans (le_max_left ..))
        (by simpa only [sub_add_eq_sub_sub] using
          (le_max_right 0 (2 * (p : ℝ) - (partialSum consumption n + consumption n))))

private theorem turnRemainder_nonneg (p : ℕ) (walk consumption : ℕ → ℝ) (n : ℕ) :
    0 ≤ turnRemainder p walk consumption n := by
  cases n with
  | zero => simp [turnRemainder]
  | succ n => simp [turnRemainder]

private theorem turnRemainder_at_end (p : ℕ) (walk consumption : ℕ → ℝ)
    (hC : ∀ n, 1 ≤ consumption n) : turnRemainder p walk consumption (2 * p) = 0 := by
  have h (n : ℕ) : turnRemainder p walk consumption n ≤ max 0 (2 * (p : ℝ) - n) := by
    induction n with
    | zero => simp [turnRemainder]
    | succ n ih =>
      rw [turnRemainder, Nat.cast_succ]
      apply (min_le_right _ _).trans
      apply max_le (le_max_left ..)
      refine ((sub_le_sub_right ih _).trans_eq (max_sub_sub_right _ _ _).symm).trans ?_
      apply max_le
      · exact (by linarith [hC n] : 0 - consumption n ≤ 0).trans (le_max_left ..)
      · exact (by linarith [hC n] : 2 * (p : ℝ) - n - consumption n ≤
          2 * (p : ℝ) - (n + 1)).trans (le_max_right ..)
  refine le_antisymm ?_ (turnRemainder_nonneg p walk consumption _)
  simpa using h (2 * p)

/-- The first time the low part of the continuing cycle is empty. -/
noncomputable def turnTime (p : ℕ) (walk consumption : ℕ → ℝ)
    (hC : ∀ n, 1 ≤ consumption n) : ℕ :=
  Nat.find (show ∃ n, turnRemainder p walk consumption n = 0 from
    ⟨2 * p, turnRemainder_at_end p walk consumption hC⟩)

theorem turnTime_le (p : ℕ) (walk consumption : ℕ → ℝ) (hC : ∀ n, 1 ≤ consumption n) :
    turnTime p walk consumption hC ≤ 2 * p := by
  unfold turnTime
  exact Nat.find_min' _ (turnRemainder_at_end p walk consumption hC)

theorem turnTime_spec (p : ℕ) (walk consumption : ℕ → ℝ)
    (hC : ∀ n, 1 ≤ consumption n) : turnRemainder p walk consumption (turnTime p walk consumption hC) = 0 := by
  unfold turnTime
  exact Nat.find_spec (show ∃ n : ℕ, turnRemainder p walk consumption n = 0 from
    ⟨2 * p, turnRemainder_at_end p walk consumption hC⟩)

theorem turnTime_le_of_remainder_eq_zero (p : ℕ) (walk consumption : ℕ → ℝ)
    (hC : ∀ n, 1 ≤ consumption n) {n : ℕ} (hn : turnRemainder p walk consumption n = 0) :
    turnTime p walk consumption hC ≤ n := by
  unfold turnTime
  exact Nat.find_min' _ hn

/-- A Cesàro limit controls all partial sums up to twice the starting perimeter scale. -/
theorem eventually_uniform_error {S : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun n : ℕ => S n / n) atTop (𝓝 a)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : ℕ in atTop, ∀ n ≤ 2 * p, |S n - a * n| ≤ δ * p := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h (δ / 2) (by positivity))
  let B := ∑ i ∈ Finset.range (N + 1), |S i - a * i|
  have hB : ∀ᶠ p : ℕ in atTop, B / δ ≤ (p : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (B / δ))
  filter_upwards [hB] with p hp n hn
  by_cases hnN : n < N + 1
  · have hsmall : |S n - a * n| ≤ B :=
      Finset.single_le_sum (fun i _ => abs_nonneg (S i - a * i)) (Finset.mem_range.mpr hnN)
    exact hsmall.trans (by linarith [(div_le_iff₀ hδ).mp hp])
  · have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have he := hN n (by omega)
    rw [Real.dist_eq, abs_sub_comm (S n / n) a, sub_div' hnpos.ne', abs_div, abs_of_pos hnpos] at he
    have hn' : (n : ℝ) ≤ 2 * p := by exact_mod_cast hn
    calc
      _ ≤ δ / 2 * n := ((div_lt_iff₀ hnpos).mp (by rwa [abs_sub_comm] at he)).le
      _ ≤ δ * p := by nlinarith

/-- The uniform bounds on the perimeter and consumption imply the one-turn limit pathwise. -/
theorem tendsto_turnTime {walk consumption : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hC : ∀ i, 1 ≤ consumption i)
    (hW : Tendsto (fun n : ℕ => walk n / n) atTop (𝓝 0))
    (hS : Tendsto (fun n : ℕ => partialSum consumption n / n) atTop (𝓝 a)) :
    Tendsto (fun p : ℕ => (turnTime p walk consumption hC : ℝ) / p) atTop (𝓝 (2 / a)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε * a / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hW' : Tendsto (fun n : ℕ => (2 * walk n) / n) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc] using hW.const_mul 2
  have hbig : ∀ᶠ p : ℕ in atTop, 2 / ε ≤ (p : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 / ε))
  filter_upwards [eventually_gt_atTop (0 : ℕ), hbig,
    eventually_uniform_error hW' hδ, eventually_uniform_error hS hδ] with p hp hlarge hw hs
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  let t := turnTime p walk consumption hC
  have ht : t ≤ 2 * p := turnTime_le p walk consumption hC
  have hex : ∃ n, turnRemainder p walk consumption n = 0 :=
    ⟨2 * p, turnRemainder_at_end p walk consumption hC⟩
  have hz : turnRemainder p walk consumption t = 0 := Nat.find_spec hex
  have htpos : 0 < t := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh, turnRemainder] at hz
    linarith
  have hprev : t - 1 < t := by omega
  have hpast : turnRemainder p walk consumption (t - 1) ≠ 0 := Nat.find_min hex hprev
  have hbound := turnRemainder_bounds p walk consumption (fun n => zero_le_one.trans (hC n))
    (N := 2 * p) (E := δ * p) (by positivity) (fun n hn => by
      simpa using (abs_le.mp (hw n hn)).1)
  have hl := (hbound t ht).1
  rw [hz] at hl
  have hu := (hbound (t - 1) (by omega)).2
  have hr : 0 < turnRemainder p walk consumption (t - 1) :=
    lt_of_le_of_ne (turnRemainder_nonneg p walk consumption _) hpast.symm
  have hbefore : partialSum consumption (t - 1) < 2 * p := by
    by_contra! hge
    rw [max_eq_left (sub_nonpos.mpr hge)] at hu
    exact (not_lt_of_ge hu) hr
  have hst := (abs_le.mp (hs t ht)).2
  have hsp := (abs_le.mp (hs (t - 1) (by omega))).1
  have hpred : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hpred] at hsp
  have hlo : 2 - 2 * δ ≤ a * ((t : ℝ) / p) := by
    rw [← mul_div_assoc a (t : ℝ) (p : ℝ), le_div_iff₀ hp']
    nlinarith [le_trans (le_max_right 0 _) hl]
  have hhi : a * ((t : ℝ) / p) < 2 + δ + a / p := by
    rw [← mul_div_assoc a (t : ℝ) (p : ℝ), div_lt_iff₀ hp', add_mul, div_mul_cancel₀ _ hp'.ne']
    nlinarith
  have hinv : 1 / (p : ℝ) ≤ ε / 2 := by
    apply (div_le_iff₀ hp').2
    linarith [(div_le_iff₀ hε).mp hlarge]
  have hhi' : (t : ℝ) / p - 2 / a < ε := by
    apply (sub_lt_iff_lt_add).2
    apply (mul_lt_mul_iff_right₀ ha).mp
    rw [mul_add, show a * (2 / a) = 2 by field_simp]
    rw [show a / (p : ℝ) = a * (1 / p) by ring] at hhi
    dsimp [δ] at hhi
    nlinarith [mul_le_mul_of_nonneg_left hinv ha.le]
  have hlo' : -ε < (t : ℝ) / p - 2 / a := by
    apply (lt_sub_iff_add_lt).2
    apply (mul_lt_mul_iff_right₀ ha).mp
    rw [mul_add, show a * (2 / a) = 2 by field_simp]
    dsimp [δ] at hlo
    nlinarith [mul_pos hε ha]
  exact (abs_lt.mpr ⟨hlo', hhi'⟩ : |(t : ℝ) / p - 2 / a| < ε)

/-- The reference clock theorem for centered iid increments and iid consumption.
The two sequences may depend on one another. -/
theorem ae_tendsto_turnTime {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X C : ℕ → Ω → ℝ) (hC : ∀ w i, 1 ≤ C i w)
    (hXi : Integrable (X 0) μ) (hCi : Integrable (C 0) μ)
    (hXind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hCind : Pairwise fun i j => IndepFun (C i) (C j) μ)
    (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hCid : ∀ i, IdentDistrib (C i) (C 0) μ μ)
    (hmean : ∫ w, X 0 w ∂μ = 0) {a : ℝ} (ha : 0 < a) (ha' : ∫ w, C 0 w ∂μ = a) :
    ∀ᵐ w ∂μ, Tendsto (fun p : ℕ =>
      (turnTime p (partialSum fun i => X i w) (fun i => C i w) (hC w) : ℝ) / p)
      atTop (𝓝 (2 / a)) := by
  filter_upwards [strong_law_ae_real X hXi hXind hXid,
    strong_law_ae_real C hCi hCind hCid] with w hw hc
  rw [hmean] at hw
  rw [ha'] at hc
  exact tendsto_turnTime ha (hC w) hw hc

theorem measurable_turnTime {Ω : Type*} [MeasurableSpace Ω] (p : ℕ)
    (walk consumption : ℕ → Ω → ℝ) (hw : ∀ n, Measurable (walk n))
    (hc : ∀ n, Measurable (consumption n)) (hC : ∀ w i, 1 ≤ consumption i w) :
    Measurable (fun w => turnTime p (fun n => walk n w) (fun n => consumption n w) (hC w)) := by
  have hr (n : ℕ) : Measurable (fun w =>
      turnRemainder p (fun i => walk i w) (fun i => consumption i w) n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      simp only [turnRemainder]
      fun_prop
  unfold turnTime
  exact measurable_find _ (fun n => measurableSet_eq_fun (hr n) measurable_const)

theorem tendstoInMeasure_turnTime {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X C : ℕ → Ω → ℝ) (hC : ∀ w i, 1 ≤ C i w)
    (hXm : ∀ i, Measurable (X i)) (hCm : ∀ i, Measurable (C i))
    (hXi : Integrable (X 0) μ) (hCi : Integrable (C 0) μ)
    (hXind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hCind : Pairwise fun i j => IndepFun (C i) (C j) μ)
    (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hCid : ∀ i, IdentDistrib (C i) (C 0) μ μ)
    (hmean : ∫ w, X 0 w ∂μ = 0) {a : ℝ} (ha : 0 < a) (ha' : ∫ w, C 0 w ∂μ = a) :
    TendstoInMeasure μ (fun p : ℕ => fun w =>
      (turnTime p (partialSum fun i => X i w) (fun i => C i w) (hC w) : ℝ) / p)
      atTop (fun _ => 2 / a) := by
  apply tendstoInMeasure_of_tendsto_ae ?_
    (ae_tendsto_turnTime X C hC hXi hCi hXind hCind hXid hCid hmean ha ha')
  intro p
  have hm := measurable_turnTime p (fun n w => partialSum (fun i => X i w) n) C
    (fun n => by unfold partialSum; exact Finset.measurable_sum _ (fun i _ => hXm i)) hCm hC
  have hcast : Measurable (fun n : ℕ => (n : ℝ)) := measurable_of_countable _
  exact ((hcast.comp hm).div measurable_const).aestronglyMeasurable

/-- The perimeter of the centered reference walk stays within a relative window
over the whole possible duration of a turn. -/
theorem ae_eventually_perimeter_window {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : ℕ → Ω → ℝ) (hi : Integrable (X 0) μ)
    (hind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hc : ∫ w, X 0 w ∂μ = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ w ∂μ, ∀ᶠ p : ℕ in atTop, ∀ n ≤ 2 * p,
      |partialSum (fun i => X i w) n| ≤ δ * p := by
  filter_upwards [strong_law_ae_real X hi hind hid] with w hw
  rw [hc] at hw
  simpa only [zero_mul, sub_zero, partialSum] using eventually_uniform_error hw hδ

/-- In a perimeter window of relative width one quarter, a gluing that returns
to the window has a unique largest daughter. -/
theorem largest_of_window {p u v : ℝ} (hp : 0 < p)
    (hu : |u - p| ≤ p / 4) (hv : |v - p| ≤ p / 4) :
    u - 1 - v < v := by
  linarith [(abs_le.mp hu).2, (abs_le.mp hv).1]

/-- The path density from multiplying the perimeter ratios in the distinguished-cycle
transitions depends only on the two endpoint perimeters. -/
theorem prod_perimeter_ratios (P : ℕ → ℕ) (weight : ℕ → ℝ) (N : ℕ)
    (h : ∀ i ≤ N, weight (P i) ≠ 0) :
    (∏ i ∈ Finset.range N, weight (P (i + 1)) / weight (P i)) =
      weight (P N) / weight (P 0) := by
  induction N with
  | zero => simp [h 0 le_rfl]
  | succ N ih =>
    rw [Finset.prod_range_succ, ih (fun i hi => h i (by omega))]
    field_simp [h 0 (Nat.zero_le _), h N (by omega)]

end GrowthFragmentationMartingales.T68
