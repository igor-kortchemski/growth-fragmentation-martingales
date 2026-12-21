/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GrowthFragmentationMartingales.T68

/-- Uniform probability bounds for bounded one-turn errors control their
accumulated absolute error. Independence between turns is unnecessary. -/
theorem measure_average_turn_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) (error : ℕ → Ω → ℝ≥0∞)
    (hm : ∀ i, Measurable (error i)) {M δ ρ ε : ℝ≥0∞}
    (hM : ∀ i < N, ∀ w, error i w ≤ M)
    (hρ : ∀ i < N, μ {w | δ < error i w} ≤ ρ)
    (hε : ε ≠ 0) (hε' : ε ≠ ∞) :
    μ {w | ε ≤ (∑ i ∈ Finset.range N, error i w) / (N : ℝ≥0∞)} ≤ (δ + M * ρ) / ε := by
  let G (i : ℕ) := {w | δ < error i w}
  have hg (i : ℕ) : MeasurableSet (G i) := measurableSet_lt measurable_const (hm i)
  have he (i : ℕ) (hi : i < N) : (∫⁻ w, error i w ∂μ) ≤ δ + M * ρ := by
    calc
      _ ≤ ∫⁻ w, δ + (G i).indicator (fun _ => M) w ∂μ := by
        apply lintegral_mono
        intro w
        change error i w ≤ δ + (G i).indicator (fun _ => M) w
        by_cases h : w ∈ G i
        · rw [indicator_of_mem h]
          exact (hM i hi w).trans (le_add_of_nonneg_left bot_le)
        · rw [indicator_of_notMem h, add_zero]
          exact le_of_not_gt h
      _ = δ + M * μ (G i) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_const (hg i)]
      _ ≤ δ + M * ρ := by gcongr; exact hρ i hi
  have hs : Measurable (fun w => ∑ i ∈ Finset.range N, error i w) :=
    Finset.measurable_sum _ fun i _ => hm i
  refine (meas_ge_le_lintegral_div (hs.div_const (N : ℝ≥0∞)).aemeasurable hε hε').trans ?_
  gcongr
  calc
    _ = (∑ i ∈ Finset.range N, ∫⁻ w, error i w ∂μ) / (N : ℝ≥0∞) := by
      simp only [div_eq_mul_inv]
      rw [lintegral_mul_const _ hs, lintegral_finsetSum _ (fun i _ => hm i)]
    _ ≤ (∑ _i ∈ Finset.range N, (δ + M * ρ)) / (N : ℝ≥0∞) :=
      by gcongr with i hi; exact he i (Finset.mem_range.mp hi)
    _ = δ + M * ρ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, mul_comm, mul_div_assoc,
        ENNReal.div_self (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N), mul_one]

/-- Under a law for each initial perimeter, the average bounded error
vanishes in probability if the uniform error threshold and its exceptional
probability tend to zero. The same estimate controls all partial sums. -/
theorem tendsto_average_turn_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) [∀ p, IsProbabilityMeasure (μ p)] (N : ℕ → ℕ)
    (error : ℕ → ℕ → Ω → ℝ≥0∞) (hm : ∀ p i, Measurable (error p i))
    {M : ℝ≥0∞} (hMtop : M ≠ ⊤)
    (hM : ∀ p i, i < N p → ∀ w, error p i w ≤ M)
    (δ ρ : ℕ → ℝ≥0∞) (hδ : Tendsto δ atTop (𝓝 0)) (hρ : Tendsto ρ atTop (𝓝 0))
    (hbad : ∀ p i, i < N p → μ p {w | δ p < error p i w} ≤ ρ p)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) (hε' : ε ≠ ⊤) :
    Tendsto (fun p => μ p {w | ε ≤ (∑ i ∈ Finset.range (N p), error p i w) / (N p : ℝ≥0∞)})
      atTop (𝓝 0) := by
  have H := hδ.add (ENNReal.Tendsto.const_mul hρ (Or.inr hMtop))
  have H' := ENNReal.Tendsto.div_const H (Or.inr hε)
  simp only [mul_zero, add_zero, ENNReal.zero_div] at H'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H'
    (fun p => bot_le) (fun p => ?_)
  by_cases hn : N p = 0
  · simp [hn, hε]
  · exact measure_average_turn_error (Nat.pos_of_ne_zero hn) (error p) (hm p) (hM p) (hbad p) hε hε'

/-- Completing `N` turns in a short time forces more than half of
them to be shorter than the prescribed lower duration. -/
theorem short_turns_of_exceeding_budget (duration : ℕ → ℕ) {N L horizon : ℕ}
    (hfit : (∑ i ∈ Finset.range N, duration i) ≤ horizon)
    (hbudget : 2 * horizon < L * N) :
    N < 2 * ((Finset.range N).filter (fun i => duration i < L)).card := by
  let short := (Finset.range N).filter (fun i => duration i < L)
  let long := (Finset.range N).filter (fun i => ¬ duration i < L)
  have hc : short.card + long.card = N := by
    simpa only [Finset.card_range] using
      (Finset.card_filter_add_card_filter_not (s := Finset.range N) (fun i => duration i < L))
  have hs : L * long.card ≤ horizon := calc
    _ = ∑ _i ∈ long, L := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ long, duration i :=
      Finset.sum_le_sum (fun i hi => le_of_not_gt (Finset.mem_filter.mp hi).2)
    _ ≤ ∑ i ∈ Finset.range N, duration i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := hfit
  change N < 2 * short.card
  by_contra hn
  have H := Nat.mul_le_mul_left L (show N ≤ 2 * long.card by omega)
  rw [← Nat.mul_assoc, Nat.mul_comm L 2, Nat.mul_assoc] at H
  exact (not_le_of_gt hbudget) (H.trans (Nat.mul_le_mul_left 2 hs))

/-- A uniform short-turn probability bounds the chance of overrunning
the turn budget on the whole horizon. This uses the first `N` turns
and requires no independence. -/
theorem measure_turn_budget_overrun {Ω T : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N L horizon : ℕ} (hN : 0 < N)
    (turns : Ω → T → ℕ) (duration : ℕ → Ω → ℕ)
    (hfit : ∀ w t, N ≤ turns w t → (∑ i ∈ Finset.range N, duration i w) ≤ horizon)
    (hbudget : 2 * horizon < L * N)
    (hm : ∀ i, MeasurableSet {w | duration i w < L}) {ρ : ℝ≥0∞}
    (hshort : ∀ i < N, μ {w | duration i w < L} ≤ ρ) :
    μ {w | ∃ t, N ≤ turns w t} ≤ 2 * ρ := by
  let error (i : ℕ) (w : Ω) : ℝ≥0∞ := if duration i w < L then 1 else 0
  have he (i : ℕ) : Measurable (error i) :=
    Measurable.ite (hm i) measurable_const measurable_const
  have he1 (i : ℕ) (w : Ω) : error i w ≤ 1 := by
    unfold error
    split <;> simp
  have hepos (i : ℕ) : {w | 0 < error i w} = {w | duration i w < L} := by
    ext w
    by_cases h : duration i w < L <;> simp [error, h]
  have h :=
    measure_average_turn_error hN error he (M := 1) (δ := 0)
      (fun i _ w => he1 i w) (fun i hi => by rw [hepos]; exact hshort i hi)
      (ε := 2⁻¹) (by simp) (by simp)
  have hrate : (0 + 1 * ρ) / (2 : ℝ≥0∞)⁻¹ = 2 * ρ := by simp [div_eq_mul_inv, mul_comm]
  rw [hrate] at h
  refine (measure_mono ?_).trans h
  rintro w ⟨t, ht⟩
  have hs := short_turns_of_exceeding_budget (fun i => duration i w) (hfit w t ht) hbudget
  have hsum : (∑ i ∈ Finset.range N, error i w) =
      (((Finset.range N).filter (fun i => duration i w < L)).card : ℝ≥0∞) := by
    simp [error]
  change (2 : ℝ≥0∞)⁻¹ ≤ (∑ i ∈ Finset.range N, error i w) / (N : ℝ≥0∞)
  rw [hsum]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))).2
  rw [mul_comm, ← div_eq_mul_inv]
  apply (ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))).2
  exact_mod_cast hs.le.trans_eq (Nat.mul_comm _ _)

/-- The probability estimate for the accumulated error holds uniformly
over random prefixes of the turn mesh, when the number of turns exceeds
the deterministic budget only on an event of vanishing mass. -/
theorem tendsto_uniform_stopped_turn_error {Ω T : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) [∀ p, IsProbabilityMeasure (μ p)] (N : ℕ → ℕ)
    (turns : ℕ → Ω → T → ℕ)
    (error : ℕ → ℕ → Ω → ℝ≥0∞) (hm : ∀ p i, Measurable (error p i))
    {M : ℝ≥0∞} (hMtop : M ≠ ⊤)
    (hM : ∀ p i, i < N p → ∀ w, error p i w ≤ M)
    (δ ρ : ℕ → ℝ≥0∞) (hδ : Tendsto δ atTop (𝓝 0)) (hρ : Tendsto ρ atTop (𝓝 0))
    (hbad : ∀ p i, i < N p → μ p {w | δ p < error p i w} ≤ ρ p)
    (hbudget : Tendsto (fun p => μ p {w | ∃ t, N p < turns p w t}) atTop (𝓝 0))
    {ε : ℝ≥0∞} (hε : ε ≠ 0) (hε' : ε ≠ ⊤) :
    Tendsto (fun p => μ p {w | ∃ t, ε ≤
      (∑ i ∈ Finset.range (turns p w t), error p i w) / (N p : ℝ≥0∞)}) atTop (𝓝 0) := by
  have havg := tendsto_average_turn_error μ N error hm hMtop hM δ ρ hδ hρ hbad hε hε'
  have H := hbudget.add havg
  rw [zero_add] at H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ => bot_le) ?_
  intro p
  refine (measure_mono ?_).trans (measure_union_le _ _)
  rintro w ⟨t, ht⟩
  by_cases hn : N p < turns p w t
  · exact Or.inl ⟨t, hn⟩
  · right
    have hs : (∑ i ∈ Finset.range (turns p w t), error p i w) ≤
        ∑ i ∈ Finset.range (N p), error p i w :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_of_not_gt hn))
        (fun _ _ _ => bot_le)
    exact ht.trans (by gcongr)

end GrowthFragmentationMartingales.T68
