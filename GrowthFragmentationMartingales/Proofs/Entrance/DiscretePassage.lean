/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.FirstPassage
public import Mathlib.Probability.Independence.Integration

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N17

/-- All partial sums of the capped walk up to and including time `n` are below the barrier. -/
def belowThrough {Ω : Type*} (X : ℕ → Ω → ℝ) (a : ℝ) (n : ℕ) : Set Ω :=
  ⋂ k : Fin (n + 1), {w | (∑ j ∈ Finset.range k.val, X j w) ≤ a}

theorem mem_belowThrough {Ω : Type*} {X : ℕ → Ω → ℝ} {a : ℝ} {n : ℕ} {w : Ω} :
    w ∈ belowThrough X a n ↔ ∀ k ≤ n, (∑ j ∈ Finset.range k, X j w) ≤ a := by
  simp only [belowThrough, mem_iInter, mem_ofPred_eq, Fin.forall_iff]
  simp only [Nat.lt_succ_iff]

theorem measurableSet_belowThrough {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (a : ℝ) (n : ℕ) :
    MeasurableSet (belowThrough X a n) :=
  MeasurableSet.iInter fun _ =>
    measurableSet_le (Finset.measurable_fun_sum _ fun i _ => hX i) measurable_const

private theorem stopped_sum_le {Ω : Type*} (X : ℕ → Ω → ℝ) {a B : ℝ}
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hcap : ∀ i w, X i w ≤ B) (w : Ω) (n : ℕ) :
    (∑ i ∈ Finset.range n, (belowThrough X a i).indicator (X i) w) ≤ a + B := by
  classical
  induction n with
  | zero => simp [add_nonneg ha hB]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases hw : w ∈ belowThrough X a n
    · rw [indicator_of_mem hw]
      have hsum : (∑ i ∈ Finset.range n, (belowThrough X a i).indicator (X i) w) =
          ∑ i ∈ Finset.range n, X i w := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := (Finset.mem_range.mp hi).le
        rw [indicator_of_mem (mem_belowThrough.mpr fun k hk =>
          mem_belowThrough.mp hw k (hk.trans hi'))]
      rw [hsum]
      exact add_le_add (mem_belowThrough.mp hw n le_rfl) (hcap n w)
    · rw [indicator_of_notMem hw, add_zero]
      exact ih

/-- The expected occupation before strict passage of a capped walk is bounded
linearly in the barrier. Only independence of the current increment from the past
event is used in the stopped-sum calculation. -/
theorem tsum_belowThrough_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {a B m : ℝ}
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hm : 0 < m) (hX : ∀ i, Measurable (X i))
    (hint : ∀ i, Integrable (X i) μ) (hcap : ∀ i w, X i w ≤ B)
    (hmean : ∀ i, ∫ w in belowThrough X a i, X i w ∂μ = m * μ.real (belowThrough X a i)) :
    (∑' i, μ (belowThrough X a i)) ≤ ENNReal.ofReal ((a + B) / m) := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum' Finset.range (fun s => ⟨s.sup id + 1,
    fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))⟩)]
  apply iSup_le
  intro n
  let A := belowThrough X a
  have hAi : ∀ i, Integrable ((A i).indicator (X i)) μ :=
    fun i => (hint i).indicator (measurableSet_belowThrough hX a i)
  have hle : (∫ w, ∑ i ∈ Finset.range n, (A i).indicator (X i) w ∂μ) ≤ a + B := by
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
      integral_mono (integrable_finsetSum _ fun i _ => hAi i) (integrable_const (a + B))
        (fun w => stopped_sum_le X ha hB hcap w n)
  rw [integral_finsetSum _ (fun i _ => hAi i)] at hle
  have he (i : ℕ) : (∫ w, (A i).indicator (X i) w ∂μ) = m * μ.real (A i) :=
    (integral_indicator (measurableSet_belowThrough hX a i)).trans (hmean i)
  simp_rw [he] at hle
  rw [← Finset.mul_sum] at hle
  have hsum : (∑ i ∈ Finset.range n, μ (A i)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hsum, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hm).mpr (by simpa [A, measureReal_def, mul_comm] using hle))

/-- If the capped walk is bounded above by the integer skeleton, the continuous
passage time is bounded by the walk's occupation before passage. -/
theorem upperPassage_le_tsum_belowThrough {Ω : Type*} (X : ℕ → Ω → ℝ) (w : Ω)
    (a : ℝ) (y : Path) (hcmp : ∀ n : ℕ, (∑ j ∈ Finset.range n, X j w) ≤ y n) :
    upperPassage a y ≤ ∑' i, (belowThrough X a i).indicator (fun _ => (1 : ℝ≥0∞)) w := by
  classical
  let A := belowThrough X a
  let f (i : ℕ) := (A i).indicator (fun _ => (1 : ℝ≥0∞)) w
  have hprefix (n : ℕ) (hn : ∀ i < n, w ∈ A i) : (n : ℝ≥0∞) ≤ ∑' i, f i := by
    have hs : (∑ i ∈ Finset.range n, f i) = n := by
      have he (i : ℕ) (hi : i ∈ Finset.range n) : f i = 1 :=
        indicator_of_mem (hn i (Finset.mem_range.mp hi)) _
      rw [Finset.sum_congr rfl he]
      simp
    rw [← hs]
    exact ENNReal.sum_le_tsum _
  by_cases h : ∃ n, w ∉ A n
  · have hn := Nat.find_spec h
    obtain ⟨k, hk, hka⟩ : ∃ k ≤ Nat.find h, a < ∑ j ∈ Finset.range k, X j w := by
      simpa only [A, mem_belowThrough, not_forall, not_le, exists_prop] using hn
    have hτ := upperPassage_le_of_lt (hka.trans_le (hcmp k))
    refine hτ.trans (le_trans ?_ (hprefix (Nat.find h) fun i hi => ?_))
    · exact_mod_cast hk
    · by_contra hn'
      exact (Nat.find_min h hi) hn'
  · have ht : (∑' i, f i) = ⊤ := by
      by_contra htop
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt htop
      exact hn.not_ge (hprefix n fun i _ => by simpa using not_exists.mp h i)
    exact ht ▸ le_top

/-- Expected continuous passage time inherits the capped-walk occupation bound. -/
theorem lintegral_upperPassage_le_of_capped_walk {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {a B m : ℝ} {y : Ω → Path}
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hm : 0 < m) (hX : ∀ i, Measurable (X i))
    (hint : ∀ i, Integrable (X i) μ) (hcap : ∀ i w, X i w ≤ B)
    (hmean : ∀ i, ∫ w in belowThrough X a i, X i w ∂μ = m * μ.real (belowThrough X a i))
    (hcmp : ∀ w (n : ℕ), (∑ j ∈ Finset.range n, X j w) ≤ y w n) :
    (∫⁻ w, upperPassage a (y w) ∂μ) ≤ ENNReal.ofReal ((a + B) / m) := by
  refine (lintegral_mono fun w => upperPassage_le_tsum_belowThrough X w a (y w) (hcmp w)).trans ?_
  rw [lintegral_tsum (fun i => (measurable_const.indicator (measurableSet_belowThrough hX a i)).aemeasurable)]
  simp_rw [lintegral_indicator_const (measurableSet_belowThrough hX a _), one_mul]
  exact tsum_belowThrough_le μ ha hB hm hX hint hcap hmean

end GrowthFragmentationMartingales.N17
