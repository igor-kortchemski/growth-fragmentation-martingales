/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.DiscretePassage
public import GrowthFragmentationMartingales.Proofs.Entrance.Shift
public import GrowthFragmentationMartingales.Proofs.L32.DriverLaw

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N17

private theorem abs_min_le_abs {x b : ℝ} (hb : 0 ≤ b) : |min x b| ≤ |x| := by
  rcases le_total x b with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, abs_of_nonneg hb, abs_of_nonneg (hb.trans h)]
    exact h

private theorem exists_cap_positive_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : Measurable X) (hi : Integrable X μ) (hm : 0 < ∫ w, X w ∂μ) :
    ∃ B : ℝ, 0 ≤ B ∧ 0 < ∫ w, min (X w) B ∂μ := by
  have ht : Tendsto (fun n : ℕ => ∫ w, min (X w) n ∂μ) atTop (𝓝 (∫ w, X w ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun w => |X w|)
      (fun n => (hX.min measurable_const).aestronglyMeasurable) hi.abs
      (fun n => ae_of_all _ (fun w => by
        rw [Real.norm_eq_abs]
        exact abs_min_le_abs (Nat.cast_nonneg n))) ?_
    apply ae_of_all
    intro w
    apply tendsto_const_nhds.congr'
    exact ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (X w)).mono
      fun _ hn => (min_eq_left hn).symm
  obtain ⟨n, hn⟩ := (ht.eventually (Ioi_mem_nhds hm)).exists
  exact ⟨n, Nat.cast_nonneg n, hn⟩

noncomputable def cappedIncrement (B : ℝ) (y : Path) (n : ℕ) : ℝ :=
  min (y (n + 1) - y n) B

/-- The event determined by the capped integer walk through time `n` is independent
of a measurable observation of the centered driver after `n`. -/
theorem indepFun_belowThrough_future {Ω : Type*} [MeasurableSpace Ω] {c : Characteristics}
    {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞} (hy : IsDriver c y ζ μ)
    (a B : ℝ) (n : ℕ) {F : Path → ℝ} (hF : Measurable F) :
    IndepFun ((belowThrough (fun i w => cappedIncrement B (y w) i) a n).indicator
      (fun _ => (1 : ℝ))) (fun w => F (fun t => y w (n + t) - y w n)) μ := by
  classical
  let G (p : Iic (n : ℝ≥0) → ℝ) (i : ℕ) :=
    if hi : i < n then
      min (p ⟨(i + 1 : ℕ), by
        change ((i + 1 : ℕ) : ℝ≥0) ≤ n
        exact_mod_cast (Nat.succ_le_of_lt hi)⟩ -
        p ⟨i, by
          change (i : ℝ≥0) ≤ n
          exact_mod_cast hi.le⟩) B
    else 0
  have hm (i : ℕ) : Measurable (fun p => G p i) := by
    by_cases hi : i < n
    · simp only [G, dite_eq_left hi]
      exact ((measurable_pi_apply (X := fun _ : Iic (n : ℝ≥0) => ℝ) _).sub
        (measurable_pi_apply _)).min measurable_const
    · simp only [G, dite_eq_right hi]
      exact measurable_const
  let A := belowThrough (fun i p => G p i) a n
  have hA := measurableSet_belowThrough hm a n
  have he (w : Ω) : (fun t : Iic (n : ℝ≥0) => y w t) ∈ A ↔
      w ∈ belowThrough (fun i w => cappedIncrement B (y w) i) a n := by
    rw [mem_belowThrough, mem_belowThrough]
    refine forall_congr' fun k => forall_congr' fun hk => ?_
    have hsum : (∑ i ∈ Finset.range k, G (fun t => y w t) i) =
        ∑ i ∈ Finset.range k, cappedIncrement B (y w) i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hin := (Finset.mem_range.mp hi).trans_le hk
      simp [G, hin, cappedIncrement, Nat.cast_add]
    rw [hsum]
  have hAi : Measurable (A.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hA
  have hi := (N4.indepFun_process_shift hy (n : ℝ≥0)).comp hAi hF
  apply hi.congr
  · apply ae_of_all
    intro w
    by_cases hw : w ∈ belowThrough (fun i w => cappedIncrement B (y w) i) a n
    · rw [Function.comp_apply, indicator_of_mem ((he w).mpr hw), indicator_of_mem hw]
    · rw [Function.comp_apply, indicator_of_notMem (fun h => hw ((he w).mp h)),
        indicator_of_notMem hw]
  · exact ae_of_all _ fun _ => rfl

/-- A positive finite mean gives a bound linear in the barrier for the expected driver
passage time. The constants can be chosen independently of the barrier. -/
theorem exists_lin_upperPassage_bound {Ω : Type*} [MeasurableSpace Ω]
    {c : Characteristics} {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) (hi : Integrable (fun w => y w 1) μ)
    (hmean : 0 < ∫ w, y w 1 ∂μ) :
    ∃ B m : ℝ, 0 ≤ B ∧ 0 < m ∧ ∀ a : ℝ, 0 ≤ a →
      (∫⁻ w, upperPassage a (y w) ∂μ) ≤ ENNReal.ofReal ((a + B) / m) := by
  let _ := hy.isProbabilityMeasure
  obtain ⟨B, hB, hBm⟩ := exists_cap_positive_mean (hy.measurable 1) hi hmean
  let m := ∫ w, min (y w 1) B ∂μ
  let X (i : ℕ) (w : Ω) := cappedIncrement B (y w) i
  have hX (i : ℕ) : Measurable (X i) :=
    ((hy.measurable _).sub (hy.measurable _)).min measurable_const
  have hdist (i : ℕ) : IdentDistrib (fun w => min (y w 1) B) (X i) μ μ := by
    have hy' := N4.isDriver_shift hy (i : ℝ≥0)
    have hD : IdentDistrib y (fun w t => y w (i + t) - y w i) μ μ :=
      ⟨(measurable_pi_iff.mpr hy.measurable).aemeasurable,
        (measurable_pi_iff.mpr hy'.measurable).aemeasurable, N6.driverPathLaw_eq hy hy'⟩
    exact hD.comp ((measurable_pi_apply 1).min measurable_const)
  have hcapi : Integrable (fun w => min (y w 1) B) μ :=
    hi.abs.mono' ((hy.measurable 1).min measurable_const).aestronglyMeasurable
      (ae_of_all _ fun w => by simpa only [Real.norm_eq_abs] using abs_min_le_abs (x := y w 1) hB)
  refine ⟨B, m, hB, hBm, fun a ha => ?_⟩
  apply lintegral_upperPassage_le_of_capped_walk μ ha hB hBm hX
    (fun i => (hdist i).integrable_iff.mp hcapi) (fun _ _ => min_le_right _ _)
  · intro i
    let A := belowThrough X a i
    have hA := measurableSet_belowThrough hX a i
    have hI := indepFun_belowThrough_future hy a B i
      (F := fun f => min (f 1) B) ((measurable_pi_apply 1).min measurable_const)
    have he (w : Ω) : A.indicator (fun _ => (1 : ℝ)) w * X i w = A.indicator (X i) w := by
      by_cases hw : w ∈ A <;> simp [hw]
    have hprod := hI.integral_fun_mul_eq_mul_integral
      (μ := μ) ((measurable_const.indicator hA).aestronglyMeasurable) (hX i).aestronglyMeasurable
    change (∫ w, A.indicator (fun _ => (1 : ℝ)) w * X i w ∂μ) =
      (∫ w, A.indicator (fun _ => (1 : ℝ)) w ∂μ) * ∫ w, X i w ∂μ at hprod
    simp_rw [he] at hprod
    rw [integral_indicator hA, integral_indicator_const 1 hA, ← (hdist i).integral_eq,
      smul_eq_mul, mul_one] at hprod
    simpa only [A, m, mul_comm] using hprod
  · intro w n
    induction n with
    | zero => simp [hy.zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have hcap : X n w ≤ y w (n + 1) - y w n := min_le_left _ _
      linarith

end GrowthFragmentationMartingales.N17
