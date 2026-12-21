/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L23.DefectMoments

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N19

/-- A mean-one family with strictly subcritical power sum has two distinct
positive terms with positive probability. -/
theorem exists_positive_pair_of_subcritical {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ℕ → Ω → ℝ≥0∞}
    (hA : ∀ j, Measurable (A j)) {s : ℝ} (hs : 1 < s)
    (hmean : (∫⁻ w, ∑' j, A j w ∂μ) = 1)
    (hsub : (∫⁻ w, ∑' j, A j w ^ s ∂μ) < 1) :
    ∃ i j : ℕ, i ≠ j ∧ 0 < μ {w | 0 < A i w ∧ 0 < A j w} := by
  classical
  by_contra! h
  have hno : ∀ᵐ w ∂μ, ∀ i j : ℕ, i ≠ j → ¬ (0 < A i w ∧ 0 < A j w) := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases hij : i = j
    · exact ae_of_all _ (fun _ h' => (h' hij).elim)
    · have hzero : μ {w | 0 < A i w ∧ 0 < A j w} = 0 := nonpos_iff_eq_zero.mp (h i j hij)
      have he : ∀ᵐ w ∂μ, ¬ (0 < A i w ∧ 0 < A j w) :=
        ae_iff.mpr (by simpa only [not_not] using hzero)
      exact he.mono fun _ hw _ => hw
  have he : (fun w => (∑' j, A j w) ^ s) =ᵐ[μ] fun w => ∑' j, A j w ^ s := by
    filter_upwards [hno] with w hw
    by_cases hpos : ∃ i, 0 < A i w
    · obtain ⟨i, hi⟩ := hpos
      have hz (j : ℕ) (hj : j ≠ i) : A j w = 0 :=
        nonpos_iff_eq_zero.mp (not_lt.mp fun hj' => hw j i hj ⟨hj', hi⟩)
      rw [tsum_eq_single i (fun j hj => hz j hj), tsum_eq_single i (fun j hj => by
        rw [hz j hj, ENNReal.zero_rpow_of_pos (zero_lt_one.trans hs)])]
    · have hz (i : ℕ) : A i w = 0 := nonpos_iff_eq_zero.mp (not_lt.mp (fun hi => hpos ⟨i, hi⟩))
      simp [hz, ENNReal.zero_rpow_of_pos (zero_lt_one.trans hs)]
  have hs0 := zero_lt_one.trans hs
  have hi : s⁻¹ + (1 - s⁻¹) = 1 := by ring
  have hm : Measurable (fun w => ∑' j, A j w) := Measurable.tsum hA
  have hj := ENNReal.lintegral_mul_norm_pow_le (μ := μ)
    (hm.pow_const s).aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
    (inv_nonneg.mpr hs0.le) (sub_nonneg.mpr (inv_le_one_of_one_le₀ hs.le)) hi
  simp only [ENNReal.one_rpow, mul_one, lintegral_const, MeasureTheory.measure_univ,
    ← ENNReal.rpow_mul, mul_inv_cancel₀ hs0.ne', ENNReal.rpow_one] at hj
  rw [hmean, lintegral_congr_ae he] at hj
  exact (not_le_of_gt (by simpa using ENNReal.rpow_lt_rpow hsub (inv_pos.mpr hs0))) hj

/-- Independent unit marks preserve positive probability of an identified pair
of positive weights. -/
theorem positive_pair_prod {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {D : Measure ℝ≥0∞} [IsProbabilityMeasure D] (hD : 0 < D (Ioi 0))
    {A : ℕ → Ω → ℝ≥0∞} {i j : ℕ} (hij : i ≠ j)
    (hA : 0 < μ {w | 0 < A i w ∧ 0 < A j w}) :
    let Q := μ.prod (Measure.infinitePi fun _ : ℕ => D)
    let X (j : ℕ) (v : Ω × (ℕ → ℝ≥0∞)) := A j v.1 * v.2 j
    0 < Q {v | 0 < X i v ∧ 0 < X j v} := by
  let P := Measure.infinitePi (fun _ : ℕ => D)
  let E := {w | 0 < A i w ∧ 0 < A j w}
  let U := (fun z : ℕ → ℝ≥0∞ => (z i, z j)) ⁻¹' (Ioi 0 ×ˢ Ioi 0)
  have hU : 0 < P U := by
    rw [← Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
      (measurableSet_Ioi.prod measurableSet_Ioi), Measure.infinitePi_map_eval_prod hij, Measure.prod_prod]
    exact CanonicallyOrderedAdd.mul_pos.mpr ⟨hD, hD⟩
  refine (show 0 < (μ.prod P) (E ×ˢ U) by
    rw [Measure.prod_prod]
    exact CanonicallyOrderedAdd.mul_pos.mpr ⟨hA, hU⟩).trans_le (measure_mono ?_)
  rintro v ⟨⟨hi, hj⟩, hvi, hvj⟩
  exact ⟨CanonicallyOrderedAdd.mul_pos.mpr ⟨hi, hvi⟩, CanonicallyOrderedAdd.mul_pos.mpr ⟨hj, hvj⟩⟩

end GrowthFragmentationMartingales.N19
