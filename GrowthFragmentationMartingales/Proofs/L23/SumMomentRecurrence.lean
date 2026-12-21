/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L23.WeightedMoments

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GrowthFragmentationMartingales.N19

private theorem rpow_add_le_perturbed (x y : ℝ≥0∞) {δ : ℝ≥0∞} (hδ : δ ≠ 0) (hδ' : δ ≠ ⊤)
    {t : ℝ} (ht : 0 ≤ t) :
    (x + y) ^ t ≤ (1 + δ) ^ t * x ^ t + (1 + δ⁻¹) ^ t * y ^ t := by
  by_cases h : y ≤ δ * x
  · have hh : x + y ≤ (1 + δ) * x := by rw [add_mul, one_mul]; exact add_le_add_right h _
    rw [← ENNReal.mul_rpow_of_nonneg _ _ ht]
    exact (ENNReal.rpow_le_rpow hh ht).trans le_self_add
  · have hh : x ≤ δ⁻¹ * y := by
      rw [← ENNReal.mul_le_mul_iff_right hδ hδ', ← mul_assoc, ENNReal.mul_inv_cancel hδ hδ', one_mul]
      exact le_of_not_ge h
    have hh' : x + y ≤ (1 + δ⁻¹) * y := by rw [add_mul, one_mul, add_comm y]; exact add_le_add_left hh _
    calc
      _ ≤ ((1 + δ⁻¹) * y) ^ t := ENNReal.rpow_le_rpow hh' ht
      _ = (1 + δ⁻¹) ^ t * y ^ t := ENNReal.mul_rpow_of_nonneg _ _ ht
      _ ≤ _ := le_add_self

open scoped Classical in
private theorem rpow_tsum_le_perturbed {ι : Type*} (x : ι → ℝ≥0∞)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) (hδ' : δ ≠ ⊤) {r : ℝ} (hr : 1 < r) :
    (∑' i, x i) ^ r ≤
      (1 + δ) ^ (r - 1) * (∑' i, x i ^ r) +
        (1 + δ⁻¹) ^ (r - 1) * ∑' i, x i * (∑' j, if j = i then 0 else x j) ^ (r - 1) := by
  let S := ∑' i, x i
  have ht := sub_nonneg.mpr hr.le
  have he (z : ℝ≥0∞) : z * z ^ (r - 1) = z ^ r := by
    calc
      _ = z ^ (1 : ℝ) * z ^ (r - 1) := by rw [ENNReal.rpow_one]
      _ = _ := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one ht, show (1 : ℝ) + (r - 1) = r by ring]
  calc
    _ = ∑' i, x i * S ^ (r - 1) := (ENNReal.tsum_mul_right.trans (he S)).symm
    _ ≤ _ := by
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun i => ?_
      let H := ∑' j, if j = i then 0 else x j
      have hh : S = x i + H := ENNReal.tsum_eq_add_tsum_ite (f := x) i
      rw [hh]
      calc
        _ ≤ x i * ((1 + δ) ^ (r - 1) * x i ^ (r - 1) +
            (1 + δ⁻¹) ^ (r - 1) * H ^ (r - 1)) :=
          mul_le_mul_right (rpow_add_le_perturbed _ _ hδ hδ' ht) _
        _ = _ := by
          rw [mul_add, mul_left_comm (x i) ((1 + δ) ^ (r - 1)), he,
            mul_left_comm (x i) ((1 + δ⁻¹) ^ (r - 1))]

private theorem indepFun_weighted_other {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] [DecidableEq ι]
    {μ : Measure Ω} {b : ι → Ω → ℝ≥0∞} (hb : ∀ i, Measurable (b i))
    (hind : iIndepFun b μ) (a : ι → ℝ≥0∞) (i : ι) :
    IndepFun (b i) (fun w => ∑' j, if j = i then 0 else a j * b j w) μ := by
  classical
  let T : Set ι := {i}ᶜ
  have hd : Disjoint ({i} : Set ι) T := disjoint_compl_right
  have hi := hind.indepFun_set ({i} : Set ι) T hd hb
  let F (d : T → ℝ≥0∞) := ∑' j : T, a j.1 * d j
  have hF : Measurable F := Measurable.tsum fun j => (measurable_pi_apply j).const_mul _
  have he (w : Ω) : F (fun j => b j.1 w) = ∑' j, if j = i then 0 else a j * b j w := by
    unfold F
    rw [tsum_subtype T (fun j => a j * b j w)]
    apply tsum_congr fun j => ?_
    by_cases h : j = i <;> simp [T, Set.indicator, h]
  have hh : IndepFun (b i) (fun w => F (fun j => b j.1 w)) μ := hi.comp
    (measurable_pi_apply (⟨i, mem_singleton i⟩ : ({i} : Set ι))) hF
  simpa only [he] using hh

/-- The expected mixed contribution uses a first moment at the distinguished index and
a moment of order one less on the independent remainder. -/
theorem lintegral_indep_weighted_mixed_le {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : ι → Ω → ℝ≥0∞}
    (hb : ∀ i, Measurable (b i)) (hind : iIndepFun b μ) (a : ι → ℝ≥0∞)
    {r : ℝ} (hr : 1 < r) (hmean : ∀ i, (∫⁻ w, b i w ∂μ) = 1)
    {K : ℝ≥0∞} (hK : 1 ≤ K)
    (hsmall : 1 < r - 1 → ∀ i, (∫⁻ w, b i w ^ (r - 1) ∂μ) ≤ K) :
    (∫⁻ w, ∑' i, a i * b i w *
      (∑' j, if j = i then 0 else a j * b j w) ^ (r - 1) ∂μ) ≤ (∑' i, a i) ^ r * K := by
  classical
  let A (i : ι) (w : Ω) := a i * b i w
  let H (i : ι) (w : Ω) := ∑' j, if j = i then 0 else A j w
  let D := ∑' i, a i
  have ht : 0 < r - 1 := sub_pos.mpr hr
  have hH (i : ι) : Measurable (H i) := Measurable.tsum fun j => by
    by_cases hji : j = i
    · simp [A, hji]
    · simpa only [A, hji, ite_false] using (hb j).const_mul (a j)
  have hpart (i : ι) : (∫⁻ w, H i w ^ (r - 1) ∂μ) ≤ D ^ (r - 1) * K := by
    rcases le_or_gt (r - 1) 1 with hlow | hhigh
    · have hJ := ENNReal.lintegral_mul_norm_pow_le (μ := μ) (hH i).aemeasurable
        (aemeasurable_const (b := (1 : ℝ≥0∞))) ht.le (sub_nonneg.mpr hlow)
        (add_sub_cancel _ _)
      simp only [ENNReal.one_rpow, mul_one, lintegral_const, MeasureTheory.measure_univ] at hJ
      have hsum : (∫⁻ w, H i w ∂μ) ≤ D := by
        calc
          _ ≤ ∫⁻ w, ∑' j, A j w ∂μ := lintegral_mono fun w =>
            ENNReal.tsum_le_tsum fun j => by split_ifs <;> simp
          _ = D := by
            rw [lintegral_tsum (fun j => ((hb j).const_mul (a j)).aemeasurable)]
            simp only [lintegral_const_mul _ (hb _), hmean, mul_one, D]
      exact hJ.trans ((ENNReal.rpow_le_rpow hsum ht.le).trans (by simpa using
        (mul_le_mul_right hK (D ^ (r - 1)))))
    · let c (j : ι) : ℝ≥0∞ := if j = i then 0 else a j
      have hc : (∑' j, c j) ≤ D := ENNReal.tsum_le_tsum fun j => by unfold c; split_ifs <;> simp
      have hzero (w : Ω) : H i w = ∑' j, c j * b j w := by
        apply tsum_congr
        intro j
        by_cases hj : j = i <;> simp [hj, A, c]
      simp_rw [hzero]
      have hle := lintegral_rpow_weighted_sum_le (μ := μ)
        (a := fun j _ => c j) (b := b) hhigh (fun _ => measurable_const) hb (hsmall hhigh)
        (fun j => indepFun_const_left _ (b j))
      simp only [lintegral_const, measure_univ, mul_one] at hle
      exact hle.trans (by rw [mul_comm K]; exact mul_le_mul_left (ENNReal.rpow_le_rpow hc ht.le) K)
  change (∫⁻ w, ∑' i, A i w * H i w ^ (r - 1) ∂μ) ≤ D ^ r * K
  rw [lintegral_tsum (f := fun i w => A i w * H i w ^ (r - 1))
    (fun i => (((hb i).const_mul (a i)).mul ((hH i).pow_const _)).aemeasurable)]
  have hbnd (i : ι) : (∫⁻ w, A i w * H i w ^ (r - 1) ∂μ) ≤ a i * (D ^ (r - 1) * K) := by
    have hi := (indepFun_weighted_other hb hind a i).comp
      (measurable_id.const_mul (a i)) (measurable_id.pow_const (r - 1))
    rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
      ((hb i).const_mul (a i)).aemeasurable ((hH i).pow_const _).aemeasurable hi]
    change (∫⁻ w, a i * b i w ∂μ) * _ ≤ _
    rw [lintegral_const_mul _ (hb i), hmean i, mul_one]
    exact mul_le_mul_right (hpart i) (a i)
  refine (ENNReal.tsum_le_tsum hbnd).trans_eq ?_
  rw [ENNReal.tsum_mul_right, ← mul_assoc]
  congr 1
  change D * D ^ (r - 1) = D ^ r
  calc
    _ = D ^ (1 : ℝ) * D ^ (r - 1) := by rw [ENNReal.rpow_one]
    _ = _ := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one ht.le, show (1 : ℝ) + (r - 1) = r by ring]

/-- A moment bound for an independent weighted sum with a leading coefficient that can be chosen
arbitrarily close to one. The second term uses only moments of order at most the preceding order
and the means of the marks. -/
theorem lintegral_rpow_indep_weighted_sum_le {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : ι → Ω → ℝ≥0∞}
    (hb : ∀ i, Measurable (b i)) (hind : iIndepFun b μ) (a : ι → ℝ≥0∞)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) (hδ' : δ ≠ ⊤) {r : ℝ} (hr : 1 < r)
    (hmean : ∀ i, (∫⁻ w, b i w ∂μ) = 1) {M K : ℝ≥0∞} (hK : 1 ≤ K)
    (hlarge : ∀ i, (∫⁻ w, b i w ^ r ∂μ) ≤ M)
    (hsmall : 1 < r - 1 → ∀ i, (∫⁻ w, b i w ^ (r - 1) ∂μ) ≤ K) :
    (∫⁻ w, (∑' i, a i * b i w) ^ r ∂μ) ≤
      (1 + δ) ^ (r - 1) * ((∑' i, a i ^ r) * M) +
      (1 + δ⁻¹) ^ (r - 1) * ((∑' i, a i) ^ r * K) := by
  classical
  let A (i : ι) (w : Ω) := a i * b i w
  let H (i : ι) (w : Ω) := ∑' j, if j = i then 0 else A j w
  let D := ∑' i, a i
  have hH (i : ι) : Measurable (H i) := Measurable.tsum fun j => by
    by_cases hji : j = i
    · simp [A, hji]
    · simpa only [A, hji, ite_false] using (hb j).const_mul (a j)
  have hfirst : (∫⁻ w, ∑' i, A i w ^ r ∂μ) ≤ (∑' i, a i ^ r) * M := by
    rw [lintegral_tsum (fun i => (((hb i).const_mul (a i)).pow_const r).aemeasurable),
      ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun i => ?_
    simp only [ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans hr.le)]
    rw [lintegral_const_mul _ ((hb i).pow_const _)]
    exact mul_le_mul_right (hlarge i) _
  have hsecond := lintegral_indep_weighted_mixed_le hb hind a hr hmean hK hsmall
  have hpoint (w : Ω) := rpow_tsum_le_perturbed (A · w) hδ hδ' hr
  refine (lintegral_mono hpoint).trans ?_
  have hA' : Measurable (fun w => ∑' i, A i w ^ r) :=
    Measurable.tsum fun i => ((hb i).const_mul (a i)).pow_const _
  have hH' : Measurable (fun w => ∑' i, A i w * H i w ^ (r - 1)) :=
    Measurable.tsum fun i => ((hb i).const_mul (a i)).mul ((hH i).pow_const _)
  rw [lintegral_add_left (hA'.const_mul _), lintegral_const_mul _ hA', lintegral_const_mul _ hH']
  exact add_le_add (mul_le_mul_right hfirst _) (mul_le_mul_right hsecond _)

end GrowthFragmentationMartingales.N19
