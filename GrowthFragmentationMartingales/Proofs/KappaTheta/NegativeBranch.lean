/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.KappaTheta.NegativeGamma
public import GrowthFragmentationMartingales.Proofs.KappaTheta.PositiveBranch

@[expose] public section

open MeasureTheory Set

namespace GrowthFragmentationMartingales.KappaTheta

private noncomputable def poly (x : ℝ) : ℝ := x ^ 2 * (3 - 2 * x)

private noncomputable def aVec (b q : ℝ) : Fin 6 → ℝ :=
  ![b + q + 2, b + q + 3, b + 2, b + 3, b + 4, b + 5]

private noncomputable def cVec (q : ℝ) : Fin 6 → ℝ :=
  ![3, -2, -3, 2 + 3 * q, -5 * q, 2 * q]

private theorem aVec_pos {b q : ℝ} (hb : -2 < b) (hq : 0 < b + q) (i : Fin 6) :
    0 < aVec b q i := by
  fin_cases i <;> simp [aVec] <;> linarith

private theorem cVec_sum (q : ℝ) : ∑ i, cVec q i = 0 := by
  simp [cVec, Fin.sum_univ_succ]
  ring

private theorem cVec_sum_mul (b q : ℝ) : ∑ i, cVec q i * (aVec b q i - 1) = 0 := by
  simp [aVec, cVec, Fin.sum_univ_succ]
  ring

private theorem weighted_profile {b q x : ℝ} (hx : 0 < x) :
    poly x * x ^ (b - 1) * (x ^ q - 1 + q * x * (1 - x)) =
      ∑ i, cVec q i * x ^ (aVec b q i - 1) := by
  simp only [poly, aVec, cVec, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero]
  rw [show b + q + 2 - 1 = (b - 1) + q + (2 : ℝ) by ring,
    show b + q + 3 - 1 = (b - 1) + q + (3 : ℝ) by ring,
    show b + 2 - 1 = (b - 1) + (2 : ℝ) by ring,
    show b + 3 - 1 = (b - 1) + (3 : ℝ) by ring,
    show b + 4 - 1 = (b - 1) + (4 : ℝ) by ring,
    show b + 5 - 1 = (b - 1) + (5 : ℝ) by ring]
  simp only [Real.rpow_add hx, Real.rpow_ofNat]
  ring

private theorem integral_reflect_unit (f : ℝ → ℝ) :
    ∫ t in Ioo (0 : ℝ) 1, f (1 - t) = ∫ t in Ioo (0 : ℝ) 1, f t := by
  have hh := intervalIntegral.integral_comp_sub_left f (a := 0) (b := 1) 1
  simpa only [sub_self, sub_zero, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo] using hh

private theorem integrableOn_reflect_unit {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1)) :
    IntegrableOn (fun x => f (1 - x)) (Ioo 0 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hf ⊢
  simpa only [sub_self, sub_zero] using (hf.comp_sub_left 1).symm

noncomputable def negComp (b q x : ℝ) : ℝ :=
  x ^ (b - 1) * (1 - x) ^ (b - 1) * (x ^ q - 1 + q * x * (1 - x))

noncomputable def negDaughter (b q x : ℝ) : ℝ :=
  x ^ (b - 1) * (1 - x) ^ (b - 1) * (1 - x) ^ q

private theorem negComp_polynomial_eq_profile {b q t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    poly (1 - t) * negComp b q (1 - t) =
      t ^ (b - 1) * ∑ i, cVec q i * (1 - t) ^ (aVec b q i - 1) := by
  rw [← weighted_profile (sub_pos.mpr ht.2), negComp, sub_sub_cancel]
  ring

private theorem integrableOn_negComp_polynomial {b q : ℝ} (hb : -2 < b) (hq : 0 < b + q) :
    IntegrableOn (fun x => poly x * negComp b q x) (Ioo 0 1) := by
  have hi : IntegrableOn (fun t => poly (1 - t) * negComp b q (1 - t)) (Ioo 0 1) :=
    IntegrableOn.congr_fun (integrableOn_compensated_beta Finset.univ (aVec b q) (cVec q)
      (fun i _ => aVec_pos hb hq i) (cVec_sum q) (cVec_sum_mul b q) hb)
      (fun _ ht => (negComp_polynomial_eq_profile ht).symm) measurableSet_Ioo
  simpa only [sub_sub_cancel] using integrableOn_reflect_unit hi

private theorem integral_negComp_polynomial {b q : ℝ} (hb : -2 < b) (hq : 0 < b + q)
    (hb₀ : b ≠ 0) (hb₁ : b ≠ -1) :
    ∫ x in Ioo (0 : ℝ) 1, poly x * negComp b q x =
      polynomialGammaBeta (b + q) b - polynomialGammaBeta b b +
        q * polynomialGammaBeta (b + 1) (b + 1) := by
  rw [← integral_reflect_unit (fun x => poly x * negComp b q x)]
  calc
    _ = ∫ t in Ioo (0 : ℝ) 1, t ^ (b - 1) * ∑ i, cVec q i * (1 - t) ^ (aVec b q i - 1) := by
      exact setIntegral_congr_fun measurableSet_Ioo fun _ ht => negComp_polynomial_eq_profile ht
    _ = _ := by
      rw [integral_compensated_beta Finset.univ (aVec b q) (cVec q)
        (fun i _ => aVec_pos hb hq i) (cVec_sum q) (cVec_sum_mul b q) hb hb₀ hb₁,
        ← polynomialGammaBeta_mul_quadratic hb₀ (by linarith) (by linarith)]
      simp only [aVec, cVec, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ, add_zero, polynomialGammaBeta, gammaBeta, add_comm b]
      ring

private theorem negDaughter_polynomial_eq {b q x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    poly x * negDaughter b q x =
      3 * (x ^ (b + 2 - 1) * (1 - x) ^ (b + q - 1)) -
        2 * (x ^ (b + 3 - 1) * (1 - x) ^ (b + q - 1)) := by
  rw [negDaughter, poly, show b + 2 - 1 = (b - 1) + (2 : ℝ) by ring,
    show b + 3 - 1 = (b - 1) + (3 : ℝ) by ring,
    show b + q - 1 = (b - 1) + q by ring]
  simp only [Real.rpow_add hx.1, Real.rpow_add (sub_pos.mpr hx.2), Real.rpow_ofNat]
  ring

private theorem integrableOn_negDaughter_terms {b q : ℝ} (hb : -2 < b) (hq : 0 < b + q) :
    IntegrableOn (fun x : ℝ => x ^ (b + 2 - 1) * (1 - x) ^ (b + q - 1)) (Ioo 0 1) ∧
    IntegrableOn (fun x : ℝ => x ^ (b + 3 - 1) * (1 - x) ^ (b + q - 1)) (Ioo 0 1) := by
  constructor <;> apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp <;>
    exact PlanarMapsGrowthFragmentations.K2.realBeta_intervalIntegrable (by linarith) hq

private theorem integrableOn_negDaughter_polynomial {b q : ℝ} (hb : -2 < b) (hq : 0 < b + q) :
    IntegrableOn (fun x => poly x * negDaughter b q x) (Ioo 0 1) := by
  obtain ⟨h₂, h₃⟩ := integrableOn_negDaughter_terms hb hq
  exact IntegrableOn.congr_fun ((h₂.const_mul 3).sub (h₃.const_mul 2))
    (fun _ hx => (negDaughter_polynomial_eq hx).symm) measurableSet_Ioo

private theorem integral_negDaughter_polynomial {b q : ℝ} (hb : -2 < b) (hq : 0 < b + q) :
    ∫ x in Ioo (0 : ℝ) 1, poly x * negDaughter b q x = polynomialGammaBeta b (b + q) := by
  obtain ⟨h₂, h₃⟩ := integrableOn_negDaughter_terms hb hq
  calc
    _ = ∫ x in Ioo (0 : ℝ) 1,
        3 * (x ^ (b + 2 - 1) * (1 - x) ^ (b + q - 1)) -
        2 * (x ^ (b + 3 - 1) * (1 - x) ^ (b + q - 1)) := by
      exact setIntegral_congr_fun measurableSet_Ioo fun _ hx => negDaughter_polynomial_eq hx
    _ = _ := by
      rw [integral_sub (h₂.const_mul 3) (h₃.const_mul 2), integral_const_mul, integral_const_mul,
        integral_beta_rpow (by linarith : 0 < b + 2) hq,
        integral_beta_rpow (by linarith : 0 < b + 3) hq]
      rfl

/-- The symmetric negative-branch integrand using the compensation `q x (1 - x)`. -/
noncomputable def symmetricNegative (b q x : ℝ) : ℝ := negComp b q x + negDaughter b q x

private theorem symmetricNegative_reflect (b q x : ℝ) :
    symmetricNegative b q (1 - x) = symmetricNegative b q x := by
  simp only [symmetricNegative, negComp, negDaughter, sub_sub_cancel]
  ring

private theorem integral_half_of_symmetric {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1))
    (hs : ∀ x, f (1 - x) = f x) :
    ∫ x in Ioo (1 / 2 : ℝ) 1, f x = (1 / 2 : ℝ) * ∫ x in Ioo (0 : ℝ) 1, f x := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hf
  have hl : IntervalIntegrable f volume 0 (1 / 2) := hi.mono_set (by
    simp only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl (by norm_num))
  have hr : IntervalIntegrable f volume (1 / 2) 1 := hi.mono_set (by
    simp only [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc (by norm_num) le_rfl)
  have he := intervalIntegral.integral_comp_sub_left f (a := 0) (b := 1 / 2) 1
  simp only [hs, sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at he
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals hl hr, he]
  ring

/-- The symmetric negative jump contribution is integrable on the compensated domain. -/
theorem integrableOn_symmetricNegative {b q : ℝ} (hb : -2 < b) (hq : 0 < b + q) :
    IntegrableOn (symmetricNegative b q) (Ioo 0 1) := by
  have hi : IntegrableOn (fun x => poly x * symmetricNegative b q x) (Ioo 0 1) := by
    refine IntegrableOn.congr_fun
      ((integrableOn_negComp_polynomial hb hq).add (integrableOn_negDaughter_polynomial hb hq))
      (fun x _ => ?_) measurableSet_Ioo
    change poly x * negComp b q x + poly x * negDaughter b q x = _
    rw [symmetricNegative, mul_add]
  refine (hi.add (integrableOn_reflect_unit hi)).congr_fun (fun x _ => ?_) measurableSet_Ioo
  change poly x * symmetricNegative b q x + poly (1 - x) * symmetricNegative b q (1 - x) = _
  rw [symmetricNegative_reflect]
  unfold poly
  ring

/-- Evaluation of the negative branch with symmetric compensation.
The change back to the paper's compensation adds a term linear in `q`. -/
theorem integral_symmetricNegative {b q : ℝ} (hb : -2 < b) (hq : 0 < b + q)
    (hb₀ : b ≠ 0) (hb₁ : b ≠ -1) :
    ∫ x in Ioo (1 / 2 : ℝ) 1, symmetricNegative b q x =
      gammaBeta (b + q) b - gammaBeta b b / 2 + q / 2 * gammaBeta (b + 1) (b + 1) := by
  have hb₁' : b + 1 ≠ 0 := fun h => hb₁ (by linarith)
  have hsym := symmetricNegative_reflect b q
  rw [integral_half_of_symmetric (integrableOn_symmetricNegative hb hq) hsym]
  have hi : IntegrableOn (fun x => poly x * symmetricNegative b q x) (Ioo 0 1) := by
    refine IntegrableOn.congr_fun
      ((integrableOn_negComp_polynomial hb hq).add (integrableOn_negDaughter_polynomial hb hq))
      (fun x _ => ?_) measurableSet_Ioo
    change poly x * negComp b q x + poly x * negDaughter b q x = _
    rw [symmetricNegative, mul_add]
  have hfull : (∫ x in Ioo (0 : ℝ) 1, symmetricNegative b q x) =
      2 * ∫ x in Ioo (0 : ℝ) 1, poly x * symmetricNegative b q x := by
    calc
      _ = ∫ x in Ioo (0 : ℝ) 1,
          poly x * symmetricNegative b q x + poly (1 - x) * symmetricNegative b q (1 - x) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro x _
        change _ = poly x * symmetricNegative b q x + poly (1 - x) * symmetricNegative b q (1 - x)
        rw [hsym]
        unfold poly
        ring
      _ = _ := by rw [integral_add hi (integrableOn_reflect_unit hi),
        integral_reflect_unit (fun x => poly x * symmetricNegative b q x), two_mul]
  rw [hfull]
  simp only [symmetricNegative, mul_add]
  rw [integral_add (integrableOn_negComp_polynomial hb hq) (integrableOn_negDaughter_polynomial hb hq),
    integral_negComp_polynomial hb hq hb₀ hb₁, integral_negDaughter_polynomial hb hq,
    polynomialGammaBeta_diagonal hb₀ hb₁' (by linarith),
    polynomialGammaBeta_diagonal hb₁' (by linarith) (by linarith)]
  have he := polynomialGammaBeta_add_symm hq.ne' (by linarith) (by linarith)
    hb₀ hb₁' (by linarith)
  linarith only [he]

end GrowthFragmentationMartingales.KappaTheta
