/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.BranchIntegrals

@[expose] public section

open MeasureTheory Set

namespace GrowthFragmentationMartingales.P52

noncomputable def compensatedExp (z t : ℝ) : ℝ := Real.exp (z * t) - 1 - z * t

noncomputable def compensatedExpDeriv (z t : ℝ) : ℝ := z * (Real.exp (z * t) - 1)

theorem compensatedExp_nonneg (z t : ℝ) : 0 ≤ compensatedExp z t := by
  unfold compensatedExp
  linarith [Real.add_one_le_exp (z * t)]

private theorem hasDerivAt_compensatedExp (z t : ℝ) :
    HasDerivAt (compensatedExp z) (compensatedExpDeriv z t) t := by
  have he := (Real.hasDerivAt_exp (z * t)).comp t ((hasDerivAt_id t).const_mul z)
  convert (he.sub_const 1).sub ((hasDerivAt_id t).const_mul z) using 1
  · rfl
  · simp only [compensatedExpDeriv, mul_one]
    ring

private theorem hasDerivAt_compensatedExpDeriv (z t : ℝ) :
    HasDerivAt (compensatedExpDeriv z) (z ^ 2 * Real.exp (z * t)) t := by
  have he := (Real.hasDerivAt_exp (z * t)).comp t ((hasDerivAt_id t).const_mul z)
  convert (he.sub_const 1).const_mul z using 1
  · rfl
  · simp only [mul_one]
    ring

theorem exp_halfLineBounds {z r : ℝ} (hzr : z ≤ r) :
    HalfLineBounds (fun t => Real.exp (z * t)) 0 (-r) := by
  refine ⟨Real.exp |z| + 1, by positivity, ?_, ?_⟩
  · intro t ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_zero, mul_one]
    have h : z * t ≤ |z| := by
      exact (mul_le_mul_of_nonneg_right (le_abs_self z) ht.1.le).trans
        (mul_le_of_le_one_right (abs_nonneg z) ht.2.le)
    exact (Real.exp_le_exp.mpr h).trans (le_add_of_nonneg_right zero_le_one)
  · intro t ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, neg_neg]
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hzr (zero_le_one.trans ht))).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [Real.exp_pos |z|]))

theorem linear_halfLineBounds {r : ℝ} (hr : 0 < r) :
    HalfLineBounds (fun t : ℝ => t) 1 (-r) := by
  refine ⟨1 + r⁻¹, by positivity, ?_, ?_⟩
  · intro t ht
    rw [Real.norm_of_nonneg ht.1.le, Real.rpow_one]
    exact le_mul_of_one_le_left ht.1.le (le_add_of_nonneg_right (inv_nonneg.mpr hr.le))
  · intro t ht
    rw [Real.norm_of_nonneg (zero_le_one.trans ht), neg_neg]
    have hle : t ≤ r⁻¹ * Real.exp (r * t) := by
      rw [← div_eq_inv_mul]
      exact (le_div_iff₀ hr).mpr (by linarith [Real.add_one_le_exp (r * t)])
    exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

private theorem cexp_norm_near (z : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ Ioo (0 : ℝ) 1, ‖compensatedExp z t‖ ≤ C * t ^ 2 := by
  let C := (Real.exp |z| + 2 + |z|) * (z ^ 2 + 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro t ht
  by_cases hs : ‖z * t‖ ≤ 1
  · have hb := Real.norm_exp_sub_one_sub_id_le hs
    simp only [norm_mul, mul_pow, Real.norm_eq_abs, sq_abs] at hb
    have hC' : z ^ 2 ≤ C := by
      dsimp [C]
      exact (le_add_of_nonneg_right zero_le_one).trans
        (le_mul_of_one_le_left (by positivity) (by linarith [Real.exp_pos |z|, abs_nonneg z]))
    exact hb.trans (mul_le_mul_of_nonneg_right hC' (sq_nonneg t))
  · have hx : 1 ≤ z ^ 2 * t ^ 2 := by
      rw [← mul_pow, ← sq_abs]
      nlinarith [sq_nonneg (|z * t| - 1), show 1 < |z * t| from lt_of_not_ge hs]
    have hzt : z * t ≤ |z| := (mul_le_mul_of_nonneg_right (le_abs_self z) ht.1.le).trans
      (mul_le_of_le_one_right (abs_nonneg z) ht.2.le)
    have hnorm : ‖compensatedExp z t‖ ≤ Real.exp |z| + 2 + |z| := by
      rw [Real.norm_of_nonneg (compensatedExp_nonneg z t)]
      unfold compensatedExp
      have hh : -z * t ≤ |z| := (mul_le_mul_of_nonneg_right (neg_le_abs z) ht.1.le).trans
        (mul_le_of_le_one_right (abs_nonneg z) ht.2.le)
      linarith [Real.exp_le_exp.mpr hzt]
    calc
      _ ≤ Real.exp |z| + 2 + |z| := hnorm
      _ ≤ (Real.exp |z| + 2 + |z|) * ((z ^ 2 + 1) * t ^ 2) :=
        le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg t])
      _ = _ := by dsimp [C]; ring

private theorem cexp_deriv_norm_near (z : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ Ioo (0 : ℝ) 1, ‖compensatedExpDeriv z t‖ ≤ C * t := by
  obtain ⟨C, hC, hf⟩ := cexp_norm_near z
  refine ⟨‖z‖ * (C + ‖z‖), by positivity, ?_⟩
  intro t ht
  have ht₂ : t ^ 2 ≤ t := by nlinarith [mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)]
  unfold compensatedExpDeriv
  rw [norm_mul, show Real.exp (z * t) - 1 = compensatedExp z t + z * t by unfold compensatedExp; ring,
    mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [add_mul]
  calc
    _ ≤ ‖compensatedExp z t‖ + ‖z * t‖ := norm_add_le _ _
    _ ≤ C * t + ‖z‖ * t := by
      rw [norm_mul, Real.norm_of_nonneg ht.1.le]
      exact add_le_add ((hf t ht).trans (mul_le_mul_of_nonneg_left ht₂ hC)) le_rfl

theorem compensatedExp_halfLineBounds {z r : ℝ} (hr : 0 < r) (hzr : z ≤ r) :
    HalfLineBounds (compensatedExp z) 2 (-r) := by
  have hconst : HalfLineBounds (fun _ : ℝ => -1) 0 (-r) :=
    by simpa only [zero_mul, Real.exp_zero, mul_one] using
      (exp_halfLineBounds (z := 0) hr.le).const_mul (-1)
  have hlin := ((linear_halfLineBounds hr).const_mul (-z)).mono (b := 0) zero_le_one le_rfl
  have ht : HalfLineBounds (compensatedExp z) 0 (-r) := by
    have hh := ((exp_halfLineBounds hzr).add hconst).add hlin
    obtain ⟨C, hC, h₀, htail⟩ := hh
    refine ⟨C, hC, ?_, ?_⟩
    · intro t ht
      simpa only [compensatedExp, zero_mul, Real.exp_zero, mul_one, sub_eq_add_neg, neg_mul] using h₀ t ht
    · intro t ht
      simpa only [compensatedExp, zero_mul, Real.exp_zero, mul_one, sub_eq_add_neg, neg_mul] using htail t ht
  obtain ⟨D, hD, _, hlim⟩ := ht
  obtain ⟨C, hC, hn⟩ := cexp_norm_near z
  exact ⟨C + D, add_pos_of_nonneg_of_pos hC hD,
    fun t ht => (hn t ht).trans (by rw [Real.rpow_two]; gcongr; exact le_add_of_nonneg_right hD.le),
    fun t ht => (hlim t ht).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (Real.exp_pos _).le)⟩

theorem compensatedExpDeriv_halfLineBounds {z r : ℝ} (hr : 0 ≤ r) (hzr : z ≤ r) :
    HalfLineBounds (compensatedExpDeriv z) 1 (-r) := by
  obtain ⟨C, hC, hn⟩ := cexp_deriv_norm_near z
  refine ⟨C + (2 * ‖z‖ + 1), by positivity, ?_, ?_⟩
  · intro t ht
    rw [Real.rpow_one]
    exact (hn t ht).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) ht.1.le)
  · intro t ht
    have ht' : 0 ≤ t := zero_le_one.trans ht
    have he : Real.exp (z * t) ≤ Real.exp (r * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hzr ht')
    have he' : 1 ≤ Real.exp (r * t) := Real.one_le_exp (mul_nonneg hr ht')
    rw [compensatedExpDeriv, norm_mul, neg_neg]
    calc
      _ ≤ ‖z‖ * (Real.exp (z * t) + 1) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using norm_sub_le (Real.exp (z * t)) 1
      _ ≤ ‖z‖ * (Real.exp (r * t) + Real.exp (r * t)) :=
        mul_le_mul_of_nonneg_left (add_le_add he he') (norm_nonneg _)
      _ ≤ _ := by nlinarith [mul_nonneg hC (Real.exp_pos (r * t)).le]

/-- Twice integrate by parts on one branch. The decay of the compensated exponential and
both boundary products is supplied by the power and exponential estimates. -/
theorem integral_compensated_branch {p a g d δ z : ℝ} (hp : 0 < p) (ha : 0 < a)
    (hk : 0 ≤ a + 1 - g - d) (hg : g ∈ Ioo (0 : ℝ) 1) (hd : d ∈ Ioo (0 : ℝ) 1)
    (hz : z < p) :
    ∫ t in Ioi (0 : ℝ), compensatedExp z t * branchDensity p a g d δ t =
      ∫ t in Ioi (0 : ℝ), (z * (z - δ) * Real.exp (z * t) + δ * z) *
        branchProfile p a g d 0 t := by
  obtain ⟨α, hm, hα₂⟩ := exists_between (show max 1 (g + d) < 2 from
    max_lt (by norm_num) (by linarith [hg.2, hd.2]))
  have hα₁ := (le_max_left 1 (g + d)).trans_lt hm
  have hα := (le_max_right 1 (g + d)).trans_lt hm
  obtain ⟨r, hr, hrp⟩ := exists_between (max_lt hp hz)
  have hr₀ := (le_max_left 0 z).trans_lt hr
  have hzr := (le_max_right 0 z).trans hr.le
  let P := branchProfile p a g d 0
  let U := branchFirst p a g d δ
  let J := branchDensity p a g d δ
  let φ := compensatedExp z
  let φ' := compensatedExpDeriv z
  let φ'' (t : ℝ) := z ^ 2 * Real.exp (z * t)
  have hP : HalfLineBounds P (1 - α) p :=
    (branchProfile_halfLineBounds hp ha hk hg hd.1.le (j := 0) le_rfl hα₁ hα).mono
      (by linarith) (by linarith)
  have hU : HalfLineBounds U (-α) p := branchFirst_halfLineBounds hp ha hk hg hd.1.le hα₁ hα
  have hJ : HalfLineBounds J (-α - 1) p := branchDensity_halfLineBounds hp ha hk hg hd.1.le hα₁ hα
  have hφ : HalfLineBounds φ 2 (-r) := compensatedExp_halfLineBounds hr₀ hzr
  have hφ' : HalfLineBounds φ' 1 (-r) := compensatedExpDeriv_halfLineBounds hr₀.le hzr
  have hφ'' : HalfLineBounds φ'' 0 (-r) := (exp_halfLineBounds hzr).const_mul (z ^ 2)
  have hmP : Measurable P := measurable_branchProfile _ _ _ _ _
  have hmU : Measurable U := measurable_branchFirst _ _ _ _ _
  have hmJ : Measurable J := measurable_branchDensity _ _ _ _ _
  have hmφ : Measurable φ := by unfold φ compensatedExp; fun_prop
  have hmφ' : Measurable φ' := by unfold φ' compensatedExpDeriv; fun_prop
  have hmφ'' : Measurable φ'' := by unfold φ''; fun_prop
  have hP' : HalfLineBounds (fun t => -U t - δ * P t) (-α) p := by
    convert (hU.const_mul (-1)).add ((hP.mono (by linarith) le_rfl).const_mul (-δ)) using 1
    funext t
    ring
  have hmP' : Measurable (fun t => -U t - δ * P t) := hmU.neg.sub (hmP.const_mul _)
  have hi₀ := (hφ.mul (hJ.const_mul (-1))).integrableOn (hmφ.mul (hmJ.const_mul _))
    (by linarith) (by linarith)
  have hi₁ := (hφ'.mul hU).integrableOn (hmφ'.mul hmU) (by linarith) (by linarith)
  have hi₂ := (hφ'.mul hP').integrableOn (hmφ'.mul hmP') (by linarith) (by linarith)
  have hi₃ := (hφ''.mul hP).integrableOn (hmφ''.mul hmP) (by linarith) (by linarith)
  have hi₄ := (hφ'.mul hP).integrableOn (hmφ'.mul hmP) (by linarith) (by linarith)
  have hIBP₁ := integral_Ioi_mul_deriv_eq_deriv_mul (u := φ) (v := U)
    (u' := φ') (v' := fun t => -J t) (a := 0)
    (fun t _ => hasDerivAt_compensatedExp z t)
    (fun t ht => hasDerivAt_branchFirst ha hg.2 hd.1.le ht)
    (by
      change IntegrableOn (fun t => φ t * -J t) (Ioi 0)
      simpa only [neg_one_mul] using hi₀) hi₁
    ((hφ.mul hU).tendsto_zero (by linarith)) ((hφ.mul hU).tendsto_top (by linarith))
  have hIBP₂ := integral_Ioi_mul_deriv_eq_deriv_mul (u := φ') (v := P)
    (u' := φ'') (v' := fun t => -U t - δ * P t) (a := 0)
    (fun t _ => hasDerivAt_compensatedExpDeriv z t)
    (fun t ht => hasDerivAt_branch_zero ha hg.2 hd.1.le ht)
    hi₂ hi₃ ((hφ'.mul hP).tendsto_zero (by linarith)) ((hφ'.mul hP).tendsto_top (by linarith))
  simp only [mul_neg, integral_neg, sub_self, zero_sub] at hIBP₁
  have hsplit : (∫ t in Ioi (0 : ℝ), φ' t * (-U t - δ * P t)) =
      -(∫ t in Ioi (0 : ℝ), φ' t * U t) - δ * ∫ t in Ioi (0 : ℝ), φ' t * P t := by
    have he : (fun t => φ' t * (-U t - δ * P t)) =
        fun t => -(φ' t * U t) - δ * (φ' t * P t) := by funext t; ring
    have hne : IntegrableOn (fun t => -(φ' t * U t)) (Ioi 0) := hi₁.neg
    rw [he, integral_sub hne (hi₄.const_mul δ), integral_neg, integral_const_mul]
  rw [hsplit, sub_self, zero_sub] at hIBP₂
  have hend : (∫ t in Ioi (0 : ℝ), (z * (z - δ) * Real.exp (z * t) + δ * z) * P t) =
      (∫ t in Ioi (0 : ℝ), φ'' t * P t) - δ * ∫ t in Ioi (0 : ℝ), φ' t * P t := by
    rw [← integral_const_mul, ← integral_sub hi₃ (hi₄.const_mul δ)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    unfold φ'' φ' compensatedExpDeriv
    ring
  change (∫ t in Ioi (0 : ℝ), φ t * J t) = _
  rw [hend]
  linarith

end GrowthFragmentationMartingales.P52
