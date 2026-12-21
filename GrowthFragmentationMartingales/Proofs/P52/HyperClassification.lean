/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.HyperExponent
public import GrowthFragmentationMartingales.Proofs.P52.DensitySymmetry

public section

open MeasureTheory Set
open scoped ENNReal

namespace GrowthFragmentationMartingales.P52

noncomputable def negativeRatioConstant (β γ h : ℝ) : ℝ :=
  h * ((β + h) * (Real.Gamma (β + h + γ) * Real.Gamma (1 - γ) /
    Real.Gamma (β + h + γ + (1 - γ)))) / hyperNormalizer γ h

private theorem negativeRatioConstant_pos {β γ h : ℝ} (hβ : 0 < β)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioo (0 : ℝ) 1) :
    0 < negativeRatioConstant β γ h := by
  have hc : 0 < β + h := add_pos hβ hh.1
  have ha : 0 < β + h + γ := add_pos hc hγ.1
  have hb : 0 < 1 - γ := sub_pos.mpr hγ.2
  exact div_pos (mul_pos hh.1 (mul_pos hc
    (div_pos (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb))
      (Real.Gamma_pos_of_pos (add_pos ha hb))))) (hyperNormalizer_pos hγ.2 hh.2)

private theorem negative_ratio_value {β γ h x : ℝ} (hβ : 0 < β)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    x⁻¹ * (hyperNegative β γ h (-Real.log x) / hyperNormalizer γ h) =
      negativeRatioConstant β γ h * x ^ (β + h - 1) * negativeBetaProfile β γ h x := by
  let c := β + h
  let a := c + γ
  let b := 1 - γ
  let B := c * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b))
  have hc : 0 < c := add_pos hβ hh.1
  have ha : 0 < a := add_pos hc hγ.1
  have hb : 0 < b := sub_pos.mpr hγ.2
  have hBp : 0 < B := mul_pos hc (div_pos
    (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb))
    (Real.Gamma_pos_of_pos (add_pos ha hb)))
  have he (j : ℝ) : branchProfile c a γ h j (-Real.log x) =
      (x ^ c * x ^ j) * betaProfile (a + j) b (h + j) x := by
    unfold branchProfile logProfile
    rw [neg_neg, Real.exp_log hx.1, ← Real.rpow_add hx.1, Real.rpow_def_of_pos hx.1, mul_comm (Real.log x) (c + j)]
  change x⁻¹ * (branchDensity c a γ h β (-Real.log x) / _) =
    (h * B / _) * x ^ (c - 1) * negativeBetaProfile β γ h x
  rw [branchDensity, he 0, he 1, he 2, Real.rpow_zero, Real.rpow_one, Real.rpow_two, mul_one]
  have hxpow : x ^ (c - 1) = x ^ c * x⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hx.1, Real.rpow_neg_one]
  rw [hxpow]
  have hprof : negativeBetaProfile β γ h x =
      (c * betaProfile a b h x + (2 * c + 1 - β) * x * betaProfile (a + 1) b (h + 1) x +
        (h + 1) * x ^ 2 * betaProfile (a + 2) b (h + 2) x) / B := rfl
  rw [hprof]
  simp only [add_zero]
  have hp : c - β = h := by dsimp [c]; ring
  rw [hp]
  field_simp [hBp.ne', (hyperNormalizer_pos hγ.2 hh.2).ne']

/-- The negative ratio density of the reconstructed Lévy characteristics. -/
theorem hyperLevy_ratio_density {β γ h : ℝ} (hβ : 0 < β)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioo (0 : ℝ) 1) :
    ((hyperLevy β γ h).map Real.exp).restrict (Ioo 0 1) =
      ((volume : Measure ℝ).restrict (Ioo 0 1)).withDensity
        (fun x => ENNReal.ofReal
          (negativeRatioConstant β γ h * x ^ (β + h - 1) * negativeBetaProfile β γ h x)) := by
  ext s hs
  rw [Measure.restrict_apply hs, Measure.map_apply Real.measurable_exp (hs.inter measurableSet_Ioo),
    hyperLevy, Measure.add_apply, Measure.map_apply measurable_neg (Real.measurable_exp (hs.inter measurableSet_Ioo))]
  have hpos : halfLevy (hyperPositive β γ h) (hyperNormalizer γ h)
      (Real.exp ⁻¹' (s ∩ Ioo 0 1)) = 0 := by
    rw [halfLevy, withDensity_apply _ (Real.measurable_exp (hs.inter measurableSet_Ioo)),
      Measure.restrict_restrict (Real.measurable_exp (hs.inter measurableSet_Ioo))]
    have he : Real.exp ⁻¹' (s ∩ Ioo 0 1) ∩ Ioi 0 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro y ⟨hy, hypos⟩
      exact (Real.exp_lt_one_iff.mp hy.2.2).not_gt hypos
    rw [he]
    simp
  rw [hpos, add_zero, halfLevy, withDensity_apply _ (measurable_neg (Real.measurable_exp (hs.inter measurableSet_Ioo))),
    Measure.restrict_restrict (measurable_neg (Real.measurable_exp (hs.inter measurableSet_Ioo))),
    withDensity_apply _ hs, Measure.restrict_restrict hs]
  have himg :
      (fun x : ℝ => -Real.log x) '' (s ∩ Ioo 0 1) =
        (Neg.neg : ℝ → ℝ) ⁻¹' (Real.exp ⁻¹' (s ∩ Ioo 0 1)) ∩ Ioi 0 := by
    ext t
    constructor
    · rintro ⟨x, ⟨hxs, hx⟩, rfl⟩
      refine ⟨?_, neg_pos.mpr (Real.log_neg hx.1 hx.2)⟩
      change Real.exp (- -Real.log x) ∈ s ∩ Ioo 0 1
      rw [neg_neg, Real.exp_log hx.1]
      exact ⟨hxs, hx⟩
    · rintro ⟨ht, _⟩
      have ht' : Real.exp (-t) ∈ s ∩ Ioo 0 1 := ht
      exact ⟨Real.exp (-t), ht', by simp only [Real.log_exp, neg_neg]⟩
  have hD : ∀ x ∈ s ∩ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ => -Real.log x) (-x⁻¹) (s ∩ Ioo 0 1) x :=
    fun x hx => (Real.hasDerivAt_log hx.2.1.ne').neg.hasDerivWithinAt
  have hI : InjOn (fun x : ℝ => -Real.log x) (s ∩ Ioo 0 1) :=
    fun _ hx _ hy he => Real.log_injOn_pos hx.2.1 hy.2.1 (neg_injective he)
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul (hs.inter measurableSet_Ioo) hD hI]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem (μ := volume) (hs.inter measurableSet_Ioo)] with x hx
  simp only [abs_neg, abs_of_nonneg (inv_nonneg.mpr hx.2.1.le)]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hx.2.1.le), negative_ratio_value hβ hγ hh hx.2]

private theorem measurable_negativeBetaProfile (β γ h : ℝ) : Measurable (negativeBetaProfile β γ h) := by
  unfold negativeBetaProfile
  exact (((measurable_betaProfile _ _ _).const_mul _).add
    ((measurable_id.const_mul _).mul (measurable_betaProfile _ _ _)) |>.add
      ((measurable_id.pow_const 2 |>.const_mul _).mul (measurable_betaProfile _ _ _)))
    |>.div_const _

/-- Exponent uniqueness identifies the hypergeometric input Lévy measure. -/
theorem levy_eq_hyperLevy {β γ h : ℝ} {c : Characteristics} (hβ : 0 < β)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hΨ : ∀ q ∈ Ioo 0 γ, c.Psi q = (hyperPhi β γ h q : EReal)) :
    c.levy = hyperLevy β γ h := by
  let c' := hyperCharacteristics hβ hγ hh
  have hEq : c = c' := by
    apply T51.psi_eqOn_injective c c' (a := γ / 2) (b := γ) (by linarith [hγ.1]) (by linarith [hγ.1])
    · intro q hq
      rw [hΨ q ⟨by linarith [hγ.1, hq.1], hq.2⟩]
      exact EReal.coe_ne_top _
    · intro q hq
      have hq' : q ∈ Ioo 0 γ := ⟨by linarith [hγ.1, hq.1], hq.2⟩
      rw [hΨ q hq', show c'.Psi q = _ from hyperCharacteristics_psi hβ hγ hh hq']
  exact congrArg Characteristics.levy hEq

/-- The classification, shift, killing and zero-killing cumulant in Proposition 5.2
(prop:hyper). -/
theorem hyper_classification {β γ h : ℝ} {c : Characteristics} (hβ : 0 < β)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hΨ : ∀ q ∈ Ioo 0 γ, c.Psi q = (hyperPhi β γ h q : EReal)) :
    ((∃ w cL, 0 ≤ w ∧ c.IsLocallyLargestRep w cL) ↔ β = 1 ∧ h ≤ 1 / 2) ∧
    (∀ w cL, 0 ≤ w → c.IsLocallyLargestRep w cL →
      w = 1 + (γ + h) + h ∧
      (cL.killing : ℝ) = 2 * Real.cos (Real.pi * h) * Real.Gamma (2 * (γ + h)) / Real.Gamma (γ + h) ∧
      (cL.killing = 0 ↔ h = 1 / 2) ∧
      (cL.killing = 0 → ∀ q ∈ Ioo (γ + h) (2 * (γ + h) + 1),
        cL.kappa q = (kappaTheta (γ + h) q : EReal))) := by
  apply classification_of_negative_ratio_density hβ hγ hh
    (negativeRatioConstant_pos hβ hγ hh) hΨ (measurable_negativeBetaProfile β γ h)
  rw [levy_eq_hyperLevy hβ hγ hh hΨ]
  exact hyperLevy_ratio_density hβ hγ hh

end GrowthFragmentationMartingales.P52
