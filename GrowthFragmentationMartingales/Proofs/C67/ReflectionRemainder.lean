/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.JumpReflection

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.C67

open N2Shift

/-- The residual driver keeps the unaffected jumps and absorbs their
removed finite compound Poisson component's cutoff compensation. -/
noncomputable def reflectionRemainder (c : Characteristics) : Characteristics :=
  { sigmaSq := c.sigmaSq
    drift := c.drift + ∫ y in Iio (-Real.log 2), (1 - Real.exp y) ∂c.levy
    levy := c.levy.restrict (Ici (-Real.log 2))
    killing := c.killing
    levy_zero := by
      apply le_antisymm _ bot_le
      calc
        _ ≤ c.levy {0} := Measure.restrict_le_self _
        _ = 0 := c.levy_zero
    lintegral_min_sq_lt_top := by
      exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt c.lintegral_min_sq_lt_top
    exists_exp_moment := by
      obtain ⟨r, hr, h⟩ := c.exists_exp_moment
      exact ⟨r, hr, (lintegral_mono' (Measure.restrict_mono subset_rfl Measure.restrict_le_self)
        le_rfl).trans_lt h⟩ }

/-- Removing a finite measure of negative jumps separates the uncorrected
compound Poisson exponent from the exponent of the residual driver. -/
theorem psi_eq_remainder_add_negative {c b : Characteristics} (J : Measure ℝ)
    [IsFiniteMeasure J] (hneg : ∀ᵐ y ∂J, y < 0)
    (hΛ : c.levy = b.levy + J) (hσ : c.sigmaSq = b.sigmaSq) (hk : c.killing = b.killing)
    (hb : b.drift = c.drift + ∫ y, (1 - Real.exp y) ∂J)
    {q : ℝ} (hq : 0 ≤ q) :
    c.Psi q = b.Psi q + ((∫ y, (Real.exp (q * y) - 1) ∂J : ℝ) : EReal) := by
  let f (y : ℝ) := Real.exp (q * y) - 1
  let g (y : ℝ) := 1 - Real.exp y
  have hf : Integrable f J := by
    refine (integrable_const (1 : ℝ)).mono' (by unfold f; fun_prop) ?_
    filter_upwards [hneg] with y hy
    have h₁ := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hq hy.le)
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h₁)]
    linarith [Real.exp_pos (q * y)]
  have hg : Integrable g J := by
    refine (integrable_const (1 : ℝ)).mono' (by unfold g; fun_prop) ?_
    filter_upwards [hneg] with y hy
    have h₁ := Real.exp_le_one_iff.mpr hy.le
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h₁)]
    linarith [Real.exp_pos y]
  have h₁ : J.restrict (Iic 1) = J :=
    Measure.restrict_eq_self_of_ae_mem (hneg.mono fun _ hy => hy.le.trans zero_le_one)
  have h₀ : J.restrict (Ioi 1) = 0 := by
    apply Measure.restrict_eq_zero.mpr
    have hh := mem_ae_iff.mp (hneg.mono fun y hy => (show y ∈ Iic (1 : ℝ) from
      hy.le.trans zero_le_one))
    change J (Iic (1 : ℝ))ᶜ = 0 at hh
    rwa [compl_Iic] at hh
  have hc : (∫ y in Iic 1, smallIntegrand q y ∂c.levy) =
      (∫ y in Iic 1, smallIntegrand q y ∂b.levy) +
        (∫ y, f y ∂J) + q * (∫ y, g y ∂J) := by
    rw [hΛ, Measure.restrict_add, h₁, integral_add_measure (integrable_smallIntegrand b hq)
      (hf.add (hg.const_mul q))]
    have hh : (∫ y, smallIntegrand q y ∂J) = (∫ y, f y ∂J) + q * (∫ y, g y ∂J) := by
      change (∫ y, f y + q * g y ∂J) = _
      rw [integral_add hf (hg.const_mul q), integral_const_mul]
    rw [hh]
    ring
  have hl : largeMoment c q = largeMoment b q := by
    unfold largeMoment
    rw [hΛ, Measure.restrict_add, h₀, add_zero]
  let ℓ := (largeMoment b q : EReal)
  change (((-(c.killing : ℝ) + c.sigmaSq * q ^ 2 / 2 + c.drift * q +
      ∫ y in Iic 1, smallIntegrand q y ∂c.levy : ℝ) : EReal) + (largeMoment c q : EReal)) =
    (((-(b.killing : ℝ) + b.sigmaSq * q ^ 2 / 2 + b.drift * q +
      ∫ y in Iic 1, smallIntegrand q y ∂b.levy : ℝ) : EReal) + ℓ) + ((∫ y, f y ∂J : ℝ) : EReal)
  rw [hl, hσ, hk, hb, hc]
  conv_rhs => rw [add_right_comm, ← EReal.coe_add]
  congr 2
  ring

/-- At a reflected jump the underlying driver can use one common residual
exponent and two coupled finite negative-jump components. -/
theorem psi_finite_reflection {θ : ℝ} (hθ : 1 / 2 < θ)
    {c cL : Characteristics}
    (hκ : ∀ q ∈ Ioo θ (2 * θ + 1), c.kappa q = (kappaTheta θ q : EReal))
    (hL : IsKappaThetaCell θ cL) {q : ℝ} (hq : 0 ≤ q) :
    let J := c.levy.restrict (Iio (-Real.log 2))
    let J' := J.map jumpMap
    let B := reflectionRemainder c
    c.Psi q = B.Psi q + ((∫ y, (Real.exp (q * y) - 1) ∂J : ℝ) : EReal) ∧
      cL.Psi q = B.Psi q + ((∫ y, (Real.exp (q * y) - 1) ∂J' : ℝ) : EReal) := by
  intro J J' B
  obtain ⟨hJ, hJ', hc, hcL, hσ, hk, hdr⟩ := finite_reflection_triplet hθ hκ hL
  let := hJ
  let := hJ'
  have hn : ∀ᵐ y ∂J, y < 0 := by
    filter_upwards [ae_restrict_mem (μ := c.levy) (s := Iio (-Real.log 2)) measurableSet_Iio] with y hy
    exact hy.trans (neg_lt_zero.mpr (Real.log_pos (by norm_num)))
  have hn' : ∀ᵐ y ∂J', y ∈ Iio (0 : ℝ) :=
    (ae_map_iff measurable_jumpMap.aemeasurable measurableSet_Iio).mpr
      (hn.mono fun _ hy => jumpMap_neg hy)
  exact ⟨psi_eq_remainder_add_negative (b := B) J hn hc rfl rfl rfl hq,
    psi_eq_remainder_add_negative (b := B) J' hn' hcL hσ.symm hk.symm hdr hq⟩

end GrowthFragmentationMartingales.C67
