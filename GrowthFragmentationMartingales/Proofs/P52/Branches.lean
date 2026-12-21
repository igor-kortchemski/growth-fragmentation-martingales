/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.ProfileDerivative
public import GrowthFragmentationMartingales.Proofs.P52.ConvolutionDensity

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GrowthFragmentationMartingales.P52

/-- Each shift of the Beta-profile parameters, in the positive distance from a zero jump. -/
noncomputable def branchProfile (p a g d j t : ℝ) : ℝ :=
  logProfile (p + j) (a + j) (1 - g) (d + j) (-t)

noncomputable def branchFirst (p a g d δ t : ℝ) : ℝ :=
  (p - δ) * branchProfile p a g d 0 t + d * branchProfile p a g d 1 t

/-- The nonnegative branch of the differentiated convolution. -/
noncomputable def branchDensity (p a g d δ t : ℝ) : ℝ :=
  p * (p - δ) * branchProfile p a g d 0 t +
    d * (2 * p + 1 - δ) * branchProfile p a g d 1 t +
    d * (d + 1) * branchProfile p a g d 2 t

theorem hasDerivAt_branchProfile {p a g d j t : ℝ} (ha : 0 < a + j)
    (hb : g < 1) (hd : 0 ≤ d + j) (ht : 0 < t) :
    HasDerivAt (branchProfile p a g d j)
      (-((p + j) * branchProfile p a g d j t + (d + j) * branchProfile p a g d (j + 1) t)) t := by
  have hp := hasDerivAt_logProfile (c := p + j) (y := -t) ha (sub_pos.mpr hb) hd (neg_neg_of_pos ht)
  convert hp.comp t (hasDerivAt_id t).neg using 1
  · rfl
  · simp only [branchProfile, mul_one, mul_neg]
    rw [← add_assoc p j 1, ← add_assoc a j 1, ← add_assoc d j 1]

theorem hasDerivAt_branch_zero {p a g d δ t : ℝ} (ha : 0 < a)
    (hb : g < 1) (hd : 0 ≤ d) (ht : 0 < t) :
    HasDerivAt (branchProfile p a g d 0)
      (-branchFirst p a g d δ t - δ * branchProfile p a g d 0 t) t := by
  convert hasDerivAt_branchProfile (p := p) (a := a) (d := d) (j := 0) (by simpa) hb (by simpa) ht using 1
  simp only [branchFirst, add_zero, zero_add]
  ring

theorem hasDerivAt_branchFirst {p a g d δ t : ℝ} (ha : 0 < a)
    (hb : g < 1) (hd : 0 ≤ d) (ht : 0 < t) :
    HasDerivAt (branchFirst p a g d δ) (-branchDensity p a g d δ t) t := by
  have h₀ := hasDerivAt_branchProfile (p := p) (a := a) (d := d) (j := 0) (by simpa) hb
    (by simpa) ht
  have h₁ := hasDerivAt_branchProfile (p := p) (a := a) (d := d) (j := 1) (by linarith) hb (by linarith) ht
  convert (h₀.const_mul (p - δ)).add (h₁.const_mul d) using 1
  · rfl
  · simp only [branchDensity, add_zero, zero_add, one_add_one_eq_two]
    ring

theorem branchProfile_nonneg {p a g d j t : ℝ} (ht : 0 < t) :
    0 ≤ branchProfile p a g d j t := by
  unfold branchProfile logProfile betaProfile
  apply mul_nonneg (Real.exp_pos _).le
  apply setIntegral_nonneg measurableSet_Ioo
  intro u hu
  refine mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _)
    (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)) (Real.rpow_nonneg ?_ _)
  have he := (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)).le
  nlinarith [mul_nonneg (Real.exp_pos (-t)).le (sub_nonneg.mpr hu.2.le)]

theorem branchDensity_nonneg {p a g d δ t : ℝ} (hp : 0 < p) (hd : 0 ≤ d) (hδ : δ ≤ p)
    (ht : 0 < t) : 0 ≤ branchDensity p a g d δ t := by
  unfold branchDensity
  exact add_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hδ)) (branchProfile_nonneg ht))
    (mul_nonneg (mul_nonneg hd (by linarith)) (branchProfile_nonneg ht)))
    (mul_nonneg (mul_nonneg hd (by linarith)) (branchProfile_nonneg ht))

theorem measurable_betaProfile (a b d : ℝ) : Measurable (betaProfile a b d) := by
  have hm : Measurable (fun z : ℝ × ℝ =>
      z.2 ^ (a - 1) * (1 - z.2) ^ (b - 1) * (1 - z.1 * z.2) ^ (-d)) := by fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioo (0 : ℝ) 1))).measurable

theorem measurable_branchProfile (p a g d j : ℝ) : Measurable (branchProfile p a g d j) := by
  unfold branchProfile logProfile
  exact (by fun_prop : Measurable fun t : ℝ => Real.exp ((p + j) * -t)).mul
    ((measurable_betaProfile _ _ _).comp (by fun_prop))

theorem measurable_branchFirst (p a g d δ : ℝ) : Measurable (branchFirst p a g d δ) :=
  ((measurable_branchProfile _ _ _ _ _).const_mul _).add
    ((measurable_branchProfile _ _ _ _ _).const_mul _)

theorem measurable_branchDensity (p a g d δ : ℝ) : Measurable (branchDensity p a g d δ) :=
  (((measurable_branchProfile _ _ _ _ _).const_mul _).add
    ((measurable_branchProfile _ _ _ _ _).const_mul _)).add
    ((measurable_branchProfile _ _ _ _ _).const_mul _)

private theorem betaLogKernel_nonneg (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    0 ≤ betaLogKernel a b t :=
  mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))) _)

private theorem product_betaLogKernel_integrable {p a g d x : ℝ} (hp : 0 < p) (ha : 0 < a)
    (hg : g < 1) (hd : 0 ≤ d) (hx : 0 < x) :
    IntegrableOn (fun t => betaLogKernel a (1 - g) t * betaLogKernel p (1 - d) (t + x)) (Ioi 0) := by
  have hi := integrable_betaLogKernel ha (sub_pos.mpr hg)
  let C := (1 - Real.exp (-x)) ^ (-d)
  refine (hi.const_mul C).mono' (by unfold betaLogKernel; fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  have htx : 0 < t + x := add_pos ht' hx
  have hB := betaLogKernel_nonneg a (1 - g) ht'
  have he : Real.exp (-(t + x)) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
  have hbase : 0 < 1 - Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
  rw [Real.norm_of_nonneg (mul_nonneg hB (betaLogKernel_nonneg p (1 - d) htx)), mul_comm C]
  apply mul_le_mul_of_nonneg_left _ hB
  unfold betaLogKernel C
  rw [show 1 - d - 1 = -d by ring]
  exact (mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) htx.le))).trans
      (Real.rpow_le_rpow_of_nonpos hbase (sub_le_sub_left he 1) (neg_nonpos.mpr hd))

/-- The convolution density on the negative half-line, in positive distance coordinates. -/
theorem convolution_lintegral_negative {β γ h t : ℝ} (hβ : 0 < β)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) :
    (∫⁻ s, logWeight γ (1 - γ) s * logWeight (β + h) (1 - h) (s - -t)) =
      ENNReal.ofReal (branchProfile (β + h) (β + h + γ) γ h 0 t) := by
  have hi := product_betaLogKernel_integrable (add_pos hβ hh.1) hγ.1 hγ.2 hh.1.le ht
  have he : negativeBetaConvolution β γ h (-t) = branchProfile (β + h) (β + h + γ) γ h 0 t := by
    rw [negativeBetaConvolution_eq_betaProfile, branchProfile, logProfile, add_zero, add_zero, add_zero]
  rw [← he, negativeBetaConvolution]
  simp only [sub_neg_eq_add]
  rw [ofReal_integral_eq_lintegral_ofReal hi ?_]
  · rw [← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro s
    by_cases hs : 0 < s
    · have hst : s - -t ∈ Ioi (0 : ℝ) := by change 0 < s - -t; linarith
      simp only [logWeight, sub_neg_eq_add] at hst ⊢
      rw [indicator_of_mem (show s ∈ Ioi 0 from hs), indicator_of_mem hst,
        indicator_of_mem (show s ∈ Ioi 0 from hs),
        ENNReal.ofReal_mul (betaLogKernel_nonneg _ _ hs)]
    · rw [logWeight, indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs), indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs), zero_mul]
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    exact mul_nonneg (betaLogKernel_nonneg _ _ hs) (betaLogKernel_nonneg _ _ (add_pos hs ht))

/-- The reflected convolution density on the positive half-line. -/
theorem convolution_lintegral_positive {β γ h t : ℝ} (hβ : 0 < β)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) :
    (∫⁻ s, logWeight γ (1 - γ) s * logWeight (β + h) (1 - h) (s - t)) =
      ENNReal.ofReal (branchProfile γ (β + h + γ) h γ 0 t) := by
  let L := logWeight γ (1 - γ)
  let R := logWeight (β + h) (1 - h)
  have hL : Measurable L := by unfold L logWeight betaLogKernel; exact Measurable.indicator (by fun_prop) measurableSet_Ioi
  have hR : Measurable R := by unfold R logWeight betaLogKernel; exact Measurable.indicator (by fun_prop) measurableSet_Ioi
  have hmove : (∫⁻ s, L s * R (s - t)) = ∫⁻ s, R s * L (s + t) := by
    have hm : Measurable (fun s => L s * R (s - t)) := hL.mul (hR.comp (measurable_id.sub_const _))
    have hcomp : Measurable (fun s => R s * L (s + t)) := hR.mul (hL.comp (measurable_id.add_const _))
    have hright := ((volume : Measure ℝ).measurePreserving_sub_left (0 : ℝ)).lintegral_comp hcomp
    have hleft := ((volume : Measure ℝ).measurePreserving_sub_left t).lintegral_comp hm
    rw [← hleft, ← hright]
    apply lintegral_congr
    intro x
    change L (t - x) * R (t - x - t) = R (0 - x) * L (0 - x + t)
    rw [zero_sub, show t - x - t = -x by ring, show -x + t = t - x by ring, mul_comm]
  change (∫⁻ s, L s * R (s - t)) = _
  rw [hmove]
  have hi := product_betaLogKernel_integrable hγ.1 (add_pos hβ hh.1) hh.2 hγ.1.le ht
  have he : (∫ s in Ioi (0 : ℝ), betaLogKernel (β + h) (1 - h) s *
      betaLogKernel γ (1 - γ) (s + t)) = branchProfile γ (β + h + γ) h γ 0 t := by
    simp only [branchProfile, logProfile, add_zero]
    simpa only [sub_neg_eq_add, add_comm γ (β + h)] using
      (integral_product_betaLogKernel_eq_profile (a := β + h) (b := 1 - h)
        (p := γ) (d := γ) (y := -t))
  rw [← he, ofReal_integral_eq_lintegral_ofReal hi ?_]
  · rw [← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro s
    by_cases hs : 0 < s
    · have hst : s + t ∈ Ioi (0 : ℝ) := add_pos hs ht
      unfold L R logWeight
      rw [indicator_of_mem (show s ∈ Ioi 0 from hs), indicator_of_mem hst,
        indicator_of_mem (show s ∈ Ioi 0 from hs), ENNReal.ofReal_mul (betaLogKernel_nonneg _ _ hs)]
    · unfold R logWeight
      rw [indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs), indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs), zero_mul]
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    exact mul_nonneg (betaLogKernel_nonneg _ _ hs) (betaLogKernel_nonneg _ _ (add_pos hs ht))

end GrowthFragmentationMartingales.P52
