/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.ProfileDerivative
public import GrowthFragmentationMartingales.Proofs.P52.Killing
public import GrowthFragmentationMartingales.Proofs.Theorem5_1
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Measure.OpenPos

public section

open MeasureTheory Set
open scoped ENNReal

namespace GrowthFragmentationMartingales.P52

private theorem reflect_mem {x : ℝ} (hx : x ∈ (Ioo (0 : ℝ) 1)) : 1 - x ∈ (Ioo (0 : ℝ) 1) :=
  ⟨sub_pos.mpr hx.2, by linarith [hx.1]⟩

private theorem map_reflect_density {F : ℝ → ℝ≥0∞} :
    (((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).withDensity F).map (fun x => 1 - x) =
      ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).withDensity (fun x => F (1 - x)) := by
  have hm : Measurable (fun x : ℝ => 1 - x) := by fun_prop
  ext s hs
  rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), withDensity_apply _ hs,
    Measure.restrict_restrict (hm hs), Measure.restrict_restrict hs]
  have himg : (fun x : ℝ => 1 - x) '' (s ∩ (Ioo (0 : ℝ) 1)) =
      (fun x : ℝ => 1 - x) ⁻¹' s ∩ (Ioo (0 : ℝ) 1) := by
    ext x
    constructor
    · rintro ⟨u, ⟨hu₁, hu₂⟩, rfl⟩
      exact ⟨by change 1 - (1 - u) ∈ s; rwa [sub_sub_cancel], reflect_mem hu₂⟩
    · rintro ⟨hx₁, hx₂⟩
      exact ⟨1 - x, ⟨hx₁, reflect_mem hx₂⟩, sub_sub_cancel 1 x⟩
  have hinj : InjOn (fun x : ℝ => 1 - x) (s ∩ (Ioo (0 : ℝ) 1)) :=
    fun _ _ _ _ he => sub_right_injective he
  have hd : ∀ x ∈ s ∩ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ => 1 - t) (-1) (s ∩ Ioo 0 1) x :=
    fun x _ => ((hasDerivAt_id x).const_sub 1).hasDerivWithinAt
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul (hs.inter measurableSet_Ioo) hd hinj]
  simp

/-- Symmetry of a continuous nonnegative density is pointwise symmetry on the open ratio interval. -/
theorem eq_reflect_of_withDensity_eq {f : ℝ → ℝ} (hf : Measurable f)
    (hc : ContinuousOn f (Ioo (0 : ℝ) 1)) (hn : ∀ x ∈ (Ioo (0 : ℝ) 1), 0 ≤ f x)
    (hμ : ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (f x)) =
      (((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).withDensity
        (fun x => ENNReal.ofReal (f x))).map (fun x => 1 - x)) :
    ∀ x ∈ (Ioo (0 : ℝ) 1), f x = f (1 - x) := by
  have hm : Measurable (fun x => ENNReal.ofReal (f x)) := ENNReal.measurable_ofReal.comp hf
  have hr : Measurable (fun x : ℝ => ENNReal.ofReal (f (1 - x))) := hm.comp (by fun_prop)
  rw [map_reflect_density] at hμ
  have h := (withDensity_eq_iff_of_sigmaFinite hm.aemeasurable hr.aemeasurable).mp hμ
  have he : f =ᵐ[(volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)] fun x => f (1 - x) := by
    filter_upwards [h, ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx hmem
    have := congrArg ENNReal.toReal hx
    simpa only [ENNReal.toReal_ofReal (hn x hmem),
      ENNReal.toReal_ofReal (hn (1 - x) (reflect_mem hmem))] using this
  have hcr : ContinuousOn (fun x : ℝ => f (1 - x)) (Ioo (0 : ℝ) 1) :=
    hc.comp (by fun_prop) (fun _ hx => reflect_mem hx)
  exact Measure.eqOn_Ioo_of_ae_eq volume he hc hcr

/-- Exponential tilting in logarithmic coordinates multiplies the ratio density by x^(-w). -/
theorem tilted_ratio_eq_density {c : Characteristics} {f : ℝ → ℝ} (hf : Measurable f)
    (hμ : (c.levy.map Real.exp).restrict (Ioo (0 : ℝ) 1) =
      ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (f x))) (w : ℝ) :
    ((c.expTiltedLevy w).map Real.exp).restrict (Ioo (0 : ℝ) 1) =
      ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).withDensity
        (fun x => ENNReal.ofReal (x ^ (-w) * f x)) := by
  let W (x : ℝ) := ENNReal.ofReal (x ^ (-w))
  have hm : Measurable W := by unfold W; fun_prop
  have ht (y : ℝ) : ENNReal.ofReal (Real.exp (-w * y)) = W (Real.exp y) := by
    unfold W
    rw [Real.rpow_def_of_pos (Real.exp_pos y), Real.log_exp, mul_comm y]
  ext s hs
  rw [Measure.restrict_apply hs, Measure.map_apply Real.measurable_exp (hs.inter measurableSet_Ioo),
    Characteristics.expTiltedLevy, withDensity_apply _ (Real.measurable_exp (hs.inter measurableSet_Ioo))]
  simp_rw [ht]
  have hf' : Measurable (fun x => ENNReal.ofReal (f x)) := ENNReal.measurable_ofReal.comp hf
  rw [← setLIntegral_map (hs.inter measurableSet_Ioo) hm Real.measurable_exp,
    ← Measure.restrict_restrict hs, hμ, restrict_withDensity hs,
    lintegral_withDensity_eq_lintegral_mul _ hf' hm,
    withDensity_apply _ hs, Measure.restrict_restrict hs]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (hs.inter measurableSet_Ioo)] with x hx
  change ENNReal.ofReal (f x) * ENNReal.ofReal (x ^ (-w)) = ENNReal.ofReal (x ^ (-w) * f x)
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (show 0 ≤ x from hx.2.1.le) _), mul_comm]

private theorem betaProfile_nonneg {a b d x : ℝ} (hx : x ∈ (Ioo (0 : ℝ) 1)) :
    0 ≤ betaProfile a b d x := by
  apply setIntegral_nonneg measurableSet_Ioo
  intro u hu
  have h : 0 ≤ 1 - x * u :=
    sub_nonneg.mpr ((mul_le_of_le_one_right hx.1.le hu.2.le).trans hx.2.le)
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _)
    (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)) (Real.rpow_nonneg h _)

private theorem negativeBetaProfile_nonneg {β γ h x : ℝ} (hβ : 0 < β)
    (hγ : γ ∈ (Ioo (0 : ℝ) 1)) (hh : h ∈ (Ioo (0 : ℝ) 1)) (hx : x ∈ (Ioo (0 : ℝ) 1)) :
    0 ≤ negativeBetaProfile β γ h x := by
  unfold negativeBetaProfile
  have hc : 0 < β + h := add_pos hβ hh.1
  have ha : 0 < β + h + γ := add_pos hc hγ.1
  have hb : 0 < 1 - γ := sub_pos.mpr hγ.2
  exact div_nonneg
    (add_nonneg (add_nonneg (mul_nonneg hc.le (betaProfile_nonneg hx))
      (mul_nonneg (mul_nonneg (by linarith [hh.1]) hx.1.le) (betaProfile_nonneg hx)))
      (mul_nonneg (mul_nonneg (by linarith [hh.1]) (sq_nonneg _)) (betaProfile_nonneg hx)))
    (mul_nonneg hc.le (div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos ha).le (Real.Gamma_pos_of_pos hb).le)
      (Real.Gamma_pos_of_pos (add_pos ha hb)).le))

private theorem negativeBetaProfile_continuousOn {β γ h : ℝ} (hβ : 0 < β)
    (hγ : γ ∈ (Ioo (0 : ℝ) 1)) (hh : h ∈ (Ioo (0 : ℝ) 1)) :
    ContinuousOn (negativeBetaProfile β γ h) (Ioo (0 : ℝ) 1) := by
  have ha : 0 < β + h + γ := by linarith [hγ.1, hh.1]
  have hb : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hp {a d : ℝ} (ha' : 0 < a) (hd : 0 ≤ d) : ContinuousOn (betaProfile a (1 - γ) d) (Ioo (0 : ℝ) 1) :=
    fun _ hx => (hasDerivAt_betaProfile ha' hb hd hx).continuousAt.continuousWithinAt
  have h₀ := hp ha hh.1.le
  have h₁ := hp (a := β + h + γ + 1) (d := h + 1) (by linarith) (by linarith [hh.1])
  have h₂ := hp (a := β + h + γ + 2) (d := h + 2) (by linarith) (by linarith [hh.1])
  unfold negativeBetaProfile
  exact (((continuousOn_const.mul h₀).add
    ((continuousOn_const.mul continuousOn_id).mul h₁)).add
      ((continuousOn_const.mul (continuousOn_id.pow 2)).mul h₂)).div
    continuousOn_const (fun _ _ => mul_ne_zero (add_pos hβ hh.1).ne'
      (div_ne_zero (mul_ne_zero (Real.Gamma_pos_of_pos ha).ne' (Real.Gamma_pos_of_pos hb).ne')
        (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'))

/-- Identifying the actual ratio density with the differentiated Beta profile suffices to
finish the parameter classification and representation data in Proposition 5.2 (prop:hyper). -/
theorem classification_of_negative_ratio_density {β γ h A : ℝ} {c : Characteristics}
    (hβ : 0 < β) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioo (0 : ℝ) 1) (hA : 0 < A)
    (hΨ : ∀ q ∈ Ioo 0 γ, c.Psi q = (hyperPhi β γ h q : EReal))
    (hF : Measurable (negativeBetaProfile β γ h))
    (hμ : (c.levy.map Real.exp).restrict (Ioo 0 1) =
      ((volume : Measure ℝ).restrict (Ioo 0 1)).withDensity
        (fun x => ENNReal.ofReal (A * x ^ (β + h - 1) * negativeBetaProfile β γ h x))) :
    ((∃ w cL, 0 ≤ w ∧ c.IsLocallyLargestRep w cL) ↔ β = 1 ∧ h ≤ 1 / 2) ∧
    (∀ w cL, 0 ≤ w → c.IsLocallyLargestRep w cL →
      w = 1 + (γ + h) + h ∧
      (cL.killing : ℝ) = 2 * Real.cos (Real.pi * h) * Real.Gamma (2 * (γ + h)) / Real.Gamma (γ + h) ∧
      (cL.killing = 0 ↔ h = 1 / 2) ∧
      (cL.killing = 0 → ∀ q ∈ Ioo (γ + h) (2 * (γ + h) + 1),
        cL.kappa q = (kappaTheta (γ + h) q : EReal))) := by
  have hpars {w : ℝ} {cL : Characteristics} (hw : 0 ≤ w) (hrep : c.IsLocallyLargestRep w cL) :
      β = 1 ∧ w = 1 + (γ + h) + h := by
    obtain ⟨r, hr, hm⟩ := c.exists_exp_moment
    have hsym := (T51.symmetry_and_measure_of_tilted hrep.1 (T51.data_of_rep hw hr hm hrep).2.1).1
    let F (x : ℝ) := A * x ^ (β + h - 1) * negativeBetaProfile β γ h x
    let G (x : ℝ) := x ^ (-w) * F x
    have hpos : ∀ x ∈ (Ioo (0 : ℝ) 1), 0 ≤ F x := fun x hx =>
      mul_nonneg (mul_nonneg hA.le (Real.rpow_nonneg hx.1.le _))
        (negativeBetaProfile_nonneg hβ hγ hh hx)
    have hFm : Measurable F := (measurable_const.mul (by fun_prop)).mul hF
    have hGm : Measurable G := (by fun_prop : Measurable (fun x : ℝ => x ^ (-w))).mul hFm
    have hGc : ContinuousOn G (Ioo (0 : ℝ) 1) := by
      have hid (z : ℝ) : ContinuousOn (fun x : ℝ => x ^ z) (Ioo (0 : ℝ) 1) :=
        continuousOn_id.rpow_const (fun _ hx => Or.inl hx.1.ne')
      exact (hid _).mul ((continuousOn_const.mul (hid _)).mul
        (negativeBetaProfile_continuousOn hβ hγ hh))
    unfold Characteristics.SymmetryTest at hsym
    rw [tilted_ratio_eq_density hFm hμ] at hsym
    have he := eq_reflect_of_withDensity_eq hGm hGc
      (fun x hx => mul_nonneg (Real.rpow_nonneg hx.1.le _) (hpos x hx)) hsym
    apply hyper_parameters_of_negativeBetaProfile_symmetry hβ hγ hh
    intro x hx
    have heq (y : ℝ) (hy : 0 < y) : G y = A * (y ^ (β + h - 1 - w) * negativeBetaProfile β γ h y) := by
      unfold G F
      rw [show β + h - 1 - w = -w + (β + h - 1) by ring, Real.rpow_add hy]
      ring
    exact mul_left_cancel₀ hA.ne' (by simpa only [heq x hx.1, heq (1 - x) (sub_pos.mpr hx.2)] using he x hx)
  have hc : γ + h - h = γ := by ring
  have hrepHalf {w : ℝ} {cL : Characteristics} (hw : 0 ≤ w) (hr : c.IsLocallyLargestRep w cL) :
      h ≤ 1 / 2 := by
    obtain ⟨h₁, h₂⟩ := hpars hw hr
    rw [h₂] at hr
    exact gammah_le_half_of_rep_at_shift hh (by rwa [hc]) (by rwa [hc, ← h₁]) hr
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨w, cL, hw, hr⟩
    exact ⟨(hpars hw hr).1, hrepHalf hw hr⟩
  · rintro ⟨rfl, hhalf⟩
    obtain ⟨cL, hr, _⟩ := exists_rep_of_beta_one (θ := γ + h) hh hhalf (by rwa [hc])
      (by rwa [hc])
    exact ⟨_, cL, by linarith [hγ.1, hh.1], hr⟩
  · intro w cL hw hr
    obtain ⟨h₁, h₂⟩ := hpars hw hr
    have hhalf := hrepHalf hw hr
    rw [h₂] at hr
    exact ⟨h₂, rep_data_of_beta_one_at_shift hh hhalf (by rwa [hc]) (by rwa [hc, ← h₁]) hr⟩

end GrowthFragmentationMartingales.P52
