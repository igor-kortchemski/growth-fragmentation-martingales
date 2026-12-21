/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.NegativeProfile
public import GrowthFragmentationMartingales.Proofs.P52.LogConvolution
public import Mathlib.Analysis.Calculus.ParametricIntegral

public section

open MeasureTheory Set Filter Topology

namespace GrowthFragmentationMartingales.P52

/-- Differentiation of the power of 1-xu shifts both Beta-profile parameters. -/
theorem hasDerivAt_betaProfile {a b d x : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (betaProfile a b d) (d * betaProfile (a + 1) b (d + 1) x) x := by
  let A (u : ℝ) := u ^ (a - 1) * (1 - u) ^ (b - 1)
  let F (z u : ℝ) := A u * (1 - z * u) ^ (-d)
  let F' (z u : ℝ) := d * (u ^ a * (1 - u) ^ (b - 1) * (1 - z * u) ^ (-d - 1))
  let m := (x + 1) / 2
  have hm : x < m := by dsimp [m]; linarith [hx.2]
  have hm' : m < 1 := by dsimp [m]; linarith [hx.2]
  have hsmall : 0 < 1 - m := sub_pos.mpr hm'
  have hμ : IntegrableOn A (Ioo (0 : ℝ) 1) := integrableOn_beta_rpow ha hb
  have hA {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : 0 ≤ A u :=
    mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)
  have hden {u z : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Ioo 0 m) :
      1 - m ≤ 1 - z * u := by linarith [mul_le_of_le_one_right hz.1.le hu.2.le, hz.2]
  have hInt : IntegrableOn (F x) (Ioo 0 1) := by
    refine (hμ.const_mul ((1 - m) ^ (-d))).mono'
      (by unfold F A; fun_prop) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu
    have hz := hden hu ⟨hx.1, hm⟩
    change ‖A u * (1 - x * u) ^ (-d)‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (hA hu) (Real.rpow_nonneg (hsmall.le.trans hz) _)), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hsmall hz (neg_nonpos.mpr hd)) (hA hu)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioo (0 : ℝ) 1)) (F := F)
    (s := Ioo 0 m) (bound := fun u => (d * (1 - m) ^ (-d - 1)) * (u ^ a * (1 - u) ^ (b - 1)))
    (Ioo_mem_nhds hx.1 hm)
    (Eventually.of_forall fun z => (by unfold F A; fun_prop : Measurable (F z)).aestronglyMeasurable)
    hInt (F' := F') (by unfold F'; fun_prop) ?_ ?_ ?_).2
  · convert h using 1
    · rfl
    · unfold F' betaProfile
      rw [← integral_const_mul]
      rw [show a + 1 - 1 = a by ring, show -(d + 1) = -d - 1 by ring]
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu z hz
    have hp := hden hu hz
    have hz₀ : 0 ≤ 1 - z * u := hsmall.le.trans hp
    have hB : 0 ≤ u ^ a * (1 - u) ^ (b - 1) :=
      mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)
    change ‖d * (u ^ a * (1 - u) ^ (b - 1) * (1 - z * u) ^ (-d - 1))‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg hd (mul_nonneg hB (Real.rpow_nonneg hz₀ _)))]
    calc
      _ = (d * (1 - z * u) ^ (-d - 1)) * (u ^ a * (1 - u) ^ (b - 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hsmall hp (by linarith)) hd) hB
  · have hi := integrableOn_beta_rpow (a := a + 1) (by linarith) hb
    rw [show a + 1 - 1 = a by ring] at hi
    exact hi.const_mul _
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu z hz
    have hp : 0 < 1 - z * u := hsmall.trans_le (hden hu hz)
    have harg := ((hasDerivAt_id z).mul_const u).const_sub 1
    have hr := (Real.hasDerivAt_rpow_const (p := -d) (Or.inl hp.ne')).comp z harg
    convert hr.const_mul (A u) using 1
    · rfl
    · dsimp [F', A]
      rw [show u ^ a = u ^ (a - 1) * u by
        rw [← Real.rpow_add_one hu.1.ne', sub_add_cancel]]
      ring

@[expose] noncomputable def logProfile (c a b d y : ℝ) :=
  Real.exp (c * y) * betaProfile a b d (Real.exp y)

theorem hasDerivAt_logProfile {c a b d y : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d)
    (hy : y < 0) :
    HasDerivAt (logProfile c a b d)
      (c * logProfile c a b d y + d * logProfile (c + 1) (a + 1) b (d + 1) y) y := by
  have he : Real.exp y ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr hy⟩
  have hp := (hasDerivAt_betaProfile ha hb hd he).comp y (Real.hasDerivAt_exp y)
  have hc := (Real.hasDerivAt_exp (c * y)).comp y ((hasDerivAt_id y).const_mul c)
  convert hc.fun_mul hp using 1
  · rfl
  · simp only [logProfile, Function.comp_apply, mul_one, add_mul, one_mul, Real.exp_add]
    ring

/-- On the negative half-line, differentiating the Beta convolution by the polynomial
D(D-β) gives the negative-jump profile. This is the pointwise density calculation
before identifying the distributional derivative with the Lévy measure. -/
theorem hasDerivAt_negativeBetaConvolution_compensated {β γ h y : ℝ} (hβ : 0 < β)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioo (0 : ℝ) 1) (hy : y < 0) :
    HasDerivAt (fun t => deriv (negativeBetaConvolution β γ h) t -
        β * negativeBetaConvolution β γ h t)
      (Real.exp ((β + h) * y) * h *
        ((β + h) * (Real.Gamma (β + h + γ) * Real.Gamma (1 - γ) /
          Real.Gamma (β + h + γ + (1 - γ)))) * negativeBetaProfile β γ h (Real.exp y)) y := by
  let c := β + h
  let a := c + γ
  let b := 1 - γ
  have ha : 0 < a := by dsimp [a, c]; linarith [hγ.1, hh.1]
  have hc : 0 < c := add_pos hβ hh.1
  have hb : 0 < b := sub_pos.mpr hγ.2
  have h₀ {t : ℝ} (ht : t < 0) := hasDerivAt_logProfile (c := c) (y := t) ha hb hh.1.le ht
  have h₁ := hasDerivAt_logProfile (c := c + 1) (a := a + 1) (d := h + 1) (y := y)
    (by linarith) hb (by linarith [hh.1]) hy
  have heq : negativeBetaConvolution β γ h = logProfile c a b h := by
    funext t
    exact negativeBetaConvolution_eq_betaProfile
  have hfun : (fun t => deriv (negativeBetaConvolution β γ h) t -
      β * negativeBetaConvolution β γ h t) =ᶠ[𝓝 y]
      fun t => (c - β) * logProfile c a b h t + h * logProfile (c + 1) (a + 1) b (h + 1) t := by
    filter_upwards [Iio_mem_nhds hy] with t ht
    rw [heq, (h₀ ht).deriv]
    ring
  have hf := ((h₀ hy).const_mul (c - β)).add (h₁.const_mul h)
  apply (hf.congr_of_eventuallyEq hfun).congr_deriv
  simp only [logProfile, negativeBetaProfile, c, a, b]
  rw [show (β + h + 1 + 1) * y = (β + h) * y + y + y by ring,
    show (β + h + 1) * y = (β + h) * y + y by ring,
    Real.exp_add, Real.exp_add, Real.exp_add,
    show β + h + γ + 1 + 1 = β + h + γ + 2 by ring, show h + 1 + 1 = h + 2 by ring]
  have hD : (β + h) * (Real.Gamma (β + h + γ) * Real.Gamma (1 - γ) /
        Real.Gamma (β + h + γ + (1 - γ))) ≠ 0 :=
    mul_ne_zero hc.ne' (div_ne_zero (mul_ne_zero (Real.Gamma_pos_of_pos ha).ne'
      (Real.Gamma_pos_of_pos hb).ne') (Real.Gamma_pos_of_pos (add_pos ha hb)).ne')
  rw [mul_assoc (Real.exp ((β + h) * y) * h), mul_comm _ (_ / _), div_mul_cancel₀ _ hD]
  ring

end GrowthFragmentationMartingales.P52
