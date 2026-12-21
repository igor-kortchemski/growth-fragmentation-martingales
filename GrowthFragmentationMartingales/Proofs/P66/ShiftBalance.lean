/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.PackageCutoff
public import GrowthFragmentationMartingales.Proofs.T51.LevyUniqueness

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P66

open N2Shift

/-- The real jump term in the cutoff used in `eq:psi`. -/
noncomputable def paperJump (u y : ℝ) : ℝ := Real.exp (u * y) - 1 + u * N1.compensation y

/-- Real jump term in the Markov-chain limit theorem. -/
noncomputable def realPackageJump (u y : ℝ) : ℝ := Real.exp (u * y) - 1 - u * packageTruncation y

private theorem paperJump_integral {ch : Characteristics} {u : ℝ} (hu : 0 ≤ u) (hf : ch.Psi u ≠ ⊤) :
    Integrable (paperJump u) ch.levy ∧
      (∫ y, paperJump u y ∂ch.levy) =
        (ch.Psi u).toReal + ch.killing - ch.sigmaSq * u ^ 2 / 2 - ch.drift * u := by
  have he (y : ℝ) : ((paperJump u y : ℝ) : ℂ) = N1.jumpTerm (u : ℂ) y := by
    unfold paperJump N1.jumpTerm
    push_cast
    rfl
  have hm := N1.integrable_jumpTerm ch (z := (u : ℂ)) (by simpa) (by
    simpa using N1.integrable_tailTerm ch hu hf)
  have hi : Integrable (fun y => (paperJump u y : ℂ)) ch.levy := by simpa only [he] using hm
  refine ⟨hi.re, ?_⟩
  have h := N1.exponent_real ch hu hf
  unfold N1.exponent at h
  simp_rw [← he] at h
  rw [integral_complex_ofReal] at h
  have hh := congrArg Complex.re h
  simp at hh
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at hh
  linarith

private theorem original_tilt_integral {ch : Characteristics} {w t : ℝ} (hw : 0 < w)
    (ht : 0 ≤ w + t) (hfw : ch.Psi w ≠ ⊤) (hft : ch.Psi (w + t) ≠ ⊤) :
    Integrable (fun y => Real.exp (w * y) * paperJump t y) ch.levy ∧
    (∫ y, Real.exp (w * y) * paperJump t y ∂ch.levy) =
      (∫ y, paperJump (w + t) y ∂ch.levy) -
        (∫ y, paperJump w y ∂ch.levy) + t * cutoffDrift ch w := by
  let g (y : ℝ) := N1.compensation y * (Real.exp (w * y) - 1)
  have heq : g = (Iic (1 : ℝ)).indicator (fun y => (1 - Real.exp y) * (Real.exp (w * y) - 1)) := by
    ext y
    by_cases h : y ≤ 1 <;> simp [g, N1.compensation, h]
  have hg : Integrable g ch.levy := by
    rw [heq, integrable_indicator_iff measurableSet_Iic]
    exact integrableOn_cutoffIntegrand ch hw
  have hgint : (∫ y, g y ∂ch.levy) = cutoffDrift ch w := by
    rw [heq, integral_indicator measurableSet_Iic]
    rfl
  have he (y : ℝ) : Real.exp (w * y) * paperJump t y =
      paperJump (w + t) y - paperJump w y + t * g y := by
    unfold paperJump
    rw [add_mul, Real.exp_add]
    dsimp only [g]
    ring
  have hS := (paperJump_integral ht hft).1
  have hW := (paperJump_integral hw.le hfw).1
  simp_rw [he]
  refine ⟨(hS.sub hW).add (hg.const_mul t), ?_⟩
  rw [integral_add (f := fun y => paperJump (w + t) y - paperJump w y)
    (hS.sub hW) (hg.const_mul t), integral_sub hS hW, integral_const_mul, hgint]

private theorem image_tilt_integral {ch : Characteristics} {w t : ℝ}
    (hw : negativeMoment ch w ≠ ⊤) (hs : negativeMoment ch (w + t) ≠ ⊤) :
    Integrable (fun y => Real.exp (w * y) * paperJump t y) (imageLevy ch) ∧
    (∫ y, Real.exp (w * y) * paperJump t y ∂imageLevy ch) =
      (negativeMoment ch (w + t)).toReal - (negativeMoment ch w).toReal +
        t * compensationDrift ch w := by
  have hmap : Measurable (fun y => Real.exp (w * y) * paperJump t y) := by
    unfold paperJump
    fun_prop
  have hS := integrableOn_negativePower ch hs
  have hW := integrableOn_negativePower ch hw
  have hD := integrableOn_compensationIntegrand ch hw
  have he (y : ℝ) (hy : y ∈ Iio (0 : ℝ)) :
      Real.exp (w * jumpMap y) * paperJump t (jumpMap y) =
        negativePower (w + t) y - negativePower w y + t * (Real.exp y * negativePower w y) := by
    have hcomp : N1.compensation (jumpMap y) = 1 - Real.exp (jumpMap y) :=
      indicator_of_mem (show jumpMap y ∈ Iic (1 : ℝ) from (jumpMap_neg hy).le.trans zero_le_one) _
    unfold paperJump negativePower
    rw [hcomp, exp_mul_jumpMap hy w, exp_mul_jumpMap hy t, exp_jumpMap hy,
      Real.rpow_add (one_sub_exp_pos hy)]
    ring
  have hi : IntegrableOn (fun y => Real.exp (w * jumpMap y) * paperJump t (jumpMap y))
      (Iio (0 : ℝ)) ch.levy :=
    ((hS.sub hW).add (hD.const_mul t)).congr_fun (fun y hy => (he y hy).symm) measurableSet_Iio
  refine ⟨(integrable_map_measure hmap.aestronglyMeasurable measurable_jumpMap.aemeasurable).mpr hi, ?_⟩
  rw [imageLevy, integral_map measurable_jumpMap.aemeasurable hmap.aestronglyMeasurable]
  have hcomp := setIntegral_congr_fun (μ := ch.levy) measurableSet_Iio he
  rw [hcomp, integral_add (f := fun y => negativePower (w + t) y - negativePower w y)
    (hS.sub hW) (hD.const_mul t), integral_sub hS hW, integral_const_mul,
    negativeMoment_toReal_eq_integral ch hs, negativeMoment_toReal_eq_integral ch hw]
  rfl

/-- Difference of two finite cumulants in the cutoff of the chain package.
The difference of arguments may be negative. -/
theorem kappa_difference_eq_package {ch d : Characteristics} (hσ : ch.sigmaSq = 0)
    {w t : ℝ} (hw : 0 < w) (hs : 0 ≤ w + t)
    (hfw : ch.kappa w ≠ ⊤) (hfs : ch.kappa (w + t) ≠ ⊤)
    (hl : d.levy = tiltedLevy ch w) (hd : d.drift = shiftedDrift ch w) :
    Integrable (realPackageJump t) d.levy ∧
      (ch.kappa (w + t)).toReal - (ch.kappa w).toReal =
        packageDrift 1 d * t + ∫ y, realPackageJump t y ∂d.levy := by
  have hfw' := largeMoment_ne_top_of_kappa_ne_top hfw
  have hfs' := largeMoment_ne_top_of_kappa_ne_top hfs
  have hnw := negativeMoment_ne_top_of_kappa_ne_top hfw
  have hns := negativeMoment_ne_top_of_kappa_ne_top hfs
  obtain ⟨hO, hOi⟩ := original_tilt_integral hw hs
    ((psi_ne_top_iff ch w).mpr hfw') ((psi_ne_top_iff ch (w + t)).mpr hfs')
  obtain ⟨hI, hIi⟩ := image_tilt_integral hnw hns
  have hj : Integrable (paperJump t) d.levy := by
    rw [hl, tiltedLevy_eq, integrable_withDensity_iff_integrable_smul'
      (measurable_tiltWeight w) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      baseLevy, integrable_add_measure]
    simpa only [tiltWeight_toReal, smul_eq_mul] using And.intro hO hI
  have hji : (∫ y, paperJump t y ∂d.levy) =
      (∫ y, Real.exp (w * y) * paperJump t y ∂ch.levy) +
        ∫ y, Real.exp (w * y) * paperJump t y ∂imageLevy ch := by
    rw [hl, tiltedLevy_eq, integral_withDensity_eq_integral_toReal_smul
      (measurable_tiltWeight w) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [tiltWeight_toReal, smul_eq_mul, baseLevy]
    exact integral_add_measure hO hI
  have he (y : ℝ) : realPackageJump t y = paperJump t y - t * cutoffChange y := by
    unfold realPackageJump paperJump cutoffChange
    ring
  refine ⟨hj.sub ((integrable_cutoffChange d).const_mul t) |>.congr (Eventually.of_forall fun y => (he y).symm), ?_⟩
  have hP := (paperJump_integral hs ((psi_ne_top_iff ch (w + t)).mpr hfs')).2
  have hW := (paperJump_integral hw.le ((psi_ne_top_iff ch w).mpr hfw')).2
  simp_rw [he]
  rw [integral_sub hj ((integrable_cutoffChange d).const_mul t), integral_const_mul,
    hji, hOi, hIi, hP, hW, packageDrift, hd, shiftedDrift, hσ]
  have hdiff {s : ℝ} (h₁ : largeMoment ch s ≠ ⊤) (h₂ : negativeMoment ch s ≠ ⊤) :
      (ch.kappa s).toReal = (ch.Psi s).toReal + (negativeMoment ch s).toReal := by
    rw [kappa_toReal ch s h₁ h₂, psi_toReal ch s h₁]
  rw [hdiff hfs' hns, hdiff hfw' hnw]
  simp only [NNReal.coe_zero, zero_mul, zero_div, one_mul]
  ring

end GrowthFragmentationMartingales.P66
