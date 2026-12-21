/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P22.LevyMoments
public import GrowthFragmentationMartingales.Proofs.ExistsCellDriving

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open BGW.Probability
namespace GrowthFragmentationMartingales.N5

private noncomputable def cutLargePositive (c : Characteristics) : Characteristics :=
  { c with
    levy := c.levy.restrict (Iic 1)
    levy_zero := by
      rw [Measure.restrict_apply (measurableSet_singleton _)]
      refine le_antisymm ((measure_mono inter_subset_left).trans_eq c.levy_zero) zero_le
    lintegral_min_sq_lt_top :=
      (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt c.lintegral_min_sq_lt_top
    exists_exp_moment := by
      refine ⟨1, zero_lt_one, ?_⟩
      rw [Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Iic, Ioc_self,
        Measure.restrict_empty, lintegral_zero_measure]
      exact ENNReal.zero_lt_top }

private theorem cutLargePositive_psi_ne_top (c : Characteristics) (q : ℝ) :
    (cutLargePositive c).Psi q ≠ ⊤ := by
  unfold Characteristics.Psi
  change _ + ((∫⁻ y in Ioi 1, ENNReal.ofReal (Real.exp (q * y) - 1)
    ∂c.levy.restrict (Iic 1) : ℝ≥0∞) : EReal) ≠ ⊤
  rw [Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Iic, Ioc_self, Measure.restrict_empty,
    lintegral_zero_measure, EReal.coe_ennreal_zero, add_zero]
  exact EReal.coe_ne_top _

private theorem largePositive_lt_top (c : Characteristics) : c.levy (Ioi 1) < ⊤ := by
  obtain ⟨r, hr, hfin⟩ := c.exists_exp_moment
  have he : (∫⁻ _ : ℝ in Ioi (1 : ℝ), (1 : ℝ≥0∞) ∂c.levy) = c.levy (Ioi 1) := by
    simp
  rw [← he]
  refine (lintegral_mono_ae ?_).trans_lt hfin
  filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (1 : ℝ)))] with y hy
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (mul_nonneg hr.le (zero_le_one.trans hy.le)))

private theorem exponent_split (c : Characteristics) (u : ℝ) :
    N1.exponent c ((u : ℂ) * Complex.I) =
      N1.exponent (cutLargePositive c) ((u : ℂ) * Complex.I) +
        ∫ y in Ioi 1, (Complex.exp ((u : ℂ) * Complex.I * y) - 1) ∂c.levy := by
  let z : ℂ := (u : ℂ) * Complex.I
  have hre : z.re = 0 := by simp [z, Complex.mul_re]
  have hi : Integrable (N1.jumpTerm z) c.levy :=
    N1.integrable_jumpTerm c hre.ge (by simp [hre, N1.tailTerm])
  have hs := integral_add_compl (s := Iic (1 : ℝ)) measurableSet_Iic hi
  rw [compl_Iic] at hs
  have he : (∫ y in Ioi 1, N1.jumpTerm z y ∂c.levy) =
      ∫ y in Ioi 1, (Complex.exp (z * y) - 1) ∂c.levy := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hn : y ∉ Iic (1 : ℝ) := not_le_of_gt hy
    simp [N1.jumpTerm, N1.compensation, hn]
  change N1.exponent c z = N1.exponent (cutLargePositive c) z + _
  unfold N1.exponent
  change (c.sigmaSq : ℂ) * z ^ 2 / 2 + c.drift * z + (∫ y, N1.jumpTerm z y ∂c.levy) =
    (c.sigmaSq : ℂ) * z ^ 2 / 2 + c.drift * z + (∫ y in Iic 1, N1.jumpTerm z y ∂c.levy) +
      (∫ y in Ioi 1, (Complex.exp (z * y) - 1) ∂c.levy)
  rw [← hs, he]
  ring

/-- Beyond the domain of the Laplace exponent, the driver has infinite exponential
moment at every strictly positive time. -/
theorem lintegral_driver_exp_of_psi_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} {c : Characteristics} (hξ : IsDriver c ξ ζ μ)
    {q : ℝ} (hq : 0 ≤ q) (hψ : c.Psi q = ⊤) {s : ℝ≥0} (hs : 0 < s) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (q * ξ w s)) ∂μ) = ⊤ := by
  obtain ⟨Ω₀, m₀, ν, ξ₀, ζ₀, h₀⟩ := exists_driver (cutLargePositive c)
  let := h₀.isProbabilityMeasure
  let := hξ.isProbabilityMeasure
  let Js : FiniteMeasure ℝ := ⟨s • c.levy.restrict (Ioi 1),
    ⟨by rw [Measure.smul_apply, Measure.restrict_apply_univ]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top (largePositive_lt_top c)⟩⟩
  let C := (compoundPoisson Js : Measure ℝ)
  let D := ν.map (fun w => ξ₀ w s)
  have he : μ.map (fun w => ξ w s) = D ∗ C := by
    apply Measure.ext_of_charFun
    funext u
    have hc := N4.charFun_map_increment hξ (s := 0) (t := s) zero_le u
    have hd := N4.charFun_map_increment h₀ (s := 0) (t := s) zero_le u
    simp only [hξ.zero, h₀.zero, sub_zero, NNReal.coe_zero] at hc hd
    change charFun (μ.map (fun w => ξ w s)) u = charFun (D ∗ C) u
    rw [charFun_conv, hc, show charFun D u = _ from hd]
    have hi : Integrable (fun y : ℝ => Real.exp ((((u : ℂ) * Complex.I).re) * y))
        (Js : Measure ℝ) := by simp [Complex.mul_re]
    have hCchar : charFun C u =
        Complex.exp (∫ y, (Complex.exp ((u : ℂ) * Complex.I * y) - 1) ∂(Js : Measure ℝ)) :=
      (complexMGF_id_mul_I (μ := C) u).symm.trans (N1.complexMGF_compoundPoisson _ _ hi)
    rw [hCchar, exponent_split, mul_add, Complex.exp_add]
    congr 2
    change _ = ∫ y, (Complex.exp ((u : ℂ) * Complex.I * y) - 1)
      ∂(s • c.levy.restrict (Ioi 1))
    rw [← Measure.coe_nnreal_smul, integral_smul_measure]
    simp
  have hJs : (∫⁻ y, ENNReal.ofReal (Real.exp (q * y)) ∂(Js : Measure ℝ)) = ⊤ := by
    have hL : N2Shift.largeMoment c q = ⊤ := by
      by_contra hn
      exact ((N2Shift.psi_ne_top_iff c q).mpr hn) hψ
    have hm : (∫⁻ y in Ioi 1, ENNReal.ofReal (Real.exp (q * y)) ∂c.levy) = ⊤ :=
      top_unique (hL ▸ lintegral_mono (fun y =>
        ENNReal.ofReal_le_ofReal (sub_le_self _ zero_le_one)))
    change (∫⁻ y, ENNReal.ofReal (Real.exp (q * y)) ∂(s • c.levy.restrict (Ioi 1))) = ⊤
    rw [lintegral_smul_measure, hm]
    change (s : ℝ≥0∞) * ⊤ = ⊤
    exact ENNReal.mul_top (by exact_mod_cast hs.ne')
  have hC : (∫⁻ y, ENNReal.ofReal (Real.exp (q * y)) ∂C) = ⊤ := by
    unfold C
    rw [coe_compoundPoisson_eq_sum_convPow, lintegral_sum_measure]
    have hOne : convPow (Js : Measure ℝ) 1 = Js := by simp [convPow]
    apply top_unique
    calc
      ⊤ = ∫⁻ y, ENNReal.ofReal (Real.exp (q * y)) ∂(ENNReal.ofReal
          (Real.exp (-(Js.mass : ℝ)) / ((1 : ℕ).factorial : ℝ)) • convPow (Js : Measure ℝ) 1) := by
        rw [hOne, lintegral_smul_measure, hJs, smul_eq_mul, ENNReal.mul_top (by positivity)]
      _ ≤ _ := ENNReal.le_tsum (f := fun i : ℕ => ∫⁻ y, ENNReal.ofReal (Real.exp (q * y))
        ∂(ENNReal.ofReal (Real.exp (-(Js.mass : ℝ)) / (i.factorial : ℝ)) • convPow (Js : Measure ℝ) i)) 1
  let E (y : ℝ) := ENNReal.ofReal (Real.exp (q * y))
  have hE : Measurable E := by fun_prop
  have hD : (∫⁻ y, E y ∂D) ≠ 0 := by
    rw [lintegral_map hE (h₀.measurable s),
      lintegral_driver_exp h₀ hq (cutLargePositive_psi_ne_top c q)]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  change (∫⁻ w, E (ξ w s) ∂μ) = ⊤
  rw [← lintegral_map hE (hξ.measurable s), he]
  change (∫⁻ y, E y ∂(D.prod C).map (fun p => p.1 + p.2)) = ⊤
  have hsum : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
  rw [lintegral_map hE hsum]
  have hw (p : ℝ × ℝ) : E (p.1 + p.2) = E p.1 * E p.2 := by
    simp only [E, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp_rw [hw]
  rw [lintegral_prod_mul hE.aemeasurable hE.aemeasurable, hC, ENNReal.mul_top hD]

end GrowthFragmentationMartingales.N5
