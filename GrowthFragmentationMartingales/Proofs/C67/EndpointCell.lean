/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.CellIdentification
public import PlanarMapsGrowthFragmentations.Proofs.Lemma13PerimeterLaw
public import PlanarMapsGrowthFragmentations.Proofs.Theorem1Core
public import GrowthFragmentationMartingales.Proofs.KappaTheta.Endpoint

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.C67

/-- The locally largest endpoint characteristics in Corollary 6.7 (cor:area)
are the critical triangulation characteristics at the corresponding time speed. -/
theorem endpoint_Psi_eq_triangle {cL : Characteristics}
    (hL : IsKappaThetaCell (3 / 2) cL) (q : ℝ) :
    cL.Psi q = ((KappaTheta.densityConstant (3 / 2) *
      PlanarMapsGrowthFragmentations.Psi q : ℝ) : EReal) := by
  rw [P66.kappaThetaCell_unique (by norm_num) hL KappaTheta.isKappaThetaCell_three_halves]
  have hn := KappaTheta.ae_levyMeasure_three_halves_negative
  have hs : (KappaTheta.levyMeasure (3 / 2)).restrict (Iic 1) = KappaTheta.levyMeasure (3 / 2) :=
    Measure.restrict_eq_self_of_ae_mem (hn.mono fun _ hy => hy.le.trans zero_le_one)
  have hl : (KappaTheta.levyMeasure (3 / 2)).restrict (Ioi 1) = 0 := by
    apply Measure.restrict_eq_zero.mpr
    have hev : ∀ᵐ y ∂KappaTheta.levyMeasure (3 / 2), y ∉ Ioi (1 : ℝ) :=
      hn.mono fun _ hy hy' => (hy.le.trans zero_le_one).not_gt hy'
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hev
  have hp :
      (∫ x, (Real.exp (q * Real.log x) - 1 + q * (1 - Real.exp (Real.log x)))
        ∂PlanarMapsGrowthFragmentations.nu) =
      ∫ x, (x ^ q - 1 + q * (1 - x)) ∂PlanarMapsGrowthFragmentations.nu := by
    apply integral_congr_ae
    filter_upwards [PlanarMapsGrowthFragmentations.K2.ae_nu_mem] with x hx
    have hx₀ : 0 < x := by linarith [hx.1]
    simp only [Real.exp_log hx₀, Real.rpow_def_of_pos hx₀, mul_comm q (Real.log x)]
  unfold Characteristics.Psi KappaTheta.characteristics PlanarMapsGrowthFragmentations.Psi
  rw [hs, hl, lintegral_zero_measure, EReal.coe_ennreal_zero, add_zero,
    KappaTheta.integral_levyMeasure_three_halves _ (by fun_prop), hp, EReal.coe_eq_coe_iff]
  simp only [NNReal.coe_zero, neg_zero, zero_mul, zero_div, zero_add]
  ring

/-- A driver of the locally largest endpoint cell at the triangulation
time speed satisfies the driving-law hypotheses of Proposition 9. -/
theorem isXi_endpoint_driver {cL : Characteristics} (hL : IsKappaThetaCell (3 / 2) cL)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver cL ξ ζ μ) :
    PlanarMapsGrowthFragmentations.IsXi
      (fun w t => ξ w ((1 / KappaTheta.densityConstant (3 / 2)).toNNReal * t)) μ := by
  let D := KappaTheta.densityConstant (3 / 2)
  let a := (1 / D).toNNReal
  have hD : 0 < D := KappaTheta.densityConstant_pos (by norm_num)
  have ha : (a : ℝ) = 1 / D := Real.coe_toNNReal _ (by positivity)
  have hm : Monotone (fun t : ℝ≥0 => a * t) := fun _ _ h => mul_le_mul_right h _
  refine ⟨fun t => hξ.measurable (a * t), Eventually.of_forall fun w =>
    PlanarMapsGrowthFragmentations.isCadlag_comp_monotone (hξ.cadlag w) (by fun_prop) hm,
    Eventually.of_forall fun w => by simpa only [mul_zero] using hξ.zero w, ?_, ?_⟩
  · intro n t ht
    exact hξ.indep n (fun i => a * t i) (hm.comp ht)
  · intro s t hst q hq
    change ProbabilityTheory.mgf (fun w => ξ w (a * t) - ξ w (a * s)) μ q = _
    rw [hξ.laplace _ _ (hm hst) q hq ((endpoint_Psi_eq_triangle hL q).trans_ne
      (EReal.coe_ne_top _)), endpoint_Psi_eq_triangle hL q, hL.1,
      EReal.toReal_coe, NNReal.coe_zero, add_zero]
    congr 1
    push_cast
    rw [ha]
    change (1 / D * t - 1 / D * s) * (D * _) = _
    field_simp

/-- The locally largest perimeter of the endpoint triangulations converges
to the cell with cumulant specified in Corollary 6.7 (cor:area). -/
theorem tendstoInLaw_endpoint_perimeter {cL : Characteristics}
    (hL : IsKappaThetaCell (3 / 2) cL)
    {A : PlanarMapsGrowthFragmentations.PeelingAlgorithm} (hA : A.IsLayers)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver cL ξ ζ μ) :
    PlanarMapsGrowthFragmentations.TendstoInLaw atTop PlanarMapsGrowthFragmentations.boltzmann
      (PlanarMapsGrowthFragmentations.Lemma13Geometry.rootPerimeterPath A) μ
      (fun w t => cellProcess (-(3 / 2)) 1 (ξ w) (ζ w)
        ((1 / KappaTheta.densityConstant (3 / 2)).toNNReal *
          (2 * PlanarMapsGrowthFragmentations.tTri * t))) := by
  let := hξ.isProbabilityMeasure
  let a := (1 / KappaTheta.densityConstant (3 / 2)).toNNReal
  have ha : 0 < a := Real.toNNReal_pos.mpr <| one_div_pos.mpr <|
    KappaTheta.densityConstant_pos (by norm_num)
  apply PlanarMapsGrowthFragmentations.Theorem1Node.TendstoInLaw.congr_ae
    (PlanarMapsGrowthFragmentations.Lemma13Geometry.tendstoInLaw_rootPerimeterPath hA
      (isXi_endpoint_driver hL hξ))
  · exact fun _ => Eventually.of_forall (fun _ => rfl)
  · filter_upwards [DriverLLN.ae_lifetime_eq_top cL ξ ζ μ hξ hL.1] with w hw
    funext t
    rw [PlanarMapsGrowthFragmentations.cellXTilde]
    change SelfSimilarMarkovChains.lamperti (3 / 2) (fun u => ξ w (a * u))
      (2 * PlanarMapsGrowthFragmentations.tTri * t) = _
    rw [PlanarMapsGrowthFragmentations.D61.lamperti_accelerate ha (hξ.cadlag w)]
    change SelfSimilarMarkovChains.lamperti (3 / 2) (ξ w)
      (a * (2 * PlanarMapsGrowthFragmentations.tTri * t)) = _
    rw [P66.lamperti_eq_cellProcess_top, hw]

end GrowthFragmentationMartingales.C67
