/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.HyperLevy

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace GrowthFragmentationMartingales.P52

open N2Shift

private noncomputable def convolutionNegative (β γ h : ℝ) :=
  branchProfile (β + h) (β + h + γ) γ h 0

private noncomputable def convolutionPositive (β γ h : ℝ) :=
  branchProfile γ (β + h + γ) h γ 0

private theorem convolution_exp_split {β γ h z : ℝ} (hβ : 0 < β)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hz₁ : -(β + h) < z) (hz₂ : z < γ) :
    (∫ y, Real.exp (z * y) ∂hyperConvolution β γ h) =
      (∫ t in Ioi (0 : ℝ), Real.exp (-z * t) * convolutionNegative β γ h t) +
        (∫ t in Ioi (0 : ℝ), Real.exp (z * t) * convolutionPositive β γ h t) := by
  let W (y : ℝ) := ∫⁻ t, logWeight γ (1 - γ) t * logWeight (β + h) (1 - h) (t - y)
  have hW : Measurable W :=
    (show Measurable (fun p : ℝ × ℝ =>
      logWeight γ (1 - γ) p.2 * logWeight (β + h) (1 - h) (p.2 - p.1)) from
      ((measurable_logWeight _ _).comp measurable_snd).mul
        ((measurable_logWeight _ _).comp (by fun_prop))).lintegral_prod_right'
  have hWn {t : ℝ} (ht : 0 < t) : W (-t) = ENNReal.ofReal (convolutionNegative β γ h t) :=
    convolution_lintegral_negative hβ hγ hh ht
  have hWp {t : ℝ} (ht : 0 < t) : W t = ENNReal.ofReal (convolutionPositive β γ h t) :=
    convolution_lintegral_positive hβ hγ hh ht
  have hfinite : ∀ᵐ y ∂(volume : Measure ℝ), W y < ∞ := by
    filter_upwards [(volume : Measure ℝ).ae_ne (0 : ℝ)] with y hy
    rcases hy.lt_or_gt with h | h
    · have he := hWn (neg_pos.mpr h)
      rw [neg_neg] at he
      rw [he]
      exact ENNReal.ofReal_lt_top
    · rw [hWp h]
      exact ENNReal.ofReal_lt_top
  obtain ⟨α, hm, hα₂⟩ := exists_between (show max 1 (γ + h) < 2 from
    max_lt (by norm_num) (by linarith [hγ.2, hh.2]))
  have hα₁ := (le_max_left 1 (γ + h)).trans_lt hm
  have hα := (le_max_right 1 (γ + h)).trans_lt hm
  have hA : 0 < β + h + γ := by linarith [hh.1, hγ.1]
  have hK : 0 ≤ β + h + γ + 1 - γ - h := by linarith
  have hK' : 0 ≤ β + h + γ + 1 - h - γ := by linarith
  have hn := branchProfile_halfLineBounds (add_pos hβ hh.1) hA hK hγ hh.1.le
    (j := 0) le_rfl hα₁ hα
  have hp := branchProfile_halfLineBounds hγ.1 hA hK' hh hγ.1.le (j := 0) le_rfl hα₁ (by linarith)
  have hin := ((exp_halfLineBounds (z := -z) (r := -z) le_rfl).mul hn).integrableOn
    ((by fun_prop : Measurable fun t : ℝ => Real.exp (-z * t)).mul
      (measurable_branchProfile _ _ _ _ _)) (by linarith) (by linarith)
  have hip := ((exp_halfLineBounds (z := z) (r := z) le_rfl).mul hp).integrableOn
    ((by fun_prop : Measurable fun t : ℝ => Real.exp (z * t)).mul
      (measurable_branchProfile _ _ _ _ _)) (by linarith) (by linarith)
  let F (y : ℝ) := (W y).toReal * Real.exp (z * y)
  have hFn : ∀ t > 0, F (-t) = Real.exp (-z * t) * convolutionNegative β γ h t := by
    intro t ht
    dsimp only [F]
    rw [hWn ht]
    unfold convolutionNegative
    rw [ENNReal.toReal_ofReal (branchProfile_nonneg ht), mul_neg, neg_mul, mul_comm]
  have hFp : ∀ t > 0, F t = Real.exp (z * t) * convolutionPositive β γ h t := by
    intro t ht
    dsimp only [F]
    rw [hWp ht]
    unfold convolutionPositive
    rw [ENNReal.toReal_ofReal (branchProfile_nonneg ht), mul_comm]
  have hneg : IntegrableOn (fun t => F (-t)) (Ioi 0) :=
    IntegrableOn.congr_fun hin (fun t ht => (hFn t ht).symm) measurableSet_Ioi
  have hpos : IntegrableOn F (Ioi 0) :=
    IntegrableOn.congr_fun hip (fun t ht => (hFp t ht).symm) measurableSet_Ioi
  have hmap := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Iio 0 = Ioi 0 := by ext; simp
  have hneg' : IntegrableOn F (Iio (0 : ℝ)) := by
    apply (hmap.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mp
    rwa [hpre]
  rw [hyperConvolution_eq_density hβ hγ hh,
    integral_withDensity_eq_integral_toReal_smul hW hfinite]
  change (∫ y, F y) = _
  rw [← integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi]
  · rw [compl_Ioi, integral_Iic_eq_integral_Iio, add_comm]
    have hn' := hmap.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding F (Iio (0 : ℝ))
    rw [hpre] at hn'
    rw [← hn']
    congr 1
    · exact setIntegral_congr_fun measurableSet_Ioi hFn
    · exact setIntegral_congr_fun measurableSet_Ioi hFp
  · have hi : IntegrableOn F (Ioi (0 : ℝ) ∪ Iio 0) := hpos.union hneg'
    have he : Ioi (0 : ℝ) ∪ Iio 0 =ᵐ[(volume : Measure ℝ)] univ := by
      filter_upwards [(volume : Measure ℝ).ae_ne (0 : ℝ)] with x hx
      exact propext (iff_of_true (hx.lt_or_gt.elim Or.inr Or.inl) (mem_univ x))
    simpa only [integrableOn_univ] using (integrableOn_congr_set_ae he).mp hi

private theorem compensated_hyper_integrable {β γ h z : ℝ} (hβ : 0 < β)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioo (0 : ℝ) 1) (hz₁ : -(β + h) < z) (hz₂ : z < γ) :
    IntegrableOn (fun t => compensatedExp (-z) t * hyperNegative β γ h t) (Ioi 0) ∧
      IntegrableOn (fun t => compensatedExp z t * hyperPositive β γ h t) (Ioi 0) := by
  obtain ⟨α, hα, hn, hp⟩ := hyperDensity_bounds hβ hγ hh
  obtain ⟨rN, hrN, hrNp⟩ := exists_between (show max 0 (-z) < β + h from
    max_lt (add_pos hβ hh.1) (by linarith))
  obtain ⟨rP, hrP, hrPp⟩ := exists_between (max_lt hγ.1 hz₂)
  exact ⟨((compensatedExp_halfLineBounds ((le_max_left _ _).trans_lt hrN)
      ((le_max_right _ _).trans hrN.le)).mul hn).integrableOn
      ((by unfold compensatedExp; fun_prop : Measurable (compensatedExp (-z))).mul
        (measurable_hyperNegative _ _ _)) (by linarith [hα.2]) (by linarith),
    ((compensatedExp_halfLineBounds ((le_max_left _ _).trans_lt hrP)
      ((le_max_right _ _).trans hrP.le)).mul hp).integrableOn
      ((by unfold compensatedExp; fun_prop : Measurable (compensatedExp z)).mul
        (measurable_hyperPositive _ _ _)) (by linarith [hα.2]) (by linarith)⟩

theorem compensated_hyper_integral {β γ h z : ℝ} (hβ : 0 < β)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Ioo (-(β + h)) γ) :
    Integrable (compensatedExp z) (hyperLevy β γ h) ∧
      (∫ y, compensatedExp z y ∂hyperLevy β γ h) =
        hyperPhi β γ h z -
          β * z * (∫ _, (1 : ℝ) ∂hyperConvolution β γ h) / hyperNormalizer γ h := by
  have hneg : -(β + h) < z := hz.1
  obtain ⟨hin, hip⟩ := compensated_hyper_integrable hβ hγ hh hneg hz.2
  have hreflect (t : ℝ) : compensatedExp z (-t) = compensatedExp (-z) t := by
    unfold compensatedExp
    rw [mul_neg, neg_mul]
  have hp := hyperLevy_integral hβ hγ hh (f := compensatedExp z) (by unfold compensatedExp; fun_prop)
    (by simpa only [hreflect] using hin) hip
  refine ⟨hp.1, ?_⟩
  rw [hp.2]
  simp only [hreflect]
  have hA : 0 < β + h + γ := by linarith [hh.1, hγ.1]
  have hk : 0 ≤ β + h + γ + 1 - γ - h := by linarith
  have hk' : 0 ≤ β + h + γ + 1 - h - γ := by linarith
  have hn_eq := integral_compensated_branch (δ := β) (z := -z)
    (add_pos hβ hh.1) hA hk hγ hh (by linarith)
  have hp_eq := integral_compensated_branch (δ := -β) (z := z) hγ.1 hA hk' hh hγ hz.2
  rw [hyperPhi_eq_convolution_transform_on_strip hβ hh hγ hz, ← show hyperNormalizer γ h =
    Real.Gamma (1 - γ) * Real.Gamma (1 - h) from rfl,
    convolution_exp_split hβ hγ hh hneg hz.2]
  have hm := convolution_exp_split (z := 0) hβ hγ hh (by linarith [hh.1]) hγ.1
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at hm
  rw [hm, hyperNegative, hyperPositive, hn_eq, hp_eq]
  obtain ⟨α, hα, ha⟩ := exists_between (show max 1 (γ + h) < 2 from
    max_lt (by norm_num) (by linarith [hγ.2, hh.2]))
  have hα₁ := (le_max_left 1 (γ + h)).trans_lt hα
  have hα' := (le_max_right 1 (γ + h)).trans_lt hα
  have hn := branchProfile_halfLineBounds (add_pos hβ hh.1) hA hk hγ hh.1.le
    (j := 0) le_rfl hα₁ hα'
  have hp := branchProfile_halfLineBounds hγ.1 hA hk' hh hγ.1.le (j := 0) le_rfl hα₁ (by linarith)
  have hin₀ := hn.integrableOn (measurable_branchProfile _ _ _ _ _) (by linarith) (by linarith [hh.1])
  have hip₀ := hp.integrableOn (measurable_branchProfile _ _ _ _ _) (by linarith) (by linarith [hγ.1])
  have hin₁ := ((exp_halfLineBounds (z := -z) (r := -z) le_rfl).mul hn).integrableOn
    ((by fun_prop : Measurable fun t : ℝ => Real.exp (-z * t)).mul (measurable_branchProfile _ _ _ _ _))
    (by linarith) (by linarith)
  have hip₁ := ((exp_halfLineBounds (z := z) (r := z) le_rfl).mul hp).integrableOn
    ((by fun_prop : Measurable fun t : ℝ => Real.exp (z * t)).mul (measurable_branchProfile _ _ _ _ _))
    (by linarith) (by linarith [hz.2])
  have he (s δ : ℝ) (P : ℝ → ℝ)
      (h0 : IntegrableOn P (Ioi 0))
      (h1 : IntegrableOn (fun t => Real.exp (s * t) * P t) (Ioi 0)) :
      (∫ t in Ioi (0 : ℝ), (s * (s - δ) * Real.exp (s * t) + δ * s) * P t) =
        s * (s - δ) * (∫ t in Ioi (0 : ℝ), Real.exp (s * t) * P t) +
          δ * s * ∫ t in Ioi (0 : ℝ), P t := by
    have heq (t : ℝ) : (s * (s - δ) * Real.exp (s * t) + δ * s) * P t =
        (s * (s - δ)) * (Real.exp (s * t) * P t) + (δ * s) * P t := by ring
    simp_rw [heq]
    rw [integral_add (h1.const_mul _) (h0.const_mul _), integral_const_mul, integral_const_mul]
  rw [he _ _ _ hin₀ hin₁, he _ _ _ hip₀ hip₁]
  unfold convolutionNegative convolutionPositive
  ring

/-- The linear correction between the all-jump compensation and the cutoff convention. -/
noncomputable def cutoffAdjustment (y : ℝ) : ℝ :=
  if y ≤ 1 then y + 1 - Real.exp y else y

private theorem cutoffAdjustment_integrable {β γ h : ℝ} (hβ : 0 < β)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioo (0 : ℝ) 1) :
    Integrable cutoffAdjustment (hyperLevy β γ h) := by
  have hm : Measurable cutoffAdjustment := by
    exact Measurable.ite measurableSet_Iic (by fun_prop) measurable_id
  obtain ⟨α, hα, hn, hp⟩ := hyperDensity_bounds hβ hγ hh
  obtain ⟨rN, hrN, hrNp⟩ := exists_between (show 0 < β + h from add_pos hβ hh.1)
  obtain ⟨rP, hrP, hrPp⟩ := exists_between hγ.1
  have hn' := (((compensatedExp_halfLineBounds (z := -1) hrN (by linarith)).const_mul (-1)).mul hn
    ).integrableOn (((by unfold compensatedExp; fun_prop : Measurable (compensatedExp (-1))).const_mul (-1)).mul
        (measurable_hyperNegative _ _ _)) (by linarith [hα.2]) (by linarith)
  have hintN : IntegrableOn (fun t => cutoffAdjustment (-t) * hyperNegative β γ h t) (Ioi 0) :=
    IntegrableOn.congr_fun hn' (fun t ht => by
      have h : -t ≤ 1 := by linarith [show 0 < t from ht]
      rw [cutoffAdjustment, ite_eq_left h, compensatedExp, neg_one_mul]
      ring) measurableSet_Ioi
  have htestP : HalfLineBounds cutoffAdjustment 2 (-rP) := by
    obtain ⟨C, hC, hnear, _⟩ := (compensatedExp_halfLineBounds (z := 1) (r := 1)
      (by norm_num) le_rfl).const_mul (-1)
    let B := C + 1 + rP⁻¹ + ‖cutoffAdjustment 1‖
    have hB : 0 < B := by dsimp [B]; positivity
    refine ⟨B, hB, ?_, ?_⟩
    · intro t ht
      rw [cutoffAdjustment, ite_eq_left ht.2.le,
        show t + 1 - Real.exp t = (-1 : ℝ) * compensatedExp 1 t by unfold compensatedExp; ring]
      exact (hnear _ ht).trans (mul_le_mul_of_nonneg_right
        (by dsimp only [B]; have hn := inv_nonneg.mpr hrP.le; have hk := norm_nonneg (cutoffAdjustment 1); linarith only [hn, hk])
        (Real.rpow_nonneg ht.1.le _))
    · intro t ht
      have ht' : 1 ≤ t := ht
      by_cases he : t ≤ 1
      · have ht₁ := le_antisymm he ht'
        subst t
        rw [neg_neg, mul_one]
        exact (show ‖cutoffAdjustment 1‖ ≤ B by dsimp only [B]; have hn := inv_nonneg.mpr hrP.le; linarith only [hC, hn]).trans
          (le_mul_of_one_le_right hB.le (Real.one_le_exp hrP.le))
      · rw [cutoffAdjustment, ite_eq_right he, Real.norm_of_nonneg (zero_le_one.trans ht'), neg_neg]
        have hbound : t ≤ rP⁻¹ * Real.exp (rP * t) := by
          rw [← div_eq_inv_mul]
          exact (le_div_iff₀ hrP).mpr (by linarith [Real.add_one_le_exp (rP * t)])
        exact hbound.trans (mul_le_mul_of_nonneg_right
          (by dsimp only [B]; have hk := norm_nonneg (cutoffAdjustment 1); linarith only [hC, hk]) (Real.exp_pos _).le)
  exact (hyperLevy_integral hβ hγ hh hm hintN ((htestP.mul hp).integrableOn
    (hm.mul (measurable_hyperPositive _ _ _)) (by linarith [hα.2]) (by linarith))).1

/-- The characteristics reconstructed from the Beta convolution. -/
noncomputable def hyperCharacteristics {β γ h : ℝ} (hβ : 0 < β)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioo (0 : ℝ) 1) : Characteristics where
  sigmaSq := 0
  drift := β * (∫ _, (1 : ℝ) ∂hyperConvolution β γ h) / hyperNormalizer γ h -
    ∫ y, cutoffAdjustment y ∂hyperLevy β γ h
  levy := hyperLevy β γ h
  killing := 0
  levy_zero := hyperLevy_zero β γ h
  lintegral_min_sq_lt_top := hyperLevy_min_sq hβ hγ hh
  exists_exp_moment := ⟨γ / 2, by linarith [hγ.1], hyperLevy_exp hβ hγ hh (by linarith [hγ.1])⟩

/-- The compensated integration by parts identifies the reconstructed exponent on the
positive moment interval of eq:phiplus. -/
theorem hyperCharacteristics_psi {β γ h q : ℝ} (hβ : 0 < β)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo 0 γ) :
    (hyperCharacteristics hβ hγ hh).Psi q = (hyperPhi β γ h q : EReal) := by
  let c := hyperCharacteristics hβ hγ hh
  have hq₀ := hq.1.le
  have hl : largeMoment c q ≠ ⊤ := by
    apply ne_of_lt
    exact lt_of_le_of_lt (lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (sub_le_self _ zero_le_one))
      (hyperLevy_exp hβ hγ hh hq.2)
  have hc : c.Psi q ≠ ⊤ := (psi_ne_top_iff c q).mpr hl
  obtain ⟨hiφ, hφ⟩ := compensated_hyper_integral hβ hγ hh
    ⟨by linarith [hh.1, hq.1], hq.2⟩
  have hiA := cutoffAdjustment_integrable hβ hγ hh
  have hiC := integrable_smallIntegrand c hq₀
  have hiT := T51.integrable_tailKernel c hq₀ hl
  have hpoint (y : ℝ) :
      (Iic (1 : ℝ)).indicator (smallIntegrand q) y +
          (Ioi (1 : ℝ)).indicator (T51.tailKernel q) y =
        compensatedExp q y + q * cutoffAdjustment y := by
    by_cases hy : y ≤ 1
    · rw [indicator_of_mem (show y ∈ Iic (1 : ℝ) from hy),
        indicator_of_notMem (show y ∉ Ioi (1 : ℝ) from not_lt.mpr hy),
        cutoffAdjustment, ite_eq_left hy]
      unfold smallIntegrand compensatedExp
      ring
    · rw [indicator_of_notMem (show y ∉ Iic (1 : ℝ) from hy),
        indicator_of_mem (show y ∈ Ioi (1 : ℝ) from lt_of_not_ge hy),
        cutoffAdjustment, ite_eq_right hy]
      unfold T51.tailKernel compensatedExp
      ring
  have hint := integral_congr_ae (μ := hyperLevy β γ h) (Filter.Eventually.of_forall hpoint)
  have hiC' : IntegrableOn (smallIntegrand q) (Iic 1) (hyperLevy β γ h) := hiC
  have hiT' : IntegrableOn (T51.tailKernel q) (Ioi 1) (hyperLevy β γ h) := hiT
  rw [integral_add ((integrable_indicator_iff measurableSet_Iic).mpr hiC')
      ((integrable_indicator_iff measurableSet_Ioi).mpr hiT'),
    integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ioi,
    integral_add hiφ (hiA.const_mul q), integral_const_mul] at hint
  change c.Psi q = _
  rw [← EReal.coe_toReal hc (psi_ne_bot c q), EReal.coe_eq_coe_iff,
    psi_toReal c q hl, ← T51.integral_tailKernel c hq₀]
  change -(0 : ℝ) + 0 * q ^ 2 / 2 + c.drift * q + _ + _ = _
  simp only [neg_zero, zero_mul, zero_div, zero_add]
  change c.drift * q + (∫ y in Iic 1, smallIntegrand q y ∂hyperLevy β γ h) +
    (∫ y in Ioi 1, T51.tailKernel q y ∂hyperLevy β γ h) = _
  rw [add_assoc, hint, hφ]
  unfold c hyperCharacteristics
  ring

end GrowthFragmentationMartingales.P52
