/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.HyperExponent
public import GrowthFragmentationMartingales.Proofs.P52.Exponent
public import GrowthFragmentationMartingales.Proofs.L34.Mellin

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P52

open N2Shift

/-- The Gamma symbol of the unit-scale killed stable generator on powers. -/
noncomputable def stableKilledExponent (θ h q : ℝ) : ℝ :=
  Real.sin (Real.pi * (q - h)) / Real.pi * Real.Gamma (θ - q) * Real.Gamma (1 + q)

theorem hyperPhi_eq_stableKilledExponent (θ h z : ℝ) :
    hyperPhi 1 (θ - h) h z = stableKilledExponent θ h (z + h) := by
  rw [hyperPhi_one_eq_sin, stableKilledExponent, add_sub_cancel_right,
    show θ - h - z = θ - (z + h) by ring, show 1 + h + z = 1 + (z + h) by ring]

noncomputable def exponentialTilt (μ : Measure ℝ) (s : ℝ) : Measure ℝ :=
  μ.withDensity fun y => ENNReal.ofReal (Real.exp (s * y))

private theorem integral_exponentialTilt (μ : Measure ℝ) (s : ℝ) (f : ℝ → ℝ) :
    (∫ y, f y ∂exponentialTilt μ s) = ∫ y, Real.exp (s * y) * f y ∂μ := by
  rw [exponentialTilt, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

private theorem integrable_exponentialTilt {μ : Measure ℝ} {s : ℝ} {f : ℝ → ℝ}
    (hi : Integrable (fun y => Real.exp (s * y) * f y) μ) :
    Integrable f (exponentialTilt μ s) := by
  apply (integrable_withDensity_iff_integrable_smul' (by fun_prop : Measurable
    (fun y => ENNReal.ofReal (Real.exp (s * y)))) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul] using hi

theorem lintegral_minSq_exponentialTilt {β γ h s : ℝ} (hβ : 0 < β)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (-(β + h)) γ) :
    ∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂exponentialTilt (hyperLevy β γ h) s < ∞ := by
  obtain ⟨α, hα, hn, hp⟩ := hyperDensity_bounds hβ hγ hh
  have hn' := ((exp_halfLineBounds (z := -s) le_rfl).mul minSq_halfLineBounds |>.mul hn).integrableOn
    (show Measurable (fun t => (Real.exp (-s * t) * min 1 (t ^ 2)) * hyperNegative β γ h t)
      from ((by fun_prop : Measurable (fun t : ℝ => Real.exp (-s * t) * min 1 (t ^ 2)))).mul
        (measurable_hyperNegative _ _ _)) (by linarith [hα.2]) (by linarith [hs.1])
  have hp' := ((exp_halfLineBounds (z := s) le_rfl).mul minSq_halfLineBounds |>.mul hp).integrableOn
    (show Measurable (fun t => (Real.exp (s * t) * min 1 (t ^ 2)) * hyperPositive β γ h t)
      from ((by fun_prop : Measurable (fun t : ℝ => Real.exp (s * t) * min 1 (t ^ 2)))).mul
        (measurable_hyperPositive _ _ _)) (by linarith [hα.2]) (by linarith [hs.2])
  have hi := (hyperLevy_integral hβ hγ hh
    (f := fun y => Real.exp (s * y) * min 1 (y ^ 2)) (by fun_prop)
    (by simpa only [neg_sq, mul_neg, neg_mul] using hn') hp').1
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => le_min zero_le_one (sq_nonneg y))).mp
    (integrable_exponentialTilt hi).hasFiniteIntegral

theorem exp_moment_exponentialTilt {β γ h s q : ℝ} (hβ : 0 < β)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioo (0 : ℝ) 1) (hs : s + q < γ) :
    ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (Real.exp (q * y)) ∂exponentialTilt (hyperLevy β γ h) s < ∞ := by
  unfold exponentialTilt
  rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _
    (by fun_prop) _ measurableSet_Ioi (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have he (y : ℝ) : ENNReal.ofReal (Real.exp (s * y)) * ENNReal.ofReal (Real.exp (q * y)) =
      ENNReal.ofReal (Real.exp ((s + q) * y)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_mul]
  simp_rw [Pi.mul_apply, he]
  exact hyperLevy_exp hβ hγ hh hs

private theorem integrable_slopeCorrection {β γ h s : ℝ} (hβ : 0 < β)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (-(β + h)) γ) :
    Integrable (fun y => y * (Real.exp (s * y) - 1)) (hyperLevy β γ h) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  obtain ⟨α, hα, hn, hp⟩ := hyperDensity_bounds hβ hγ hh
  have hg {z R : ℝ} (hR : max 0 z < R) (hz0 : z ≠ 0) :
      ∃ r : ℝ, r < R ∧ HalfLineBounds (fun t => t * (Real.exp (z * t) - 1)) 2 (-r) := by
    obtain ⟨r₁, hr₁, hr₁'⟩ := exists_between hR
    let r₂ := (R - r₁) / 2
    have hr₂ : 0 < r₂ := by dsimp [r₂]; linarith
    have hB := ((linear_halfLineBounds hr₂).mul
      (compensatedExpDeriv_halfLineBounds ((le_max_left _ _).trans hr₁.le)
        ((le_max_right _ _).trans hr₁.le))).const_mul z⁻¹
    refine ⟨r₂ + r₁, by dsimp [r₂]; linarith, ?_⟩
    convert hB using 1
    · funext t
      unfold compensatedExpDeriv
      field_simp [hz0]
    all_goals ring
  obtain ⟨rN, hN, hBn⟩ := hg (z := -s) (max_lt (add_pos hβ hh.1) (by linarith [hs.1]))
    (neg_ne_zero.mpr hs0)
  obtain ⟨rP, hP, hBp⟩ := hg (z := s) (max_lt hγ.1 hs.2) hs0
  have hip := (hBp.mul hp).integrableOn
    ((by fun_prop : Measurable (fun t : ℝ => t * (Real.exp (s * t) - 1))).mul
      (measurable_hyperPositive _ _ _)) (by linarith [hα.2]) (by linarith)
  have hin := ((hBn.const_mul (-1)).mul hn).integrableOn
    ((by fun_prop : Measurable (fun t : ℝ => -1 * (t * (Real.exp (-s * t) - 1)))).mul
      (measurable_hyperNegative _ _ _)) (by linarith [hα.2]) (by linarith)
  exact (hyperLevy_integral hβ hγ hh (by fun_prop)
    (by simpa only [neg_one_mul, neg_mul, mul_neg, one_mul] using hin) hip).1

noncomputable def hyperTiltBase {β γ h s : ℝ} (hβ : 0 < β)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (-(β + h)) γ) :
    Characteristics where
  sigmaSq := 0
  drift := 0
  levy := exponentialTilt (hyperLevy β γ h) s
  killing := (-hyperPhi β γ h s).toNNReal
  levy_zero := by
    rw [exponentialTilt, withDensity_apply _ (measurableSet_singleton 0),
      Measure.restrict_eq_zero.mpr (hyperLevy_zero β γ h), lintegral_zero_measure]
  lintegral_min_sq_lt_top := lintegral_minSq_exponentialTilt hβ hγ hh hs
  exists_exp_moment :=
    ⟨(γ - s) / 2, by linarith [hs.2], exp_moment_exponentialTilt hβ hγ hh (by linarith [hs.2])⟩

private theorem compensated_tilt {β γ h s q : ℝ} (hβ : 0 < β)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hs : s ∈ Ioo (-(β + h)) γ) (hq : s + q ∈ Ioo (-(β + h)) γ) :
    Integrable (compensatedExp q) (exponentialTilt (hyperLevy β γ h) s) ∧
      (∫ y, compensatedExp q y ∂exponentialTilt (hyperLevy β γ h) s) =
        hyperPhi β γ h (s + q) - hyperPhi β γ h s -
          q * (β * (∫ _, (1 : ℝ) ∂hyperConvolution β γ h) / hyperNormalizer γ h +
            ∫ y, y * (Real.exp (s * y) - 1) ∂hyperLevy β γ h) := by
  obtain ⟨hiS, hS⟩ := compensated_hyper_integral hβ hγ hh hs
  obtain ⟨hiQ, hQ⟩ := compensated_hyper_integral hβ hγ hh hq
  have hiB := integrable_slopeCorrection hβ hγ hh hs
  have he (y : ℝ) : Real.exp (s * y) * compensatedExp q y =
      compensatedExp (s + q) y - compensatedExp s y - q * (y * (Real.exp (s * y) - 1)) := by
    unfold compensatedExp
    rw [add_mul, Real.exp_add]
    ring
  refine ⟨integrable_exponentialTilt (((hiQ.sub hiS).sub (hiB.const_mul q)).congr (ae_of_all _ fun y =>
    (he y).symm)), ?_⟩
  rw [integral_exponentialTilt]
  simp_rw [he]
  have hiD : Integrable (fun y => compensatedExp (s + q) y - compensatedExp s y)
      (hyperLevy β γ h) := hiQ.sub hiS
  rw [integral_sub hiD (hiB.const_mul q), integral_sub hiQ hiS, integral_const_mul, hS, hQ]
  ring

/-- The exponentially tilted log characteristics with the killing chosen to
retain the absolute level of the Gamma exponent. -/
noncomputable def hyperTiltCharacteristics {β γ h s : ℝ} (hβ : 0 < β)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (-(β + h)) γ) :
    Characteristics :=
  { hyperTiltBase hβ hγ hh hs with
    drift := β * (∫ _, (1 : ℝ) ∂hyperConvolution β γ h) / hyperNormalizer γ h +
       (∫ y, y * (Real.exp (s * y) - 1) ∂hyperLevy β γ h) -
       ∫ y, cutoffAdjustment y ∂exponentialTilt (hyperLevy β γ h) s }

private theorem cutoff_integrable_exponentialTilt {β γ h s : ℝ} (hβ : 0 < β)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (-(β + h)) γ) :
    Integrable cutoffAdjustment (exponentialTilt (hyperLevy β γ h) s) := by
  let c := hyperTiltBase hβ hγ hh hs
  let q := (γ - s) / 2
  have hq : 0 < q := by dsimp [q]; linarith [hs.2]
  have hsq : s + q ∈ Ioo (-(β + h)) γ := ⟨by linarith [hs.1], by dsimp [q]; linarith [hs.2]⟩
  have hm : largeMoment c q ≠ ⊤ := ne_of_lt <|
    lt_of_le_of_lt (lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (sub_le_self _ zero_le_one))
      (exp_moment_exponentialTilt hβ hγ hh hsq.2)
  have hsmall := (integrable_indicator_iff measurableSet_Iic).mpr (integrable_smallIntegrand c hq.le)
  have hlarge := (integrable_indicator_iff measurableSet_Ioi).mpr (T51.integrable_tailKernel c hq.le hm)
  have hcomp := (compensated_tilt hβ hγ hh hs hsq).1
  have he (y : ℝ) : ((Iic (1 : ℝ)).indicator (smallIntegrand q) y +
      (Ioi (1 : ℝ)).indicator (T51.tailKernel q) y - compensatedExp q y) / q = cutoffAdjustment y := by
    by_cases hy : y ≤ 1
    · rw [indicator_of_mem (show y ∈ Iic (1 : ℝ) from hy),
        indicator_of_notMem (show y ∉ Ioi (1 : ℝ) from not_lt.mpr hy), cutoffAdjustment, ite_eq_left hy]
      unfold smallIntegrand compensatedExp
      field_simp
      ring
    · rw [indicator_of_notMem (show y ∉ Iic (1 : ℝ) from hy),
        indicator_of_mem (show y ∈ Ioi (1 : ℝ) from lt_of_not_ge hy), cutoffAdjustment, ite_eq_right hy]
      unfold T51.tailKernel compensatedExp
      field_simp
      ring
  exact (((hsmall.add hlarge).sub hcomp).div_const q).congr (ae_of_all _ he)

/-- The tilted characteristics have exponent `Φ(s + q)` on their positive
moment interval, even when the point `s` lies to the left of the original origin. -/
theorem hyperTiltCharacteristics_psi {β γ h s q : ℝ} (hβ : 0 < β)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (-(β + h)) γ)
    (hk : hyperPhi β γ h s ≤ 0) (hq : 0 ≤ q) (hqs : s + q < γ) :
    (hyperTiltCharacteristics hβ hγ hh hs).Psi q = (hyperPhi β γ h (s + q) : EReal) := by
  let c := hyperTiltCharacteristics hβ hγ hh hs
  have hl : largeMoment c q ≠ ⊤ := ne_of_lt <|
    lt_of_le_of_lt (lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (sub_le_self _ zero_le_one))
      (show (∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (Real.exp (q * y)) ∂c.levy) < ∞ from
        exp_moment_exponentialTilt hβ hγ hh hqs)
  have hc : c.Psi q ≠ ⊤ := (psi_ne_top_iff c q).mpr hl
  obtain ⟨hiφ, hφ⟩ := compensated_tilt hβ hγ hh hs ⟨by linarith [hs.1], hqs⟩
  have hiA := cutoff_integrable_exponentialTilt hβ hγ hh hs
  have hiC := integrable_smallIntegrand c hq
  have hiT := T51.integrable_tailKernel c hq hl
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
  have hi := integral_congr_ae (μ := c.levy) (ae_of_all _ hpoint)
  rw [integral_add ((integrable_indicator_iff measurableSet_Iic).mpr hiC)
      ((integrable_indicator_iff measurableSet_Ioi).mpr hiT),
    integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ioi,
    integral_add (show Integrable (compensatedExp q) c.levy from hiφ)
      ((show Integrable cutoffAdjustment c.levy from hiA).const_mul q), integral_const_mul] at hi
  change c.Psi q = _
  rw [← EReal.coe_toReal hc (psi_ne_bot c q), EReal.coe_eq_coe_iff,
    psi_toReal c q hl, ← T51.integral_tailKernel c hq]
  change -((-hyperPhi β γ h s).toNNReal : ℝ) + 0 * q ^ 2 / 2 + c.drift * q + _ + _ = _
  simp only [zero_mul, zero_div, add_zero]
  have hlevy : c.levy = exponentialTilt (hyperLevy β γ h) s := rfl
  rw [add_assoc (_ + _), hi, hlevy, hφ, Real.coe_toNNReal _ (neg_nonneg.mpr hk)]
  unfold c hyperTiltCharacteristics
  ring

/-- The parameter interval containing the unweighted, upper, and lower
conditionings of the log driver. The killing is the negative of its symbol
at the tilt parameter. -/
noncomputable def stableLogCharacteristics {γ h e : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hh : h ∈ Ioo (0 : ℝ) 1) (he : e ∈ Icc (h - 1) h) : Characteristics :=
  hyperTiltCharacteristics zero_lt_one hγ hh (s := e - h)
    ⟨by linarith [he.1, hh.1], by linarith [he.2, hγ.1]⟩

private theorem stableKilledExponent_nonpos {γ h e : ℝ} (hγ : 0 < γ) (hh : 0 < h)
    (he : e ∈ Icc (h - 1) h) : stableKilledExponent (γ + h) h e ≤ 0 := by
  have hs : Real.sin (Real.pi * (e - h)) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le
      (sub_nonpos.mpr he.2)) (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr he.1)])
  unfold stableKilledExponent
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hs Real.pi_pos.le)
      (Real.Gamma_pos_of_pos (by linarith [he.2])).le)
    (Real.Gamma_pos_of_pos (by linarith [he.1])).le

theorem stableLogCharacteristics_psi {γ h e q : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hh : h ∈ Ioo (0 : ℝ) 1) (he : e ∈ Icc (h - 1) h)
    (hq : 0 ≤ q) (hqe : e + q < γ + h) :
    (stableLogCharacteristics hγ hh he).Psi q = (stableKilledExponent (γ + h) h (e + q) : EReal) := by
  have hk : hyperPhi 1 γ h (e - h) ≤ 0 := by
    rw [show γ = γ + h - h by ring, hyperPhi_eq_stableKilledExponent, sub_add_cancel]
    exact stableKilledExponent_nonpos hγ.1 hh.1 he
  have hs : e - h ∈ Ioo (-(1 + h)) γ := ⟨by linarith [he.1, hh.1], by linarith [he.2, hγ.1]⟩
  change (hyperTiltCharacteristics zero_lt_one hγ hh hs).Psi q = _
  rw [hyperTiltCharacteristics_psi zero_lt_one hγ hh hs hk hq (by linarith)]
  congr 1
  conv_lhs => arg 2; rw [show γ = γ + h - h by ring]
  rw [hyperPhi_eq_stableKilledExponent, show e - h + q + h = e + q by ring]

theorem stableLogCharacteristics_killing {γ h e : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hh : h ∈ Ioo (0 : ℝ) 1) (he : e ∈ Icc (h - 1) h) :
    ((stableLogCharacteristics hγ hh he).killing : ℝ) = -stableKilledExponent (γ + h) h e := by
  change ((-hyperPhi 1 γ h (e - h)).toNNReal : ℝ) = _
  rw [show hyperPhi 1 γ h (e - h) = stableKilledExponent (γ + h) h e by
    conv_lhs => arg 2; rw [show γ = γ + h - h by ring]
    rw [hyperPhi_eq_stableKilledExponent, sub_add_cancel]]
  exact Real.coe_toNNReal _ (neg_nonneg.mpr (stableKilledExponent_nonpos hγ.1 hh.1 he))

theorem zero_mem_stableLogTilt {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    (0 : ℝ) ∈ Icc (h - 1) h := ⟨by linarith [hh.2], hh.1.le⟩

theorem stableKilledExponent_neg {γ h q : ℝ} (hγ : 0 < γ) (hh : h < 1)
    (hq : q ∈ Ioo (0 : ℝ) h) : stableKilledExponent (γ + h) h q < 0 := by
  have hs : Real.sin (Real.pi * (q - h)) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg Real.pi_pos (sub_neg.mpr hq.2))
      (by nlinarith [mul_pos Real.pi_pos (show 0 < q - h + 1 by linarith [hq.1])])
  unfold stableKilledExponent
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hs Real.pi_pos)
      (Real.Gamma_pos_of_pos (by linarith [hq.2])))
    (Real.Gamma_pos_of_pos (by linarith [hq.1]))

/-- The positive negative-exponent interval of the unweighted killed log driver. -/
theorem stableKilledLog_psi_neg_iff {γ h q : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hh : h ∈ Ioo (0 : ℝ) 1) (hq : 0 < q)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver (stableLogCharacteristics hγ hh (zero_mem_stableLogTilt hh)) ξ ζ μ) :
    (stableLogCharacteristics hγ hh (zero_mem_stableLogTilt hh)).Psi q < 0 ↔ q < h := by
  have hroot :
      (stableLogCharacteristics hγ hh (zero_mem_stableLogTilt hh)).Psi h = 0 := by
    rw [stableLogCharacteristics_psi hγ hh _ hh.1.le (by linarith [hγ.1])]
    simp [stableKilledExponent]
  constructor
  · intro hn
    by_contra hl
    have hhq : h < q := lt_of_le_of_ne (le_of_not_gt hl) (by
      rintro rfl
      exact (lt_irrefl (0 : EReal)) (hroot ▸ hn))
    have hbad := N14.psi_neg_of_pos_lt hξ hh.1 hhq hn
    rw [hroot] at hbad
    exact (lt_irrefl _) hbad
  · intro h
    rw [stableLogCharacteristics_psi hγ hh _ hq.le (by linarith [hγ.1]), zero_add]
    exact EReal.coe_lt_coe_iff.mpr (stableKilledExponent_neg hγ.1 hh.2 ⟨hq, h⟩)

end GrowthFragmentationMartingales.P52
