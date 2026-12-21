/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L23.Accumulation
public import GrowthFragmentationMartingales.Proofs.L23.CappedMoments
public import GrowthFragmentationMartingales.Proofs.L23.ExponentialFunctional
public import GrowthFragmentationMartingales.Proofs.L23.JumpHistory
public import GrowthFragmentationMartingales.Proofs.L23.Generations
public import GrowthFragmentationMartingales.Proofs.T33.BirthSegment

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod BGW.Probability
open PlanarMapsGrowthFragmentations.Xi (jumpTimes signedJump)

namespace GrowthFragmentationMartingales.N19

open N5 N13
open N4 (preJumpPath)

@[expose] noncomputable def jumpWeight (a : ℝ) (y : Path) (l : ℝ≥0∞) (s : ℝ≥0) : ℝ≥0∞ :=
  if (s : ℝ≥0∞) < l then
    ENNReal.ofReal (Real.exp (a * Function.leftLim y s)) * negativeMarkPower a (signedJump y s)
  else 0

private theorem jumpWeight_ne_top (a : ℝ) (y : Path) (l : ℝ≥0∞) (s : ℝ≥0) :
    jumpWeight a y l s ≠ ⊤ := by
  unfold jumpWeight negativeMarkPower
  split_ifs <;> finiteness

private theorem jumpWeight_rpow {p : ℝ} (hp : 0 < p) (a : ℝ) (y : Path) (l : ℝ≥0∞) (s : ℝ≥0) :
    jumpWeight a y l s ^ p = jumpWeight (p * a) y l s := by
  unfold jumpWeight negativeMarkPower
  split_ifs with hs hj
  · rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (N2Shift.one_sub_exp_pos hj).le _) hp.le,
      ← Real.exp_mul, ← Real.rpow_mul (N2Shift.one_sub_exp_pos hj).le,
      mul_comm a p, mul_comm (a * _) p, ← mul_assoc, mul_comm p a]
  · simp [ENNReal.zero_rpow_of_pos hp]
  · simp [ENNReal.zero_rpow_of_pos hp]

theorem jumpWeight_tsum (a : ℝ) (y : Path) (l : ℝ≥0∞) :
    (∑' s : jumpTimes y, jumpWeight a y l s.1) = driverJumpPowerSum a y l ⊤ := by
  simp only [jumpWeight, driverJumpPowerSum, le_top, and_true]

private theorem jumpWeight_tsum_previous (a : ℝ) (y : Path) {l : ℝ≥0∞} {s : jumpTimes y}
    (hs : (s.1 : ℝ≥0∞) < l) :
    (∑' r : {r : jumpTimes y // r < s}, jumpWeight a y l r.1.1) =
      driverJumpPowerSum a y s.1 ⊤ := by
  classical
  change (∑' r : ({r : jumpTimes y | r < s} : Set (jumpTimes y)), jumpWeight a y l r.1.1) = _
  rw [tsum_subtype ({r : jumpTimes y | r < s} : Set (jumpTimes y)) (fun r => jumpWeight a y l r.1)]
  rw [← jumpWeight_tsum]
  apply tsum_congr
  intro r
  by_cases hr : r < s
  · have hr' : r.1 < s.1 := hr
    simp [Set.indicator, hr, jumpWeight, hr', (ENNReal.coe_lt_coe.mpr hr').trans hs]
  · simp [Set.indicator, hr, jumpWeight, show ¬r.1 < s.1 from hr]

private theorem capped_jumpSum_le (a : ℝ) (y : Path) (l : ℝ≥0∞)
    (K : ℝ≥0) {p : ℝ} (hp : 1 < p) :
    min (driverJumpPowerSum a y l ⊤) K ^ p ≤
      (ENNReal.ofReal p * ENNReal.LpAddConst (ENNReal.ofReal (p - 1))⁻¹) *
        (driverJumpPowerSum (p * a) y l ⊤ +
          ∑' s : jumpTimes y, jumpWeight a y l s.1 *
            min (driverJumpPowerSum a y s.1 ⊤) K ^ (p - 1)) := by
  let A (s : jumpTimes y) := (jumpWeight a y l s.1).toNNReal
  let C := ENNReal.LpAddConst (ENNReal.ofReal (p - 1))⁻¹
  have hA (s : jumpTimes y) : (A s : ℝ≥0∞) = jumpWeight a y l s.1 :=
    ENNReal.coe_toNNReal (jumpWeight_ne_top a y l s.1)
  have hc := rpow_min_tsum_le_tsum_previous A K hp
  simp_rw [hA, jumpWeight_tsum] at hc
  refine hc.trans ?_
  rw [← jumpWeight_tsum, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro s
  by_cases hs : (s.1 : ℝ≥0∞) < l
  · rw [jumpWeight_tsum_previous a y hs, ← jumpWeight_rpow (zero_lt_one.trans hp)]
    let J := jumpWeight a y l s.1
    let V := min (driverJumpPowerSum a y s.1 ⊤) K
    have hJp : J ^ p = J * J ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by ring]
      rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one (sub_nonneg.mpr hp.le), ENNReal.rpow_one]
    change ENNReal.ofReal p * J * (V + J) ^ (p - 1) ≤
      ENNReal.ofReal p * C * (J ^ p + J * V ^ (p - 1))
    calc
      _ ≤ ENNReal.ofReal p * J * (C * (V ^ (p - 1) + J ^ (p - 1))) := by
        gcongr
        exact ENNReal.rpow_add_le_mul_rpow_add_rpow' V J (sub_nonneg.mpr hp.le)
      _ = _ := by rw [hJp]; ring
  · simp [jumpWeight, hs]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}

private theorem lintegral_capped_previous_le (h : IsDriver c ξ ζ μ) (a : ℝ)
    (K : ℝ≥0) {p : ℝ} (hp : 1 < p) :
    (∫⁻ w, ∑' s : jumpTimes (ξ w), jumpWeight a (ξ w) (ζ w) s.1 *
        min (driverJumpPowerSum a (ξ w) s.1 ⊤) K ^ (p - 1) ∂μ) ≤
      N2Shift.negativeMoment c a *
        ∫⁻ w, min (driverJumpPowerSum a (ξ w) (ζ w) ⊤) K ^ (p - 1) *
          killedExponentialIntegral a (ξ w) (ζ w) ∂μ := by
  let := h.isProbabilityMeasure
  let := N4.sigmaFinite_levyMeasure c
  let : SigmaFinite lebNN := BGW.StableTrees.sigmaFinite_lebNN
  obtain ⟨B, hB, hB_eq⟩ := exists_measurable_jumpSum_history a
  let F (z : ℝ≥0 × Path) :=
    ENNReal.ofReal (Real.exp (a * historyLeftValue z)) * min (B z) K ^ (p - 1)
  have hF : Measurable F := ((measurable_const.mul measurable_historyLeftValue).exp.ennreal_ofReal).mul
    ((hB.min measurable_const).pow_const _)
  let H (z : (ℝ≥0 × Path) × ℝ) := F z.1 * negativeMarkPower a z.2
  have hH : Measurable H := (hF.comp measurable_fst).mul
    ((measurable_negativeMarkPower a).comp measurable_snd)
  have hterm (w : Ω) (s : jumpTimes (ξ w)) :
      jumpWeight a (ξ w) (ζ w) s.1 * min (driverJumpPowerSum a (ξ w) s.1 ⊤) K ^ (p - 1) =
        if (s.1 : ℝ≥0∞) < ζ w then H ((s.1, preJumpPath (ξ w) s.1), signedJump (ξ w) s.1)
          else 0 := by
    by_cases hs : (s.1 : ℝ≥0∞) < ζ w
    · simp [jumpWeight, H, F, hs, hB_eq _ _ (h.cadlag w), historyLeftValue_eq (h.cadlag w) s.2.1,
        mul_right_comm]
    · simp [jumpWeight, hs]
  simp_rw [hterm]
  rw [compensation_preJumpPath_killed h hH]
  let ν := lebNN.restrict (Ioi 0)
  let V (w : Ω) := min (driverJumpPowerSum a (ξ w) (ζ w) ⊤) K ^ (p - 1)
  let L (w : Ω) (s : ℝ≥0) := if (s : ℝ≥0∞) < ζ w then
    ENNReal.ofReal (Real.exp (a * ξ w s)) else 0
  have hV : Measurable V := (((measurable_driverJumpPowerSum a ⊤).comp
    (h.measurable_lifetime.prodMk (N4.measurable_driverPath h))).min measurable_const).pow_const _
  have hL : Measurable (fun z : Ω × ℝ≥0 => L z.1 z.2) := by
    have hm := DLoc.measurable_eval₂.comp
      (((N4.measurable_driverPath h).comp measurable_fst).prodMk measurable_snd)
    exact ((measurable_const.mul hm).exp.ennreal_ofReal).ite
      (measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_snd)
        (h.measurable_lifetime.comp measurable_fst)) measurable_const
  have htime (s : ℝ≥0) (hs : 0 < s) :
      ENNReal.ofReal (Real.exp (-(c.killing * s))) *
        (∫⁻ v, ∫⁻ z, H ((s, preJumpPath (ξ v) s), z) ∂c.levy ∂μ) ≤
      (∫⁻ w, V w * L w s ∂μ) * N2Shift.negativeMoment c a := by
    let P (y : Path) := F (s, preJumpPath y s)
    have hP : Measurable P := by
      refine hF.comp (measurable_const.prodMk (measurable_pi_iff.mpr fun r => ?_))
      change Measurable (fun y : Path => if r < s then y r else 0)
      by_cases hr : r < s
      · simpa only [hr, ite_true] using (measurable_pi_apply r : Measurable (fun y : Path => y r))
      · simpa only [hr, ite_false] using (measurable_const (a := (0 : ℝ)) :
          Measurable (fun _ : Path => (0 : ℝ)))
    let S (l : ℝ≥0∞) : ℝ≥0∞ := (Ioi (s : ℝ≥0∞)).indicator 1 l
    have hS : Measurable S := measurable_const.indicator measurableSet_Ioi
    have hξ : Measurable ξ := measurable_pi_iff.mpr h.measurable
    have hSL : (∫⁻ w, S (ζ w) ∂μ) = ENNReal.ofReal (Real.exp (-(c.killing * s))) := by
      change (∫⁻ w, {w | (s : ℝ≥0∞) < ζ w}.indicator (fun _ => (1 : ℝ≥0∞)) w ∂μ) = _
      have hs' : MeasurableSet {w | (s : ℝ≥0∞) < ζ w} :=
        measurableSet_lt measurable_const h.measurable_lifetime
      rw [lintegral_indicator hs', lintegral_const,
        Measure.restrict_apply_univ, one_mul]
      exact h.lifetime_gt s
    have hPH (w : Ω) : (∫⁻ z, H ((s, preJumpPath (ξ w) s), z) ∂c.levy) =
        P (ξ w) * N2Shift.negativeMoment c a := by
      change (∫⁻ z, P (ξ w) * negativeMarkPower a z ∂c.levy) = _
      rw [lintegral_const_mul _ (measurable_negativeMarkPower a), lintegral_negativeMarkPower]
    have hmP : Measurable (fun w => P (ξ w)) := hP.comp hξ
    have hmS : Measurable (fun w => S (ζ w)) := hS.comp h.measurable_lifetime
    have hprod : (∫⁻ w, S (ζ w) * P (ξ w) ∂μ) =
        (∫⁻ w, S (ζ w) ∂μ) * ∫⁻ w, P (ξ w) ∂μ :=
      lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' hmS.aemeasurable hmP.aemeasurable
        (h.indepFun_lifetime.comp hS hP)
    simp_rw [hPH]
    rw [lintegral_mul_const _ hmP, ← mul_assoc, ← hSL, ← hprod]
    apply mul_le_mul_left
    apply lintegral_mono_ae
    filter_upwards [N4.ae_signedJump_eq_zero h s] with w hw
    have hleft : Function.leftLim (ξ w) s = ξ w s := (sub_eq_zero.mp hw).symm
    by_cases hsurv : (s : ℝ≥0∞) < ζ w
    · have hprefix : driverJumpPowerSum a (ξ w) s ⊤ ≤ driverJumpPowerSum a (ξ w) (ζ w) ⊤ := by
        simp only [driverJumpPowerSum, le_top, and_true]
        refine ENNReal.tsum_le_tsum fun r => ?_
        by_cases hr : (r.1 : ℝ≥0∞) < s
        · simp [hr, hr.trans hsurv]
        · simp [hr]
      have hStrue : S (ζ w) = 1 := by simp [S, hsurv]
      simp only [hStrue, one_mul, P, F,
        hB_eq _ _ (h.cadlag w), historyLeftValue_eq (h.cadlag w) hs, hleft, L, hsurv, ite_true]
      rw [mul_comm (ENNReal.ofReal (Real.exp (a * ξ w s)))]
      exact mul_le_mul_left (ENNReal.rpow_le_rpow (min_le_min_right _ hprefix)
        (sub_nonneg.mpr hp.le)) _
    · simp [S, hsurv, L]
  calc
    _ ≤ ∫⁻ s, (∫⁻ w, V w * L w s ∂μ) * N2Shift.negativeMoment c a ∂ν :=
      lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono htime)
    _ = _ := by
      have hm : Measurable (fun z : Ω × ℝ≥0 => V z.1 * L z.1 z.2) :=
        (hV.comp measurable_fst).mul hL
      have hms : Measurable (fun s => ∫⁻ w, V w * L w s ∂μ) := hm.lintegral_prod_left'
      rw [lintegral_mul_const _ hms, ← lintegral_lintegral_swap hm.aemeasurable]
      have hinner (w : Ω) : (∫⁻ s, V w * L w s ∂ν) =
          V w * killedExponentialIntegral a (ξ w) (ζ w) := by
        change _ = V w * ∫⁻ s, L w s ∂ν
        have hmL : Measurable (L w) := hL.comp (measurable_const.prodMk measurable_id)
        exact lintegral_const_mul _ hmL
      simp_rw [hinner]
      exact mul_comm _ _

/-- At the two roots, the terminal daughter-weight sum has the critical moment. -/
theorem lintegral_driverJumpPowerSum_critical_lt_top (h : IsDriver c ξ ζ μ)
    {ωm ωp : ℝ} (hm : c.IsLowerRoot ωm ωp) (had : c.IsAdmissible ωp) :
    (∫⁻ w, driverJumpPowerSum ωm (ξ w) (ζ w) ⊤ ^ (ωp / ωm) ∂μ) < ⊤ := by
  let := h.isProbabilityMeasure
  let p := ωp / ωm
  have hp : 1 < p := (lt_div_iff₀ hm.1).mpr (by simpa using hm.2.1)
  have hroots : c.IsRoot ωm ∧ c.IsRoot ωp :=
    ⟨⟨hm.1.le, hm.2.2.1⟩, ⟨had.2.1.le, had.2.2.2.1⟩⟩
  have hpa : p * ωm = ωp := div_mul_cancel₀ _ hm.1.ne'
  let Y (w : Ω) := driverJumpPowerSum ωm (ξ w) (ζ w) ⊤
  let Z (w : Ω) := killedExponentialIntegral ωm (ξ w) (ζ w)
  have hY : Measurable Y := (measurable_driverJumpPowerSum ωm ⊤).comp
    (h.measurable_lifetime.prodMk (N4.measurable_driverPath h))
  have hZ : Measurable Z := measurable_killedExponentialIntegral h ωm
  have hZm : (∫⁻ w, Z w ^ p ∂μ) ≠ ⊤ := by
    apply (lintegral_killedExponentialIntegral_rpow_lt_top h hm.1.le hp ?_ ?_).ne
    · rw [hpa]; exact (root_negativeMoment hroots.2).1
    · rw [hpa]; exact root_psi_toReal_neg hroots.2 had.1
  let C := ENNReal.ofReal p * ENNReal.LpAddConst (ENNReal.ofReal (p - 1))⁻¹
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.LpAddConst_lt_top _).ne
  let M := N2Shift.negativeMoment c ωm
  have hM : M ≠ ⊤ := (root_negativeMoment hroots.1).2.1
  refine lintegral_rpow_lt_top_of_capped_estimates hY hZ hp hC (ENNReal.mul_ne_top hC hM) hZm ?_
  intro K
  refine (lintegral_mono (fun w => capped_jumpSum_le ωm (ξ w) (ζ w) K hp)).trans ?_
  simp only [hpa]
  let J (w : Ω) := ∑' s : jumpTimes (ξ w), jumpWeight ωm (ξ w) (ζ w) s.1 *
    min (driverJumpPowerSum ωm (ξ w) s.1 ⊤) K ^ (p - 1)
  have hR : Measurable (fun w => driverJumpPowerSum ωp (ξ w) (ζ w) ⊤) :=
    (measurable_driverJumpPowerSum ωp ⊤).comp
      (h.measurable_lifetime.prodMk (N4.measurable_driverPath h))
  change (∫⁻ w, C * (driverJumpPowerSum ωp (ξ w) (ζ w) ⊤ + J w) ∂μ) ≤ _
  rw [lintegral_const_mul' _ _ hC, lintegral_add_left hR,
    lintegral_driverJumpPowerSum_top h hroots.2 had.1, mul_add, mul_one]
  have hJ := lintegral_capped_previous_le h ωm K hp
  exact add_le_add le_rfl ((mul_le_mul_right hJ C).trans_eq (mul_assoc C M _).symm)

/-- Lemma 2.3 (`L5'`), part (i) in the frozen generation indexing. -/
theorem lemma2_3_part_i {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) {ωm ωp x : ℝ} (hm : c.IsLowerRoot ωm ωp)
    (had : c.IsAdmissible ωp) (hx : 0 < x) (α : ℝ) :
    (∫⁻ w, genMartingale α x (ξ w) (ζ w) ωm 1 ^ (ωp / ωm) ∂μ) < ⊤ :=
  generation_one_moment_of_driver_moment h ⟨hm.1.le, hm.2.2.1⟩ had.1
    ((lt_div_iff₀ hm.1).mpr (by simpa using hm.2.1)) hx α
    (lintegral_driverJumpPowerSum_critical_lt_top (h.isDriver []) hm had)

end GrowthFragmentationMartingales.N19
