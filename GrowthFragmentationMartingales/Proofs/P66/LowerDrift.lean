/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.UpperDrift

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P66

private theorem density_factor {rule : PerimeterRule} (hr : rule ≠ .largest) (c θ x : ℝ) :
    ratioJumpDensity rule c θ x = walkRatioDensity c θ x * x ^ perimeterWeightExponent θ rule := by
  unfold ratioJumpDensity walkRatioDensity
  have hs : limitSplitFactor rule x = 1 := by cases rule <;> simp_all [limitSplitFactor]
  split_ifs <;> simp only [hs, one_mul]

@[expose] noncomputable def compensatedDensity (rule : PerimeterRule) (c θ x : ℝ) : ℝ :=
  ratioJumpDensity rule c θ x * truncatedLog x -
    2 * walkRatioDensity c θ x * (x ^ (1 / 2 : ℝ) - 1)

private theorem paired_drift_test {c θ x : ℝ} (hx : 0 < x) :
    compensatedDensity .pointed c θ x =
      compensatedDensity .infinite c θ x -
      ratioJumpDensity .pointed c θ x * realPackageJump 1 (Real.log x) -
      ratioJumpDensity .infinite c θ x * realPackageJump (-1) (Real.log x) := by
  have ha : x ^ (-(1 / 2) : ℝ) * x = x ^ (1 / 2 : ℝ) := by
    calc
      _ = x ^ (-(1 / 2) : ℝ) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hx, show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring]
  have hb : x ^ (1 / 2 : ℝ) * x⁻¹ = x ^ (-(1 / 2) : ℝ) := by
    calc
      _ = x ^ (1 / 2 : ℝ) * x ^ (-1 : ℝ) := by rw [Real.rpow_neg hx.le, Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hx, show 1 / 2 + -(1 : ℝ) = -(1 / 2) by ring]
  have he : packageTruncation (Real.log x) = truncatedLog x := rfl
  unfold compensatedDensity realPackageJump
  rw [density_factor (by decide : PerimeterRule.pointed ≠ .largest),
    density_factor (by decide : PerimeterRule.infinite ≠ .largest)]
  simp only [perimeterWeightExponent, one_mul, neg_one_mul, Real.exp_neg, Real.exp_log hx, he]
  linear_combination walkRatioDensity c θ x * ha + walkRatioDensity c θ x * hb

/-- An integrable logarithmic test remains integrable when expressed with
the density in the ratio coordinate. -/
theorem integrableOn_perimeterJumpMeasure_ratio {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : PerimeterRule)
    {f : ℝ → ℝ} (hf : Measurable f) (hi : Integrable f (perimeterJumpMeasure rule c θ)) :
    IntegrableOn (fun x => ratioJumpDensity rule c θ x * f (Real.log x)) (Ioi 0) := by
  unfold perimeterJumpMeasure at hi
  rw [integrable_map_measure hf.aestronglyMeasurable Real.measurable_log.aemeasurable,
    integrable_withDensity_iff_integrable_smul' (measurable_ratioJumpDensity rule c θ).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [smul_eq_mul, ENNReal.toReal_ofReal (ratioJumpDensity_nonneg hq rule hx)]
  rfl

/-- The lower and upper drifts are calibrated by evaluating each shifted
exponent at the other Cramér root. -/
theorem perimeterDrift_pointed_eq {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ + 3 / 2)) (hm : cm.IsShiftOf cL (θ + 1 / 2)) :
    perimeterDrift .pointed c θ = packageDrift (cq c θ) cm := by
  let a := cq c θ
  have ha : 0 < a := cq_pos hq
  let wp := θ + 3 / 2
  let wm := θ + 1 / 2
  have hdiffp : wp + (-1) = wm := by dsimp [wp, wm]; ring
  have hdiffm : wm + 1 = wp := by dsimp [wp, wm]; ring
  have hθ : θ ∈ Ioo (1 / 2 : ℝ) (3 / 2) := ⟨hq.2.2.2.1, hq.2.2.2.2.1⟩
  have hσ := (kappaThetaCell_data hθ hL).1
  obtain ⟨hrp, hrm⟩ := P52.roots_of_kappaTheta hθ.1 hL.2.2
  have hzp : cL.kappa wp = 0 := hrp.2.2.1
  have hzm : cL.kappa wm = 0 := hrm.2.2.1
  obtain ⟨⟨_, _, hpl, hpd⟩, ⟨_, _, hml, hmd⟩⟩ := kappaTheta_shifts_data hθ hL hp hm
  obtain ⟨hip, hap⟩ := kappa_difference_eq_package hσ (w := wp) (t := -1)
    (by dsimp [wp]; linarith [hθ.1]) (by rw [hdiffp]; dsimp [wm]; linarith [hθ.1])
    (hzp.trans_ne EReal.zero_ne_top) (by rw [hdiffp, hzm]; exact EReal.zero_ne_top) hpl hpd
  obtain ⟨him, ham⟩ := kappa_difference_eq_package hσ (w := wm) (t := 1)
    (by dsimp [wm]; linarith [hθ.1]) (by rw [hdiffm]; dsimp [wp]; linarith [hθ.1])
    (hzm.trans_ne EReal.zero_ne_top) (by rw [hdiffm, hzp]; exact EReal.zero_ne_top) hml hmd
  rw [hdiffp, hzm, hzp, sub_self] at hap
  rw [hdiffm, hzp, hzm, sub_self] at ham
  obtain ⟨hMp, _, hMm⟩ := perimeterJumpMeasure_eq_characteristics hq hL hp hm
  have hfun (u : ℝ) : Measurable (realPackageJump u) := by
    unfold realPackageJump
    exact (by fun_prop : Measurable fun y => Real.exp (u * y) - 1).sub
      (measurable_packageTruncation.const_mul u)
  have hIp := integrableOn_perimeterJumpMeasure_ratio hq .infinite (hfun (-1))
    (hMp.symm ▸ hip.smul_measure ENNReal.ofReal_ne_top)
  have hIm := integrableOn_perimeterJumpMeasure_ratio hq .pointed (hfun 1)
    (hMm.symm ▸ him.smul_measure ENNReal.ofReal_ne_top)
  have hH : IntegrableOn (compensatedDensity .infinite c θ) (Ioi 0) := by
    have h := kappa_difference_eq_package hσ (w := wp) (t := -(1 / 2))
      (by dsimp [wp]; linarith [hθ.1]) (by dsimp [wp]; linarith [hθ.1])
      (hzp.trans_ne EReal.zero_ne_top) (by
        rw [hL.2.2 _ ⟨by dsimp [wp]; linarith, by dsimp [wp]; linarith [hθ.1]⟩]
        exact EReal.coe_ne_top _) hpl hpd
    have hh := integrableOn_perimeterJumpMeasure_ratio hq .infinite (hfun (-(1 / 2)))
      (hMp.symm ▸ h.1.smul_measure ENNReal.ofReal_ne_top)
    have hh' : IntegrableOn (fun x => 2 * (ratioJumpDensity .infinite c θ x *
        realPackageJump (-(1 / 2)) (Real.log x))) (Ioi 0) := hh.const_mul 2
    exact hh'.congr_fun (fun _ hx => (upper_drift_test hx).symm) measurableSet_Ioi
  have he : (∫ x in Ioi (0 : ℝ), compensatedDensity .pointed c θ x) =
      (∫ x in Ioi (0 : ℝ), compensatedDensity .infinite c θ x) -
      (∫ y, realPackageJump 1 y ∂perimeterJumpMeasure .pointed c θ) -
      (∫ y, realPackageJump (-1) y ∂perimeterJumpMeasure .infinite c θ) := by
    rw [integral_perimeterJumpMeasure hq .pointed (hfun 1),
      integral_perimeterJumpMeasure hq .infinite (hfun (-1)),
      ← integral_sub (f := compensatedDensity .infinite c θ) hH hIm,
      ← integral_sub (f := fun x => compensatedDensity .infinite c θ x -
        ratioJumpDensity .pointed c θ x * realPackageJump 1 (Real.log x)) (hH.sub hIm) hIp]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ hx => paired_drift_test hx
  rw [hMm, hMp, integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ha.le] at he
  have hup := perimeterDrift_infinite_eq hq hL hp
  unfold perimeterDrift at hup ⊢
  change (∫ x in Ioi (0 : ℝ), compensatedDensity .pointed c θ x) + 2 * _ = _
  rw [he]
  change (∫ x in Ioi (0 : ℝ), compensatedDensity .infinite c θ x) + 2 * _ = _ at hup
  simp only [smul_eq_mul] at he ⊢
  dsimp only [packageDrift] at hup hap ham ⊢
  linear_combination hup + a * ham + a * hap

end GrowthFragmentationMartingales.P66
