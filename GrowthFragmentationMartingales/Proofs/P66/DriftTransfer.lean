/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.LowerDrift

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P66

open KappaTheta N2Shift

private noncomputable def largestIndicator (y : ℝ) : ℝ :=
  (Ioi (-Real.log 2)).indicator 1 y

private theorem measurable_largestIndicator : Measurable largestIndicator :=
  measurable_const.indicator measurableSet_Ioi

private theorem largestIndicator_apply {y : ℝ} (hy : -Real.log 2 < y) : largestIndicator y = 1 :=
  indicator_of_mem hy _

private theorem largestIndicator_zero {y : ℝ} (hy : y ≤ -Real.log 2) : largestIndicator y = 0 :=
  indicator_of_notMem (not_lt_of_ge hy) _

/-- Symmetric jump measure in ratio coordinates before the two Cramér tilts. -/
noncomputable def baseRatioDensity (θ x : ℝ) : ℝ :=
  if 1 < x then posDensity θ x else negDensity θ x

theorem measurable_baseRatioDensity (θ : ℝ) : Measurable (baseRatioDensity θ) := by
  unfold baseRatioDensity
  exact (by unfold posDensity; fun_prop : Measurable (posDensity θ)).ite measurableSet_Ioi
    (by unfold negDensity; fun_prop)

private theorem baseRatioDensity_nonneg {θ x : ℝ} (hθ : θ ∈ Ioo (1 / 2 : ℝ) (3 / 2))
    (hx : 0 < x) : 0 ≤ baseRatioDensity θ x := by
  have hc := (densityConstant_pos (θ := θ) (by linarith [hθ.1])).le
  have hp := positiveMultiplier_nonneg ⟨hθ.1.le, hθ.2.le⟩
  unfold baseRatioDensity
  split_ifs with h
  · have hh := sub_nonneg.mpr h.le
    unfold posDensity
    exact mul_nonneg (mul_nonneg (mul_nonneg hc hp) (Real.rpow_nonneg hx.le _)) (Real.rpow_nonneg hh _)
  · have hh := sub_nonneg.mpr (le_of_not_gt h)
    unfold negDensity
    exact mul_nonneg (mul_nonneg hc (Real.rpow_nonneg hx.le _)) (Real.rpow_nonneg hh _)

private theorem baseLevy_eq_ratio {θ : ℝ} {cL : Characteristics}
    (hL : cL.levy = levyMeasure θ) :
    baseLevy cL = ((volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun x => ENNReal.ofReal (baseRatioDensity θ x))).map Real.log := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_baseLevy_kappaTheta hL hf, lintegral_map hf Real.measurable_log]
  have hg : Measurable (fun x => f (Real.log x)) := hf.comp Real.measurable_log
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_baseRatioDensity θ).ennreal_ofReal hg]
  have hs : Ioi (0 : ℝ) =ᵐ[(volume : Measure ℝ)] Ioo 0 1 ∪ Ioi 1 := by
    filter_upwards [(volume : Measure ℝ).ae_ne 1] with x hx
    simp only [mem_Ioi, mem_Ioo, mem_union]
    grind
  have hd : Disjoint (Ioo (0 : ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr fun _ h h' => h.2.asymm h'
  rw [setLIntegral_congr hs, Measure.restrict_union hd measurableSet_Ioi, lintegral_add_measure]
  congr 1
  · apply setLIntegral_congr_fun measurableSet_Ioo
    intro x hx
    dsimp only
    simp only [Pi.mul_apply, baseRatioDensity, ite_eq_right hx.2.asymm]
  · apply setLIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    simp only [Pi.mul_apply, baseRatioDensity, ite_eq_left (show 1 < x from hx)]

private theorem log_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
  rw [one_div, Real.log_inv]

private theorem imageLevy_ae_below_half {θ : ℝ} {cL : Characteristics}
    (hc : cL.levy = levyMeasure θ) : ∀ᵐ y ∂imageLevy cL, y ≤ -Real.log 2 := by
  have hL : cL.levy (Iio (-Real.log 2)) = 0 := hc ▸ levyMeasure_Iio_neg_log_two θ
  have ha : ∀ᵐ y ∂cL.levy, ¬ y < -Real.log 2 := by
    apply ae_iff.mpr
    rw [show {y : ℝ | ¬¬ y < -Real.log 2} = Iio (-Real.log 2) by ext y; simp]
    exact hL
  apply (ae_map_iff measurable_jumpMap.aemeasurable measurableSet_Iic).mpr
  filter_upwards [ae_restrict_mem (μ := cL.levy) measurableSet_Iio, ha.filter_mono ae_restrict_le]
    with y hy hyl
  have hp := one_sub_exp_pos hy
  have hw : (1 / 2 : ℝ) ≤ Real.exp y := by
    rw [← T51.exp_boundary]
    exact Real.exp_le_exp.mpr (le_of_not_gt hyl)
  rw [jumpMap, ← log_half]
  exact Real.log_le_log hp (by linarith)

private theorem levy_eq_largestDensity {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {cL : Characteristics} (hc : cL.levy = levyMeasure θ) :
    cL.levy = (baseLevy cL).withDensity (fun y => ENNReal.ofReal (largestIndicator y)) := by
  let s := Ioi (-Real.log 2)
  have he : (fun y => ENNReal.ofReal (largestIndicator y)) = s.indicator 1 := by
    funext y
    by_cases h : y ∈ s <;> simp [s, largestIndicator, h]
  rw [he, withDensity_indicator measurableSet_Ioi, withDensity_one, baseLevy, Measure.restrict_add]
  have hi : (imageLevy cL).restrict s = 0 := by
    apply Measure.restrict_eq_zero.mpr
    have hh := ae_iff.mp (imageLevy_ae_below_half hc)
    simp only [not_le] at hh
    exact hh
  have hz : cL.levy {-Real.log 2} = 0 := by
    have hh := perimeterJumpMeasure_singleton .largest c θ (-Real.log 2)
    rw [perimeterJumpMeasure_largest hq, ← hc, Measure.smul_apply, smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (ENNReal.ofReal_pos.mpr (cq_pos hq)).ne' 
  have hv : cL.levy.restrict s = cL.levy := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply mem_ae_iff.mpr
    have hh : sᶜ = Iio (-Real.log 2) ∪ {-Real.log 2} := by
      ext y
      simp [s, le_iff_lt_or_eq]
    change cL.levy sᶜ = 0
    rw [hh]
    have h := measure_union_le (μ := cL.levy) (Iio (-Real.log 2)) {-Real.log 2}
    rw [hc, levyMeasure_Iio_neg_log_two, ← hc, hz, zero_add] at h
    exact nonpos_iff_eq_zero.mp h
  rw [hi, hv, add_zero]

private theorem tilt_drift_transfer {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {cL cp : Characteristics} (hc : cL.levy = levyMeasure θ)
    {w : ℝ} (hw : 0 < w) (hn : negativeMoment cL w ≠ ⊤)
    (hσ : cL.sigmaSq = 0) (hl : cp.levy = tiltedLevy cL w)
    (hd : cp.drift = shiftedDrift cL w) :
    let F (y : ℝ) := (Real.exp (w * y) - largestIndicator y) * packageTruncation y
    Integrable F (baseLevy cL) ∧
      packageDrift (cq c θ) cp - packageDrift (cq c θ) cL =
        cq c θ * ∫ y, F y ∂baseLevy cL := by
  dsimp only
  let B := baseLevy cL
  let E (y : ℝ) := Real.exp (w * y)
  let J := largestIndicator
  let Δ := cutoffChange
  let C := N1.compensation
  let T := packageTruncation
  have hJ (y : ℝ) : 0 ≤ J y := by
    change 0 ≤ largestIndicator y
    by_cases h : -Real.log 2 < y
    · rw [largestIndicator_apply h]; exact zero_le_one
    · rw [largestIndicator_zero (le_of_not_gt h)]
  have he : cp.levy = B.withDensity (fun y => ENNReal.ofReal (E y)) := hl
  have hj : cL.levy = B.withDensity (fun y => ENNReal.ofReal (J y)) := levy_eq_largestDensity hq hc
  have hmE : Measurable (fun y => ENNReal.ofReal (E y)) := by dsimp [E]; fun_prop
  have hmJ : Measurable (fun y => ENNReal.ofReal (J y)) := measurable_largestIndicator.ennreal_ofReal
  have hE := integrable_cutoffChange cp
  have hL := integrable_cutoffChange cL
  have hEF : Integrable (fun y => E y * Δ y) B := by
    rw [he, integrable_withDensity_iff_integrable_smul' hmE
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hE
    simpa only [E, smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using hE
  have hJF : Integrable (fun y => J y * Δ y) B := by
    rw [hj, integrable_withDensity_iff_integrable_smul' hmJ
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hL
    simpa only [smul_eq_mul, ENNReal.toReal_ofReal (hJ _)] using hL
  have hEi : (∫ y, Δ y ∂cp.levy) = ∫ y, E y * Δ y ∂B := by
    rw [he, integral_withDensity_eq_integral_toReal_smul hmE (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [E, smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  have hJi : (∫ y, Δ y ∂cL.levy) = ∫ y, J y * Δ y ∂B := by
    rw [hj, integral_withDensity_eq_integral_toReal_smul hmJ (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hJ _)]
  let G (y : ℝ) := (E y - J y) * C y
  have hGC : G =ᵐ[cL.levy]
      (Iic (1 : ℝ)).indicator (fun y => (1 - Real.exp y) * (Real.exp (w * y) - 1)) := by
    have hh := (levy_eq_largestDensity hq hc)
    have h₀ : ∀ᵐ y ∂cL.levy, y ∈ Ioi (-Real.log 2) := by
      rw [hh]
      apply ae_iff.mpr
      change (B.withDensity (fun y => ENNReal.ofReal (J y))) (Ioi (-Real.log 2))ᶜ = 0
      rw [withDensity_apply _ measurableSet_Ioi.compl, lintegral_eq_zero_iff hmJ]
      filter_upwards [ae_restrict_mem (μ := B) measurableSet_Ioi.compl] with y hy
      change ¬ -Real.log 2 < y at hy
      change ENNReal.ofReal (largestIndicator y) = 0
      rw [largestIndicator_zero (le_of_not_gt hy), ENNReal.ofReal_zero]
    filter_upwards [h₀] with y hy
    dsimp only [G, E, C, J]
    rw [largestIndicator_apply hy]
    by_cases hs : y ≤ 1 <;> simp [N1.compensation, hs, mul_comm]
  have hGCi : Integrable G cL.levy := by
    apply Integrable.congr _ hGC.symm
    rw [integrable_indicator_iff measurableSet_Iic]
    exact integrableOn_cutoffIntegrand cL hw
  have hGCe : (∫ y, G y ∂cL.levy) = cutoffDrift cL w := by
    rw [integral_congr_ae hGC, integral_indicator measurableSet_Iic]
    rfl
  have he' : G ∘ jumpMap =ᵐ[cL.levy.restrict (Iio 0)]
      fun y => Real.exp y * negativePower w y := by
    have hbelow := (ae_map_iff measurable_jumpMap.aemeasurable measurableSet_Iic).mp
      (imageLevy_ae_below_half hc)
    filter_upwards [hbelow, ae_restrict_mem (μ := cL.levy) measurableSet_Iio] with y hy hy₀
    have hy' := jumpMap_neg hy₀
    dsimp only [Function.comp_apply, G, E, J, C]
    rw [largestIndicator_zero hy, sub_zero, N1.compensation,
      indicator_of_mem (show jumpMap y ∈ Iic (1 : ℝ) from hy'.le.trans zero_le_one),
      exp_mul_jumpMap hy₀, exp_jumpMap hy₀]
    unfold negativePower
    ring
  have hGm : Measurable G := by
    dsimp only [G, E, J, C]
    exact ((by fun_prop : Measurable (fun y => Real.exp (w * y))).sub measurable_largestIndicator).mul
      N1.measurable_compensation
  have hGI : Integrable G (imageLevy cL) :=
    (integrable_map_measure hGm.aestronglyMeasurable measurable_jumpMap.aemeasurable).mpr
      ((integrableOn_compensationIntegrand cL hn).congr he'.symm)
  have hGIe : (∫ y, G y ∂imageLevy cL) = compensationDrift cL w := by
    rw [imageLevy, integral_map measurable_jumpMap.aemeasurable hGm.aestronglyMeasurable]
    change (∫ y in Iio (0 : ℝ), (G ∘ jumpMap) y ∂cL.levy) = _
    rw [integral_congr_ae he']
    rfl
  have hG : Integrable G B := integrable_add_measure.mpr ⟨hGCi, hGI⟩
  have hGe : (∫ y, G y ∂B) = cutoffDrift cL w + compensationDrift cL w := by
    rw [show B = cL.levy + imageLevy cL from rfl, integral_add_measure hGCi hGI, hGCe, hGIe]
  have hF (y : ℝ) : (E y - J y) * T y = (E y * Δ y - J y * Δ y) - G y := by
    dsimp only [Δ, cutoffChange, G, C, T]
    ring
  change Integrable (fun y => (E y - J y) * T y) B ∧ _
  refine ⟨((hEF.sub hJF).sub hG).congr (Eventually.of_forall fun y => (hF y).symm), ?_⟩
  have hI : (∫ y, (E y - J y) * T y ∂B) = ∫ y, (E y * Δ y - J y * Δ y) - G y ∂B :=
    integral_congr_ae (Eventually.of_forall hF)
  rw [hI, integral_sub (f := fun y => E y * Δ y - J y * Δ y) (hEF.sub hJF) hG,
    integral_sub hEF hJF, hGe, ← hEi, ← hJi, packageDrift, packageDrift, hd, shiftedDrift, hσ]
  simp only [NNReal.coe_zero, zero_mul]
  ring

private theorem density_tilt_transfer {q : ℕ → ℝ≥0} {c γ θ x : ℝ}
    (hq : IsWeightClass q c γ θ) (hx : 0 < x) (h1 : x ≠ 1) :
    cq c θ * baseRatioDensity θ x * (Real.exp ((θ + 3 / 2) * Real.log x) -
      largestIndicator (Real.log x)) = ratioJumpDensity .infinite c θ x - ratioJumpDensity .largest c θ x := by
  obtain ⟨hn, hp⟩ := largest_density_constants hq
  have he : Real.exp ((θ + 3 / 2) * Real.log x) = x ^ (θ + 3 / 2) := by
    rw [Real.rpow_def_of_pos hx, mul_comm]
  have hxpow : x ^ (-θ - 1) * x ^ (θ + 3 / 2) = x ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hx, show -θ - 1 + (θ + 3 / 2) = 1 / 2 by ring]
  have hi : largestIndicator (Real.log x) = limitSplitFactor .largest x := by
    unfold limitSplitFactor
    by_cases h : 1 / 2 < x
    · rw [ite_eq_left h, largestIndicator_apply (log_half ▸ Real.log_lt_log (by norm_num) h)]
    · rw [ite_eq_right h, largestIndicator_zero (log_half ▸ Real.log_le_log hx (le_of_not_gt h))]
  rw [he, hi]
  unfold ratioJumpDensity baseRatioDensity
  rcases lt_or_gt_of_ne h1 with h | h
  · simp only [ite_eq_right h.asymm, limitSplitFactor, one_mul, perimeterWeightExponent]
    unfold negDensity
    rw [← hn, ← hxpow]
    ring
  · have hh : 1 / 2 < x := (by norm_num : (1 / 2 : ℝ) < 1).trans h
    simp only [ite_eq_left h, limitSplitFactor, ite_eq_left hh, perimeterWeightExponent]
    unfold posDensity
    rw [← hxpow]
    linear_combination hp * (x - 1) ^ (-θ - 1) *
      (x ^ (-θ - 1) * x ^ (θ + 3 / 2) - x ^ (-θ - 1))

/-- The locally largest drift is fixed by the upper calibration and the
exact change of truncation under the Cramér tilt. -/
theorem perimeterDrift_largest_eq {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {cL cp : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ + 3 / 2)) :
    perimeterDrift .largest c θ = packageDrift (cq c θ) cL := by
  let w := θ + 3 / 2
  let a := cq c θ
  let F (y : ℝ) := (Real.exp (w * y) - largestIndicator y) * packageTruncation y
  have hθ : θ ∈ Ioo (1 / 2 : ℝ) (3 / 2) := ⟨hq.2.2.2.1, hq.2.2.2.2.1⟩
  have hw : w ∈ Ioo θ (2 * θ + 1) := by dsimp [w]; constructor <;> linarith [hθ.1]
  have hw₀ : 0 < w := by dsimp [w]; linarith [hθ.1]
  obtain ⟨hσ, hc⟩ := kappaThetaCell_data hθ hL
  obtain ⟨_, hl, hd⟩ := shift_data_of_cumulant_window hL hw₀.le hw hp
  have hfin : cL.kappa w ≠ ⊤ := by rw [hL.2.2 _ hw]; exact EReal.coe_ne_top _
  have hn := negativeMoment_ne_top_of_kappa_ne_top hfin
  obtain ⟨hF, htransfer⟩ := tilt_drift_transfer hq hc hw₀ hn hσ hl hd
  change Integrable F (baseLevy cL) at hF
  change packageDrift a cp - packageDrift a cL = a * ∫ y, F y ∂baseLevy cL at htransfer
  have hmF : Measurable F := by
    dsimp only [F]
    exact ((by fun_prop : Measurable fun y => Real.exp (w * y)).sub measurable_largestIndicator).mul
      measurable_packageTruncation
  have hFint := hF.const_mul a
  rw [baseLevy_eq_ratio hc,
    integrable_map_measure (hmF.const_mul a).aestronglyMeasurable Real.measurable_log.aemeasurable,
    integrable_withDensity_iff_integrable_smul' (measurable_baseRatioDensity θ).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hFint
  have he (x : ℝ) (hx : 0 < x) (h1 : x ≠ 1) :
      baseRatioDensity θ x * (a * F (Real.log x)) =
        compensatedDensity .infinite c θ x - compensatedDensity .largest c θ x := by
    have h := density_tilt_transfer hq hx h1
    dsimp only [F, a, w]
    change _ * (_ * (_ * truncatedLog x)) = _
    unfold compensatedDensity
    linear_combination h * truncatedLog x
  have hdiff : IntegrableOn (fun x => compensatedDensity .infinite c θ x -
      compensatedDensity .largest c θ x) (Ioi 0) := by
    apply hFint.congr
    let μ := volume.restrict (Ioi (0 : ℝ))
    filter_upwards [ae_restrict_mem measurableSet_Ioi, μ.ae_ne 1] with x hx h1
    rw [smul_eq_mul, ENNReal.toReal_ofReal (baseRatioDensity_nonneg hθ hx)]
    exact he x hx h1
  have hTi : a * (∫ y, F y ∂baseLevy cL) =
      ∫ x in Ioi (0 : ℝ), compensatedDensity .infinite c θ x - compensatedDensity .largest c θ x := by
    rw [← integral_const_mul, baseLevy_eq_ratio hc,
      integral_map Real.measurable_log.aemeasurable (hmF.const_mul a).aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul (measurable_baseRatioDensity θ).ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    let μ := volume.restrict (Ioi (0 : ℝ))
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi, μ.ae_ne 1] with x hx h1
    rw [smul_eq_mul, ENNReal.toReal_ofReal (baseRatioDensity_nonneg hθ hx)]
    exact he x hx h1
  have hw' : 0 ≤ w + -(1 / 2) := by dsimp [w]; linarith [hθ.1]
  have hinit : cL.kappa (w + -(1 / 2)) ≠ ⊤ := by
    rw [hL.2.2 _ ⟨by dsimp [w]; linarith, by dsimp [w]; linarith [hθ.1]⟩]
    exact EReal.coe_ne_top _
  obtain ⟨hi, _⟩ := kappa_difference_eq_package hσ hw₀ hw' hfin hinit hl hd
  have hMp := perimeterJumpMeasure_shift hq hL (by decide : PerimeterRule.infinite ≠ .largest)
  rw [perimeterWeightExponent, show 1 / 2 + θ + 1 = w by dsimp [w]; ring, ← hl] at hMp
  have hme : Measurable (realPackageJump (-(1 / 2))) := by
    unfold realPackageJump
    exact (by fun_prop : Measurable fun y => Real.exp (-(1 / 2) * y) - 1).sub
      (measurable_packageTruncation.const_mul _)
  have hI : IntegrableOn (compensatedDensity .infinite c θ) (Ioi 0) := by
    have hh : IntegrableOn (fun x => 2 * (ratioJumpDensity .infinite c θ x *
        realPackageJump (-(1 / 2)) (Real.log x))) (Ioi 0) :=
      (integrableOn_perimeterJumpMeasure_ratio hq .infinite hme
        (hMp.symm ▸ hi.smul_measure ENNReal.ofReal_ne_top)).const_mul 2
    exact hh.congr_fun (fun _ hx => (upper_drift_test hx).symm) measurableSet_Ioi
  have hL' : IntegrableOn (compensatedDensity .largest c θ) (Ioi 0) :=
    (hI.sub hdiff).congr (Eventually.of_forall fun x => sub_sub_cancel _ _)
  rw [hTi, integral_sub hI hL'] at htransfer
  have hupper := perimeterDrift_infinite_eq hq hL hp
  unfold perimeterDrift at hupper ⊢
  change (∫ x in Ioi (0 : ℝ), compensatedDensity .infinite c θ x) + 2 * _ = _ at hupper
  change (∫ x in Ioi (0 : ℝ), compensatedDensity .largest c θ x) + 2 * _ = _
  linear_combination hupper + htransfer

end GrowthFragmentationMartingales.P66
