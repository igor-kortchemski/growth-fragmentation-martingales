/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.UnorderedJumps
public import GrowthFragmentationMartingales.Proofs.Shift.Identity

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GrowthFragmentationMartingales.C67

open N2Shift

/-- The continuing particle takes the larger of the two ratios at a
negative jump. Positive Lévy jumps retain their original size. -/
noncomputable def largestLogRatio (y : ℝ) : ℝ :=
  Real.log (splitRatios y).2

theorem measurable_largestLogRatio : Measurable largestLogRatio := by
  unfold largestLogRatio splitRatios
  fun_prop

theorem largestLogRatio_eq_self {y : ℝ} (hy : -Real.log 2 ≤ y) :
    largestLogRatio y = y := by
  have he := Real.exp_le_exp.mpr hy
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), inv_eq_one_div] at he
  unfold largestLogRatio splitRatios
  rw [max_eq_left (by linarith), Real.log_exp]

theorem largestLogRatio_eq_jumpMap {y : ℝ} (hy : y < -Real.log 2) :
    largestLogRatio y = jumpMap y := by
  have he := Real.exp_lt_exp.mpr hy
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), inv_eq_one_div] at he
  unfold largestLogRatio splitRatios jumpMap
  rw [max_eq_right (by linarith : Real.exp y ≤ 1 - Real.exp y)]

/-- The nonnegative Lévy jumps agree in both orientations. -/
theorem levy_restrict_nonnegative_eq_of_kappaTheta {θ : ℝ} (hθ : 1 / 2 < θ)
    {c cL : Characteristics}
    (hκ : ∀ q ∈ Ioo θ (2 * θ + 1), c.kappa q = (kappaTheta θ q : EReal))
    (hL : ∀ q ∈ Ioo θ (2 * θ + 1), cL.kappa q = (kappaTheta θ q : EReal)) :
    c.levy.restrict (Ici 0) = cL.levy.restrict (Ici 0) := by
  have hbase := (symmetric_data_eq_of_kappaTheta hθ hκ hL).1
  have himage (d : Characteristics) : (imageLevy d).restrict (Ici 0) = 0 := by
    exact Measure.restrict_eq_zero.mpr (imageLevy_apply_eq_zero_of_subset_Ici measurableSet_Ici subset_rfl)
  have hh := congrArg (fun M : Measure ℝ => M.restrict (Ici 0)) hbase
  simpa only [baseLevy, Measure.restrict_add, himage, add_zero] using hh

/-- Reflecting the jumps across the half-perimeter ratio gives exactly the
Lévy measure in the locally largest representation. -/
theorem map_largestLogRatio_eq_of_kappaThetaCell {θ : ℝ} (hθ : 1 / 2 < θ)
    {c cL : Characteristics}
    (hκ : ∀ q ∈ Ioo θ (2 * θ + 1), c.kappa q = (kappaTheta θ q : EReal))
    (hL : IsKappaThetaCell θ cL) :
    c.levy.map largestLogRatio = cL.levy := by
  have hr : ∀ᵐ y ∂cL.levy, -Real.log 2 ≤ y := by
    rw [ae_iff]
    have he : {y : ℝ | ¬ -Real.log 2 ≤ y} = Iio (-Real.log 2) := by
      ext y
      exact not_le
    rw [he]
    exact hL.2.1
  have hid (s : Set ℝ) : (cL.levy.restrict s).map largestLogRatio = cL.levy.restrict s := by
    have hh : largestLogRatio =ᵐ[cL.levy.restrict s] (id : ℝ → ℝ) :=
      (hr.filter_mono (ae_mono Measure.restrict_le_self)).mono fun _ hy => largestLogRatio_eq_self hy
    exact (Measure.map_congr hh).trans Measure.map_id
  have hmap (μ : Measure ℝ) :
      μ.map largestLogRatio = (μ.map splitRatios).map (fun r : ℝ × ℝ => Real.log r.2) := by
    rw [Measure.map_map]
    · rfl
    · fun_prop
    · unfold splitRatios
      fun_prop
  have hn : (c.levy.restrict (Iio 0)).map largestLogRatio = cL.levy.restrict (Iio 0) := by
    rw [hmap, map_splitRatios_eq_of_kappaTheta hθ hκ hL.2.2, ← hmap, hid]
  have hpos := levy_restrict_nonnegative_eq_of_kappaTheta hθ hκ hL.2.2
  calc
    c.levy.map largestLogRatio =
        (c.levy.restrict (Iio 0) + c.levy.restrict (Ici 0)).map largestLogRatio := by
      rw [← compl_Iio, Measure.restrict_add_restrict_compl measurableSet_Iio]
    _ = cL.levy.restrict (Iio 0) + cL.levy.restrict (Ici 0) := by
      rw [Measure.map_add _ _ measurable_largestLogRatio, hn, hpos, hid]
    _ = _ := by rw [← compl_Iio, Measure.restrict_add_restrict_compl measurableSet_Iio]

private noncomputable def shiftedDriftIntegrand (ω y : ℝ) : ℝ :=
  (Iic (1 : ℝ)).indicator (fun z => (1 - Real.exp z) * (Real.exp (ω * z) - 1)) y +
    (Iio (0 : ℝ)).indicator (fun z => Real.exp z * (1 - Real.exp z) ^ ω) y

private theorem shiftedDriftIntegrand_measurable (ω : ℝ) : Measurable (shiftedDriftIntegrand ω) := by
  unfold shiftedDriftIntegrand
  exact (Measurable.indicator (by fun_prop) measurableSet_Iic).add
    (Measurable.indicator (by fun_prop) measurableSet_Iio)

private theorem shiftedDriftIntegrand_integral (c : Characteristics) {ω : ℝ}
    (hω : 0 < ω) (hn : negativeMoment c ω ≠ ⊤) :
    Integrable (shiftedDriftIntegrand ω) c.levy ∧
      (∫ y, shiftedDriftIntegrand ω y ∂c.levy) = cutoffDrift c ω + compensationDrift c ω := by
  have hcut := (integrableOn_cutoffIntegrand c hω).integrable_indicator measurableSet_Iic
  have hcomp (q : ℝ) : negativePower ω q = (1 - Real.exp q) ^ ω := rfl
  have hcm : IntegrableOn (fun z => Real.exp z * (1 - Real.exp z) ^ ω) (Iio 0) c.levy := by
    simpa only [hcomp] using integrableOn_compensationIntegrand c hn
  have hneg := hcm.integrable_indicator measurableSet_Iio
  refine ⟨hcut.add hneg, ?_⟩
  simp only [shiftedDriftIntegrand, integral_add hcut hneg,
    integral_indicator measurableSet_Iic, integral_indicator measurableSet_Iio]
  rfl

private theorem shiftedDriftIntegrand_largest (ω y : ℝ) :
    shiftedDriftIntegrand ω (largestLogRatio y) =
      shiftedDriftIntegrand ω y + (Iio (-Real.log 2)).indicator (fun z => 1 - 2 * Real.exp z) y := by
  by_cases hy : y < -Real.log 2
  · have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hy₀ : y < 0 := by linarith
    have hj₀ := jumpMap_neg hy₀
    rw [largestLogRatio_eq_jumpMap hy]
    simp only [shiftedDriftIntegrand, indicator_of_mem (mem_Iio.mpr hy),
      indicator_of_mem (mem_Iio.mpr hy₀), indicator_of_mem (mem_Iio.mpr hj₀),
      indicator_of_mem (mem_Iic.mpr (by linarith : y ≤ 1)),
      indicator_of_mem (mem_Iic.mpr (by linarith : jumpMap y ≤ 1)),
      exp_jumpMap hy₀, sub_sub_cancel]
    have he (z : ℝ) : Real.exp (ω * z) = Real.exp z ^ ω := by
      rw [Real.rpow_def_of_pos (Real.exp_pos z), Real.log_exp, mul_comm]
    rw [he y, he (jumpMap y), exp_jumpMap hy₀]
    ring
  · rw [largestLogRatio_eq_self (not_lt.mp hy),
      indicator_of_notMem (show y ∉ Iio (-Real.log 2) from hy), add_zero]

/-- The change of drift compensates the difference between the two
continuing ratios at reflected jumps. -/
theorem drift_eq_of_largestLogRatio {θ : ℝ} (hθ : 1 / 2 < θ)
    {c cL : Characteristics}
    (hκ : ∀ q ∈ Ioo θ (2 * θ + 1), c.kappa q = (kappaTheta θ q : EReal))
    (hL : IsKappaThetaCell θ cL) :
    cL.drift = c.drift + ∫ y in Iio (-Real.log 2), (1 - 2 * Real.exp y) ∂c.levy := by
  let ω := θ + 1 / 2
  have hω : 0 < ω := by dsimp [ω]; linarith
  have hcN : negativeMoment c ω ≠ ⊤ :=
    negativeMoment_ne_top_of_kappa_ne_top ((P52.roots_of_kappaTheta hθ hκ).2.2.2.1.trans_ne EReal.zero_ne_top)
  have hcLN : negativeMoment cL ω ≠ ⊤ :=
    negativeMoment_ne_top_of_kappa_ne_top ((P52.roots_of_kappaTheta hθ hL.2.2).2.2.2.1.trans_ne EReal.zero_ne_top)
  obtain ⟨hc, hc'⟩ := shiftedDriftIntegrand_integral c hω hcN
  obtain ⟨hLc, hLc'⟩ := shiftedDriftIntegrand_integral cL hω hcLN
  have hmap := map_largestLogRatio_eq_of_kappaThetaCell hθ hκ hL
  let g := shiftedDriftIntegrand ω
  let d := (Iio (-Real.log 2)).indicator (fun y => 1 - 2 * Real.exp y)
  have hint : Integrable (g ∘ largestLogRatio) c.levy :=
    (integrable_map_measure (shiftedDriftIntegrand_measurable ω).aestronglyMeasurable
      measurable_largestLogRatio.aemeasurable).mp (hmap.symm ▸ hLc)
  have hd : Integrable d c.levy := by
    apply (hint.sub hc).congr
    filter_upwards with y
    change shiftedDriftIntegrand ω (largestLogRatio y) - shiftedDriftIntegrand ω y = d y
    rw [shiftedDriftIntegrand_largest]
    exact add_sub_cancel_left _ _
  have he : (∫ y, g y ∂cL.levy) = (∫ y, g y ∂c.levy) + (∫ y, d y ∂c.levy) := by
    rw [← hmap, integral_map measurable_largestLogRatio.aemeasurable
      (shiftedDriftIntegrand_measurable ω).aestronglyMeasurable, ← integral_add hc hd]
    exact integral_congr_ae (ae_of_all _ (shiftedDriftIntegrand_largest ω))
  dsimp only [g, d] at he
  rw [hLc', hc', integral_indicator measurableSet_Iio] at he
  obtain ⟨_, hσ, hb⟩ := symmetric_data_eq_of_kappaTheta hθ hκ hL.2.2
  change shiftedDrift c ω = shiftedDrift cL ω at hb
  unfold shiftedDrift at hb
  rw [hσ] at hb
  linarith

private noncomputable def combinedJumpIntegrand (q y : ℝ) : ℝ :=
  (Iic (1 : ℝ)).indicator (smallIntegrand q) y +
    (Iio (0 : ℝ)).indicator (negativePower q) y

private theorem combinedJumpIntegrand_measurable (q : ℝ) : Measurable (combinedJumpIntegrand q) := by
  unfold combinedJumpIntegrand
  exact (Measurable.indicator (by unfold smallIntegrand; fun_prop) measurableSet_Iic).add
    (Measurable.indicator (measurable_negativePower q) measurableSet_Iio)

private theorem combinedJumpIntegrand_integral (c : Characteristics) {q : ℝ}
    (hq : 0 ≤ q) (hn : negativeMoment c q ≠ ⊤) :
    Integrable (combinedJumpIntegrand q) c.levy ∧
      (∫ y, combinedJumpIntegrand q y ∂c.levy) =
        (∫ y in Iic 1, smallIntegrand q y ∂c.levy) + (negativeMoment c q).toReal := by
  have hsmall := (integrable_smallIntegrand c hq).integrable_indicator measurableSet_Iic
  have hneg := (integrableOn_negativePower c hn).integrable_indicator measurableSet_Iio
  refine ⟨hsmall.add hneg, ?_⟩
  simp only [combinedJumpIntegrand, integral_add hsmall hneg,
    integral_indicator measurableSet_Iic, integral_indicator measurableSet_Iio,
    negativeMoment_toReal_eq_integral c hn]

private theorem combinedJumpIntegrand_largest (q y : ℝ) :
    combinedJumpIntegrand q (largestLogRatio y) =
      combinedJumpIntegrand q y - q * (Iio (-Real.log 2)).indicator (fun z => 1 - 2 * Real.exp z) y := by
  by_cases hy : y < -Real.log 2
  · have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hy₀ : y < 0 := by linarith
    have hj₀ := jumpMap_neg hy₀
    rw [largestLogRatio_eq_jumpMap hy]
    simp only [combinedJumpIntegrand, indicator_of_mem (mem_Iio.mpr hy),
      indicator_of_mem (mem_Iio.mpr hy₀), indicator_of_mem (mem_Iio.mpr hj₀),
      indicator_of_mem (mem_Iic.mpr (by linarith : y ≤ 1)),
      indicator_of_mem (mem_Iic.mpr (by linarith : jumpMap y ≤ 1)),
      smallIntegrand, negativePower, exp_jumpMap hy₀, sub_sub_cancel]
    have he (z : ℝ) : Real.exp (q * z) = Real.exp z ^ q := by
      rw [Real.rpow_def_of_pos (Real.exp_pos z), Real.log_exp, mul_comm]
    rw [he y, he (jumpMap y), exp_jumpMap hy₀]
    ring
  · rw [largestLogRatio_eq_self (not_lt.mp hy),
      indicator_of_notMem (show y ∉ Iio (-Real.log 2) from hy), mul_zero, sub_zero]

/-- Reflection changes neither the killing rate nor the Gaussian part.
In particular, all realizations of the cumulant in Corollary 6.7 are unkilled. -/
theorem killing_eq_zero_of_kappaTheta {θ : ℝ} (hθ : 1 / 2 < θ)
    {c cL : Characteristics}
    (hκ : ∀ q ∈ Ioo θ (2 * θ + 1), c.kappa q = (kappaTheta θ q : EReal))
    (hL : IsKappaThetaCell θ cL) : c.killing = 0 := by
  let q := θ + 1 / 2
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hq' : 0 < q := by dsimp [q]; linarith
  have hroot := (P52.roots_of_kappaTheta hθ hκ).2.2.2.1
  have hrootL := (P52.roots_of_kappaTheta hθ hL.2.2).2.2.2.1
  have hf : c.kappa q ≠ ⊤ := hroot.trans_ne EReal.zero_ne_top
  have hfL : cL.kappa q ≠ ⊤ := hrootL.trans_ne EReal.zero_ne_top
  have hn := negativeMoment_ne_top_of_kappa_ne_top hf
  have hnL := negativeMoment_ne_top_of_kappa_ne_top hfL
  obtain ⟨hc, hc'⟩ := combinedJumpIntegrand_integral c hq hn
  obtain ⟨hLc, hLc'⟩ := combinedJumpIntegrand_integral cL hq hnL
  have hpos := levy_restrict_nonnegative_eq_of_kappaTheta hθ hκ hL.2.2
  have hlarge (d : Characteristics) :
      largeMoment d q = ∫⁻ y in Ioi 1, ENNReal.ofReal (Real.exp (q * y) - 1)
        ∂(d.levy.restrict (Ici 0)) := by
    unfold largeMoment
    rw [Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (fun x hx => by exact (by norm_num : (0 : ℝ) ≤ 1).trans hx.le)]
  have heq : largeMoment c q = largeMoment cL q := by rw [hlarge c, hlarge cL, hpos]
  let g := combinedJumpIntegrand q
  let d := (Iio (-Real.log 2)).indicator (fun y => 1 - 2 * Real.exp y)
  have hmap := map_largestLogRatio_eq_of_kappaThetaCell hθ hκ hL
  have hint : Integrable (g ∘ largestLogRatio) c.levy :=
    (integrable_map_measure (combinedJumpIntegrand_measurable q).aestronglyMeasurable
      measurable_largestLogRatio.aemeasurable).mp (hmap.symm ▸ hLc)
  have hd : Integrable (fun y => q * d y) c.levy := by
    apply (hc.sub hint).congr
    filter_upwards with y
    change combinedJumpIntegrand q y - combinedJumpIntegrand q (largestLogRatio y) = q * d y
    rw [combinedJumpIntegrand_largest, sub_sub_cancel]
  have hI : (∫ y, g y ∂cL.levy) = (∫ y, g y ∂c.levy) - q * ∫ y, d y ∂c.levy := by
    rw [← hmap, integral_map measurable_largestLogRatio.aemeasurable
      (combinedJumpIntegrand_measurable q).aestronglyMeasurable, ← integral_const_mul, ← integral_sub hc hd]
    exact integral_congr_ae (ae_of_all _ (combinedJumpIntegrand_largest q))
  dsimp only [g, d] at hI
  rw [hLc', hc', integral_indicator measurableSet_Iio] at hI
  have hd' := drift_eq_of_largestLogRatio hθ hκ hL
  have hσ := (symmetric_data_eq_of_kappaTheta hθ hκ hL.2.2).2.1
  have h₁ := kappa_toReal c q (largeMoment_ne_top_of_kappa_ne_top hf) hn
  have h₂ := kappa_toReal cL q (largeMoment_ne_top_of_kappa_ne_top hfL) hnL
  rw [hroot, EReal.toReal_zero, heq, hσ] at h₁
  rw [hrootL, EReal.toReal_zero, hL.1, NNReal.coe_zero, hd'] at h₂
  apply NNReal.coe_eq_zero.mp
  linarith only [hI, h₁, h₂]

/-- The jumps that change orientation form a finite-intensity part of any
admissible Lévy measure. -/
theorem measure_reflected_jumps_lt_top (c : Characteristics) :
    c.levy (Iio (-Real.log 2)) < ⊤ := by
  let a := Real.log 2
  have ha : 0 < a := Real.log_pos (by norm_num)
  let ε := ENNReal.ofReal (min 1 (a ^ 2))
  have hε : 0 < ε := ENNReal.ofReal_pos.mpr (lt_min zero_lt_one (sq_pos_of_pos ha))
  have hle : ε * c.levy (Iio (-a)) ≤
      ∫⁻ y in Iio (-a), ENNReal.ofReal (min 1 (y ^ 2)) ∂c.levy := by
    rw [← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := c.levy) (s := Iio (-a)) measurableSet_Iio] with y hy
    apply ENNReal.ofReal_le_ofReal
    exact min_le_min_left _ (by have hy' : y < -a := hy; nlinarith)
  have hfin := (hle.trans (setLIntegral_le_lintegral _ _)).trans_lt c.lintegral_min_sq_lt_top
  by_contra! h
  rw [top_unique h, ENNReal.mul_top hε.ne'] at hfin
  exact lt_irrefl _ hfin

/-- Cutting the jumps that change orientation leaves a common residual
Lévy triplet. The other component is finite and its two marks are paired
by the reflection map. -/
theorem finite_reflection_triplet {θ : ℝ} (hθ : 1 / 2 < θ)
    {c cL : Characteristics}
    (hκ : ∀ q ∈ Ioo θ (2 * θ + 1), c.kappa q = (kappaTheta θ q : EReal))
    (hL : IsKappaThetaCell θ cL) :
    let J := c.levy.restrict (Iio (-Real.log 2))
    let J' := J.map jumpMap
    let B := c.levy.restrict (Ici (-Real.log 2))
    IsFiniteMeasure J ∧ IsFiniteMeasure J' ∧
      c.levy = B + J ∧ cL.levy = B + J' ∧
      c.sigmaSq = cL.sigmaSq ∧ c.killing = cL.killing ∧
      c.drift + (∫ y, (1 - Real.exp y) ∂J) =
        cL.drift + ∫ y, (1 - Real.exp y) ∂J' := by
  intro J J' B
  let : IsFiniteMeasure J :=
    ⟨by
      change (c.levy.restrict (Iio (-Real.log 2))) univ < ⊤
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact measure_reflected_jumps_lt_top c⟩
  let : IsFiniteMeasure J' := inferInstanceAs (IsFiniteMeasure (J.map jumpMap))
  have hsplit : c.levy = B + J := by
    change c.levy = c.levy.restrict (Ici (-Real.log 2)) + c.levy.restrict (Iio (-Real.log 2))
    rw [add_comm, ← compl_Iio, Measure.restrict_add_restrict_compl measurableSet_Iio]
  have hB : B.map largestLogRatio = B := by
    have hh : largestLogRatio =ᵐ[B] (id : ℝ → ℝ) :=
      (ae_restrict_mem (μ := c.levy) (s := Ici (-Real.log 2)) measurableSet_Ici).mono
        fun _ hy => largestLogRatio_eq_self hy
    exact (Measure.map_congr hh).trans Measure.map_id
  have hJ : J.map largestLogRatio = J' :=
    Measure.map_congr ((ae_restrict_mem (μ := c.levy) (s := Iio (-Real.log 2)) measurableSet_Iio).mono
      fun _ hy => largestLogRatio_eq_jumpMap hy)
  have hcL : cL.levy = B + J' := by
    rw [← map_largestLogRatio_eq_of_kappaThetaCell hθ hκ hL, hsplit,
      Measure.map_add _ _ measurable_largestLogRatio, hB, hJ]
  have hneg : ∀ᵐ y ∂J, y < 0 := by
    filter_upwards [ae_restrict_mem (μ := c.levy) (s := Iio (-Real.log 2)) measurableSet_Iio] with y hy
    exact hy.trans (neg_lt_zero.mpr (Real.log_pos (by norm_num)))
  have hI : Integrable (fun y => (1 - Real.exp y)) J := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [hneg] with y hy
    have h₁ := Real.exp_le_one_iff.mpr hy.le
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h₁)]
    linarith [Real.exp_pos y]
  have hE : Integrable Real.exp J := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [hneg] with y hy
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos y)]
    exact Real.exp_le_one_iff.mpr hy.le
  refine ⟨inferInstance, inferInstance, hsplit, hcL,
    (symmetric_data_eq_of_kappaTheta hθ hκ hL.2.2).2.1,
    (killing_eq_zero_of_kappaTheta hθ hκ hL).trans hL.1.symm, ?_⟩
  have hmap : (∫ y, (1 - Real.exp y) ∂J') = ∫ y, Real.exp y ∂J := by
    change (∫ y, (1 - Real.exp y) ∂J.map jumpMap) = _
    rw [integral_map measurable_jumpMap.aemeasurable (by fun_prop)]
    apply integral_congr_ae
    filter_upwards [hneg] with y hy
    rw [exp_jumpMap hy, sub_sub_cancel]
  have he : (∫ y, (1 - 2 * Real.exp y) ∂J) =
      (∫ y, (1 - Real.exp y) ∂J) - ∫ y, Real.exp y ∂J := by
    rw [← integral_sub hI hE]
    congr 1
    funext y
    ring
  rw [hmap, drift_eq_of_largestLogRatio hθ hκ hL]
  change _ = (c.drift + ∫ y, (1 - 2 * Real.exp y) ∂J) + _
  rw [he, add_assoc, sub_add_cancel]

end GrowthFragmentationMartingales.C67
