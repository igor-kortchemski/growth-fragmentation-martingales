/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T51.Continuation

/-! Construction and moment bounds for the locally largest candidate measure. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace GrowthFragmentationMartingales.T51

open N2Shift

private lemma expTiltedLevy_density (c : Characteristics) (w : ℝ) :
    (c.expTiltedLevy w).withDensity (tiltWeight w) = c.levy := by
  change (c.levy.withDensity (tiltWeight (-w))).withDensity (tiltWeight w) = c.levy
  have he : tiltWeight w = fun y => (tiltWeight (-w) y)⁻¹ := by
    funext y
    rw [tiltWeight, tiltWeight, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_mul,
      neg_neg]
  rw [he]
  exact withDensity_inv_same (measurable_tiltWeight (-w))
    (.of_forall fun _ => ENNReal.ofReal_pos.mpr (Real.exp_pos _) |>.ne')
    (.of_forall fun _ => ENNReal.ofReal_ne_top)

private lemma reconstruction_min_lt_top (c : Characteristics) {w : ℝ} (hw : 0 ≤ w)
    {μ : Measure ℝ} (hs : μ (Iio (-Real.log 2)) = 0) (hμ : μ ≤ c.expTiltedLevy w) :
    ∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂μ < ⊤ := by
  have hres : μ.restrict (Ici (-Real.log 2)) = μ := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply mem_ae_iff.mpr
    change μ (Ici (-Real.log 2))ᶜ = 0
    rwa [compl_Ici]
  rw [← hres]
  refine lt_of_le_of_lt (lintegral_mono' (Measure.restrict_mono Subset.rfl hμ) le_rfl) ?_
  change ∫⁻ y in Ici (-Real.log 2), ENNReal.ofReal (min 1 (y ^ 2))
      ∂c.levy.withDensity (tiltWeight (-w)) < ⊤
  rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _
    (measurable_tiltWeight (-w)) _ measurableSet_Ici (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine lt_of_le_of_lt (b := ∫⁻ y in Ici (-Real.log 2),
    tiltWeight (-w) (-Real.log 2) * ENNReal.ofReal (min 1 (y ^ 2)) ∂c.levy) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := c.levy) measurableSet_Ici] with y hy
    change tiltWeight (-w) y * _ ≤ _
    gcongr
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hy (neg_nonpos.mpr hw)))
  · rw [lintegral_const_mul _ (by fun_prop)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((setLIntegral_le_lintegral _ _).trans_lt c.lintegral_min_sq_lt_top)

private lemma reconstruction_exp_moment (c : Characteristics) {w r : ℝ}
    (hm : ∫⁻ y in Ioi 1, ENNReal.ofReal (Real.exp (r * y)) ∂c.levy < ⊤) :
    ∫⁻ y in Ioi 1, ENNReal.ofReal (Real.exp ((r + w) * y))
      ∂largestLogMeasure (c.expTiltedLevy w) < ⊤ := by
  rw [show (largestLogMeasure (c.expTiltedLevy w)).restrict (Ioi 1) =
      (c.expTiltedLevy w).restrict (Ioi 1) by
    rw [← Measure.restrict_restrict_of_subset (show Ioi (1 : ℝ) ⊆ Ici 0 from
      fun _ hy => zero_le_one.trans (mem_Ioi.mp hy).le), largestLogMeasure_nonneg,
      Measure.restrict_restrict_of_subset (show Ioi (1 : ℝ) ⊆ Ici 0 from
        fun _ hy => zero_le_one.trans (mem_Ioi.mp hy).le)]]
  change ∫⁻ y in Ioi 1, ENNReal.ofReal (Real.exp ((r + w) * y))
    ∂c.levy.withDensity (tiltWeight (-w)) < ⊤
  rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _
    (measurable_tiltWeight (-w)) _ measurableSet_Ioi (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  convert hm using 1
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro y _
  change ENNReal.ofReal (Real.exp (-w * y)) * ENNReal.ofReal (Real.exp ((r + w) * y)) = _
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, show -w * y + (r + w) * y = r * y by ring]

private lemma levy_Iic_boundary_lt_top (c : Characteristics) :
    c.levy (Iic (-Real.log 2)) < ⊤ := by
  let k := ENNReal.ofReal (min 1 ((-Real.log 2) ^ 2))
  have hk : k ≠ 0 := by
    apply ne_of_gt
    exact ENNReal.ofReal_pos.mpr (lt_min zero_lt_one (sq_pos_of_ne_zero boundary_neg.ne))
  have hi : k * c.levy (Iic (-Real.log 2)) < ⊤ := by
    rw [← setLIntegral_const]
    apply lt_of_le_of_lt _ c.lintegral_min_sq_lt_top
    refine le_trans ?_ (setLIntegral_le_lintegral (Iic (-Real.log 2)) (fun y : ℝ => ENNReal.ofReal (min 1 (y ^ 2))))
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := c.levy) measurableSet_Iic] with y hy
    exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (by
      nlinarith [mul_nonneg
        (sub_nonneg.mpr (show y ≤ -Real.log 2 from hy))
        (show 0 ≤ -Real.log 2 - y by linarith [mem_Iic.mp hy]),
        mul_nonneg (neg_nonneg.mpr boundary_neg.le)
          (sub_nonneg.mpr (show y ≤ -Real.log 2 from hy))]))
  by_contra ht
  rw [not_lt_top_iff.mp ht, ENNReal.mul_top hk] at hi
  exact lt_irrefl _ hi

private lemma reconstruction_negativeMoment (c cL : Characteristics) (w : ℝ)
    (hs : cL.levy (Iio (-Real.log 2)) = 0) (hbase : baseLevy cL = c.expTiltedLevy w) :
    negativeMoment cL w ≠ ⊤ := by
  have hmeas : c.levy = cL.levy.withDensity (tiltWeight w) +
      (imageLevy cL).withDensity (tiltWeight w) := by
    rw [← withDensity_add_measure, ← baseLevy, hbase, expTiltedLevy_density]
  have hdom : (imageLevy cL).withDensity (tiltWeight w) ≤ c.levy :=
    Measure.le_iff.mpr fun s hs => by rw [hmeas, Measure.add_apply]; exact le_add_left le_rfl
  have hs' : ∀ᵐ y ∂cL.levy, y ∈ (Iio (-Real.log 2))ᶜ := mem_ae_iff.mpr (by
    change cL.levy ((Iio (-Real.log 2))ᶜ)ᶜ = 0
    rwa [compl_compl])
  have himg : (imageLevy cL).restrict (Iic (-Real.log 2)) = imageLevy cL := by
    apply Measure.restrict_eq_self_of_ae_mem
    change ∀ᵐ z ∂(cL.levy.restrict (Iio 0)).map jumpMap, z ∈ Iic (-Real.log 2)
    apply (ae_map_iff measurable_jumpMap.aemeasurable
      (show MeasurableSet {z : ℝ | z ∈ Iic (-Real.log 2)} from measurableSet_Iic)).mpr
    filter_upwards [hs'.filter_mono (ae_restrict_le (s := Iio 0)),
      ae_restrict_mem (μ := cL.levy) measurableSet_Iio] with y hy hy0
    apply Real.exp_le_exp.mp
    rw [exp_jumpMap hy0, exp_boundary]
    have h := Real.exp_le_exp.mpr (le_of_not_gt hy)
    rw [exp_boundary] at h
    linarith
  have hmoment : negativeMoment cL w =
      ((imageLevy cL).withDensity (tiltWeight w)) (Iic (-Real.log 2)) := by
    rw [withDensity_apply _ measurableSet_Iic, himg, imageLevy,
      lintegral_map (measurable_tiltWeight w) measurable_jumpMap]
    exact (setLIntegral_congr_fun measurableSet_Iio fun y hy => tiltWeight_jumpMap hy w).symm
  exact ne_of_lt (hmoment.trans_le (Measure.le_iff.mp hdom _ measurableSet_Iic) |>.trans_lt
    (levy_Iic_boundary_lt_top c))

/-- The measure supplied by symmetry, with provisional zero drift and killing. -/
lemma exists_candidate (c : Characteristics) {w r : ℝ} (hw : 0 ≤ w) (hr : 0 < r)
    (hm : ∫⁻ y in Ioi 1, ENNReal.ofReal (Real.exp (r * y)) ∂c.levy < ⊤)
    (ht : c.SymmetryTest w) :
    ∃ cL : Characteristics, cL.sigmaSq = c.sigmaSq ∧
      cL.levy (Iio (-Real.log 2)) = 0 ∧ baseLevy cL = c.expTiltedLevy w ∧
      tiltedLevy cL w = c.levy ∧ negativeMoment cL w ≠ ⊤ ∧
      largeMoment cL (r + w) ≠ ⊤ := by
  let ν := c.expTiltedLevy w
  let μ := largestLogMeasure ν
  have hbase : μ + (μ.restrict (Iio 0)).map jumpMap = ν := by
    apply largestLogMeasure_symmetrize
    exact ht
  have hμ : μ ≤ ν := Measure.le_iff.mpr fun s hs => by
    rw [← hbase, Measure.add_apply]
    exact le_add_right le_rfl
  have hs : μ (Iio (-Real.log 2)) = 0 := largestLogMeasure_below ν
  have hzero : μ {0} = 0 := by
    apply le_antisymm (a := μ {0}) _ (by positivity)
    refine (Measure.le_iff.mp hμ _ (measurableSet_singleton _) : μ {0} ≤ ν {0}).trans ?_
    change (c.levy.withDensity (tiltWeight (-w))) {0} ≤ 0
    rw [withDensity_apply _ (measurableSet_singleton _),
      Measure.restrict_eq_zero.mpr c.levy_zero, lintegral_zero_measure]
  have he := reconstruction_exp_moment c (w := w) hm
  let cL : Characteristics :=
    { sigmaSq := c.sigmaSq
      drift := 0
      killing := 0
      levy := μ
      levy_zero := hzero
      lintegral_min_sq_lt_top := reconstruction_min_lt_top c hw hs hμ
      exists_exp_moment := ⟨r + w, add_pos_of_pos_of_nonneg hr hw, he⟩ }
  have hb : baseLevy cL = ν := hbase
  refine ⟨cL, rfl, hs, hb, ?_, reconstruction_negativeMoment c cL w hs hb, ?_⟩
  · rw [tiltedLevy_eq, hb, expTiltedLevy_density]
  · exact (psi_ne_top_iff cL _).mp (psi_ne_top_of_exp_moment cL le_rfl he)

end GrowthFragmentationMartingales.T51
