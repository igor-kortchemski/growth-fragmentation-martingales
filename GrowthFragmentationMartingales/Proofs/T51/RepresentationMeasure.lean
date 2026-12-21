/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T51.Shift
public import GrowthFragmentationMartingales.Proofs.T51.Symmetry

/-! Identification of the locally largest representation's jump measure. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace GrowthFragmentationMartingales.T51

open N2Shift

lemma exp_boundary : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

lemma boundary_neg : -Real.log 2 < 0 := neg_neg_of_pos (Real.log_pos (by norm_num))

lemma expTiltedLevy_eq_baseLevy {c cL : Characteristics} {w : ℝ}
    (hlevy : c.levy = tiltedLevy cL w) : c.expTiltedLevy w = baseLevy cL := by
  rw [Characteristics.expTiltedLevy, hlevy, tiltedLevy_eq]
  have hweight : (fun y : ℝ => ENNReal.ofReal (Real.exp (-w * y))) =
      fun y => (tiltWeight w y)⁻¹ := by
    funext y
    rw [tiltWeight, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_mul]
  rw [hweight]
  exact withDensity_inv_same (measurable_tiltWeight w)
    (.of_forall fun _ => ENNReal.ofReal_pos.mpr (Real.exp_pos _) |>.ne')
    (.of_forall fun _ => ENNReal.ofReal_ne_top)

private lemma exp_preimage_neg : Real.exp ⁻¹' Ioo 0 1 = Iio 0 := by
  ext y
  simp [Real.exp_pos, Real.exp_lt_one_iff]

private lemma exp_map_jumpMap (μ : Measure ℝ) :
    ((μ.restrict (Iio 0)).map jumpMap).map Real.exp =
      ((μ.restrict (Iio 0)).map Real.exp).map reflectRatio := by
  rw [Measure.map_map Real.measurable_exp measurable_jumpMap,
    Measure.map_map measurable_reflectRatio Real.measurable_exp]
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Iio] with y hy
  simpa only [Function.comp_apply, reflectRatio] using exp_jumpMap hy

private lemma restrict_neg_jumpMap (μ : Measure ℝ) :
    ((μ.restrict (Iio 0)).map jumpMap).restrict (Iio 0) =
      (μ.restrict (Iio 0)).map jumpMap := by
  apply Measure.restrict_eq_self_of_ae_mem
  apply (ae_map_iff measurable_jumpMap.aemeasurable
    (show MeasurableSet {z : ℝ | z ∈ Iio (0 : ℝ)} from measurableSet_Iio)).mpr
  exact (ae_restrict_mem measurableSet_Iio).mono fun _ hy => jumpMap_neg hy

private lemma exp_preimage_ratio_upper : Real.exp ⁻¹' Ioo (1 / 2) 1 =
    Ioo (-Real.log 2) 0 := by
  ext y
  simp only [mem_preimage, mem_Ioo, Real.exp_lt_one_iff]
  rw [← exp_boundary, Real.exp_lt_exp]

private lemma exp_preimage_ratio_mid : Real.exp ⁻¹' {(1 / 2 : ℝ)} = {-Real.log 2} := by
  ext y
  simp only [mem_preimage, mem_singleton_iff]
  rw [← exp_boundary, Real.exp_eq_exp]

private lemma exp_preimage_ratio_large : Real.exp ⁻¹' Ico (1 / 2) 1 =
    Ico (-Real.log 2) 0 := by
  ext y
  simp only [mem_preimage, mem_Ico, Real.exp_lt_one_iff]
  rw [← exp_boundary, Real.exp_le_exp]

private lemma exp_map_injective : Function.Injective (Measure.map Real.exp) := by
  have hleft (μ : Measure ℝ) : (μ.map Real.exp).map Real.log = μ := by
    rw [Measure.map_map Real.measurable_log Real.measurable_exp,
      show Real.log ∘ Real.exp = id by funext y; exact Real.log_exp y, Measure.map_id]
  exact Function.LeftInverse.injective hleft

lemma symmetry_and_measure_of_tilted {c cL : Characteristics} {w : ℝ}
    (hs : cL.levy (Iio (-Real.log 2)) = 0) (hlevy : c.levy = tiltedLevy cL w) :
    c.SymmetryTest w ∧
    cL.levy.restrict (Ioi (-Real.log 2)) = (c.expTiltedLevy w).restrict (Ioi (-Real.log 2)) ∧
    cL.levy {-Real.log 2} = c.expTiltedLevy w {-Real.log 2} / 2 := by
  have hbase := expTiltedLevy_eq_baseLevy hlevy
  let μ := (cL.levy.restrict (Iio 0)).map Real.exp
  have hm : μ.restrict (Ico (1 / 2) 1) = μ := by
    change ((cL.levy.restrict (Iio 0)).map Real.exp).restrict (Ico (1 / 2) 1) = _
    rw [Measure.restrict_map Real.measurable_exp measurableSet_Ico, exp_preimage_ratio_large]
    congr 1
    apply Measure.restrict_eq_self_of_ae_mem
    have hc : ∀ᵐ y ∂cL.levy, y ∈ (Iio (-Real.log 2))ᶜ := mem_ae_iff.mpr (by
      change cL.levy ((Iio (-Real.log 2))ᶜ)ᶜ = 0
      rwa [compl_compl])
    filter_upwards [ae_restrict_mem (μ := cL.levy) measurableSet_Iio,
      hc.filter_mono (ae_restrict_le (s := Iio 0))] with y hy hc
    exact ⟨le_of_not_gt hc, hy⟩
  have hμ : ((c.expTiltedLevy w).map Real.exp).restrict (Ioo 0 1) = μ + μ.map reflectRatio := by
    rw [hbase, Measure.restrict_map Real.measurable_exp measurableSet_Ioo, exp_preimage_neg,
      baseLevy, imageLevy, Measure.restrict_add, restrict_neg_jumpMap,
      Measure.map_add _ _ Real.measurable_exp, exp_map_jumpMap]
  obtain ⟨hupper, hmid⟩ := symmetrizedRatio_data hm
  rw [← hμ] at hupper hmid
  refine ⟨?_, ?_, ?_⟩
  · unfold Characteristics.SymmetryTest
    rw [hμ]
    change μ + μ.map reflectRatio = (μ + μ.map reflectRatio).map reflectRatio
    exact reflectRatio_add_invariant μ
  · have hneg : (c.expTiltedLevy w).restrict (Ioo (-Real.log 2) 0) =
        cL.levy.restrict (Ioo (-Real.log 2) 0) := by
      change (((c.expTiltedLevy w).map Real.exp).restrict (Ioo 0 1)).restrict
        (Ioo (1 / 2) 1) = ((cL.levy.restrict (Iio 0)).map Real.exp).restrict
          (Ioo (1 / 2) 1) at hupper
      rw [Measure.restrict_restrict_of_subset (show Ioo (1 / 2 : ℝ) 1 ⊆ Ioo 0 1 from
        fun _ hx => ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hx.1, hx.2⟩),
        Measure.restrict_map Real.measurable_exp measurableSet_Ioo,
        Measure.restrict_map Real.measurable_exp measurableSet_Ioo, exp_preimage_ratio_upper,
        Measure.restrict_restrict_of_subset (show Ioo (-Real.log 2) 0 ⊆ Iio 0 from
          fun _ hx => hx.2)] at hupper
      exact exp_map_injective hupper
    have hpos : (c.expTiltedLevy w).restrict (Ici 0) = cL.levy.restrict (Ici 0) := by
      rw [hbase, baseLevy, Measure.restrict_add,
        Measure.restrict_eq_zero.mpr (imageLevy_apply_eq_zero_of_subset_Ici measurableSet_Ici Subset.rfl),
        add_zero]
    have hpart : Ioo (-Real.log 2) 0 ∪ Ici 0 = Ioi (-Real.log 2) := by
      ext y
      simp only [mem_union, mem_Ioo, mem_Ici, mem_Ioi]
      constructor
      · rintro (hy | hy)
        · exact hy.1
        · exact boundary_neg.trans_le hy
      · intro hy
        exact (lt_or_ge y 0).imp (fun h => ⟨hy, h⟩) id
    have hdis : Disjoint (Ioo (-Real.log 2) 0) (Ici 0) :=
      Set.disjoint_left.mpr fun _ hy hz => not_lt_of_ge hz hy.2
    rw [← hpart, Measure.restrict_union hdis measurableSet_Ici,
      Measure.restrict_union hdis measurableSet_Ici, hneg, hpos]
  · have hm0 : {(1 / 2 : ℝ)} ⊆ Ioo 0 1 := by intro x hx; rw [mem_singleton_iff.mp hx]; norm_num
    change (((c.expTiltedLevy w).map Real.exp).restrict (Ioo 0 1)) {(1 / 2 : ℝ)} / 2 =
      ((cL.levy.restrict (Iio 0)).map Real.exp) {(1 / 2 : ℝ)} at hmid
    rw [Measure.restrict_apply (measurableSet_singleton _), inter_eq_left.mpr hm0,
      Measure.map_apply Real.measurable_exp (measurableSet_singleton _),
      Measure.map_apply Real.measurable_exp (measurableSet_singleton _),
      exp_preimage_ratio_mid, Measure.restrict_apply (measurableSet_singleton _),
      inter_eq_left.mpr (singleton_subset_iff.mpr (show -Real.log 2 ∈ Iio (0 : ℝ) from boundary_neg))] at hmid
    exact hmid.symm

private lemma measure_eq_of_largest_data {μ ν : Measure ℝ} {a : ℝ}
    (hμ : μ (Iio a) = 0) (hν : ν (Iio a) = 0) (hatom : μ {a} = ν {a})
    (hrest : μ.restrict (Ioi a) = ν.restrict (Ioi a)) : μ = ν := by
  have hdis : Disjoint (Ioi a) {a} := Set.disjoint_left.mpr fun x hx hx' =>
    (ne_of_gt hx) (mem_singleton_iff.mp hx')
  have hunion : Ioi a ∪ {a} = (Iio a)ᶜ := by
    ext x
    simp [le_iff_lt_or_eq, or_comm]
  have hdecomp (ρ : Measure ℝ) (hρ : ρ (Iio a) = 0) :
      ρ = ρ.restrict (Ioi a) + ρ {a} • Measure.dirac a := by
    rw [← Measure.restrict_singleton, ← Measure.restrict_union hdis (measurableSet_singleton a),
      hunion]
    symm
    apply Measure.restrict_eq_self_of_ae_mem
    apply mem_ae_iff.mpr
    change ρ ((Iio a)ᶜ)ᶜ = 0
    rwa [compl_compl]
  rw [hdecomp μ hμ, hdecomp ν hν, hatom, hrest]

/-- At each shift the locally largest representation is unique. -/
lemma rep_unique {c c₁ c₂ : Characteristics} {w r : ℝ} (hw : 0 ≤ w) (hr : 0 < r)
    (hm : ∫⁻ y in Ioi 1, ENNReal.ofReal (Real.exp (r * y)) ∂c.levy < ⊤)
    (h₁ : c.IsLocallyLargestRep w c₁) (h₂ : c.IsLocallyLargestRep w c₂) : c₁ = c₂ := by
  obtain ⟨hσ₁, hlevy₁, hd₁⟩ := data_of_rep hw hr hm h₁
  obtain ⟨hσ₂, hlevy₂, hd₂⟩ := data_of_rep hw hr hm h₂
  obtain ⟨_, hr₁, ha₁⟩ := symmetry_and_measure_of_tilted h₁.1 hlevy₁
  obtain ⟨_, hr₂, ha₂⟩ := symmetry_and_measure_of_tilted h₂.1 hlevy₂
  have hσ := hσ₁.symm.trans hσ₂
  have hlevy := measure_eq_of_largest_data h₁.1 h₂.1 (ha₁.trans ha₂.symm) (hr₁.trans hr₂.symm)
  have hd : c₁.drift = c₂.drift := by
    have hd := hd₁.symm.trans hd₂
    unfold shiftedDrift cutoffDrift compensationDrift at hd
    rw [hlevy, hσ] at hd
    linarith
  have hκ : c₁.kappa w = c₂.kappa w := by
    have h := (h₁.2 0 le_rfl).trans (h₂.2 0 le_rfl).symm
    simpa only [add_zero] using h
  have hk : c₁.killing = c₂.killing := by
    have hfin : c₁.kappa w ≠ ⊤ := by
      have h := h₁.2 0 le_rfl
      rw [add_zero, psi_zero] at h
      rw [h, ← EReal.coe_neg]
      exact EReal.coe_ne_top _
    have hfin' : c₂.kappa w ≠ ⊤ := hκ ▸ hfin
    have h := congrArg EReal.toReal hκ
    rw [kappa_toReal c₁ w (largeMoment_ne_top_of_kappa_ne_top hfin)
      (negativeMoment_ne_top_of_kappa_ne_top hfin),
      kappa_toReal c₂ w (largeMoment_ne_top_of_kappa_ne_top hfin')
      (negativeMoment_ne_top_of_kappa_ne_top hfin'), hσ, hd, hlevy] at h
    have hl : largeMoment c₁ w = largeMoment c₂ w := by simp only [largeMoment, hlevy]
    have hn : negativeMoment c₁ w = negativeMoment c₂ w := by simp only [negativeMoment, hlevy]
    rw [hl, hn] at h
    exact NNReal.eq (by linarith)
  cases c₁
  cases c₂
  simp_all

/-- The locally largest jump measure reconstructed from the inverse tilt in log coordinates. -/
noncomputable def largestLogMeasure (ν : Measure ℝ) : Measure ℝ :=
  ν.restrict (Ioi (-Real.log 2)) + (ν {-Real.log 2} / 2) • Measure.dirac (-Real.log 2)

lemma largestLogMeasure_below (ν : Measure ℝ) :
    largestLogMeasure ν (Iio (-Real.log 2)) = 0 := by
  rw [largestLogMeasure, Measure.add_apply, Measure.restrict_apply measurableSet_Iio,
    Iio_inter_Ioi, Ioo_self, measure_empty]
  simp [Measure.dirac_apply' _ measurableSet_Iio]

lemma largestLogMeasure_nonneg (ν : Measure ℝ) :
    (largestLogMeasure ν).restrict (Ici 0) = ν.restrict (Ici 0) := by
  classical
  have hn : -Real.log 2 ∉ Ici (0 : ℝ) := not_le_of_gt boundary_neg
  rw [largestLogMeasure, Measure.restrict_add,
    Measure.restrict_restrict_of_subset (show Ici 0 ⊆ Ioi (-Real.log 2) from
      fun _ hy => boundary_neg.trans_le hy), Measure.restrict_smul, restrict_dirac,
    ite_eq_right hn, smul_zero, add_zero]

private lemma largestLogMeasure_neg_map (ν : Measure ℝ) :
    ((largestLogMeasure ν).restrict (Iio 0)).map Real.exp =
      largestRatioMeasure ((ν.map Real.exp).restrict (Ioo 0 1)) := by
  classical
  rw [largestLogMeasure, Measure.restrict_add, Measure.restrict_smul,
    restrict_dirac, ite_eq_left (show -Real.log 2 ∈ Iio (0 : ℝ) from boundary_neg),
    Measure.map_add _ _ Real.measurable_exp, Measure.map_smul _ Real.measurable_exp.aemeasurable,
    Measure.map_dirac' Real.measurable_exp, exp_boundary, largestRatioMeasure,
    Measure.restrict_restrict_of_subset (show Ioo (1 / 2 : ℝ) 1 ⊆ Ioo 0 1 from
      fun _ hx => ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hx.1, hx.2⟩),
    Measure.restrict_map Real.measurable_exp measurableSet_Ioo, exp_preimage_ratio_upper]
  have hset : Iio (0 : ℝ) ∩ Ioi (-Real.log 2) = Ioo (-Real.log 2) 0 := by
    ext x
    simp [and_comm]
  have hmid : {(1 / 2 : ℝ)} ⊆ Ioo 0 1 := by intro x hx; rw [mem_singleton_iff.mp hx]; norm_num
  rw [Measure.restrict_restrict measurableSet_Iio, hset,
    Measure.restrict_apply (measurableSet_singleton _), inter_eq_left.mpr hmid,
    Measure.map_apply Real.measurable_exp (measurableSet_singleton _), exp_preimage_ratio_mid]

lemma largestLogMeasure_symmetrize {ν : Measure ℝ}
    (hs : ((ν.map Real.exp).restrict (Ioo 0 1)) =
      (((ν.map Real.exp).restrict (Ioo 0 1)).map reflectRatio)) :
    largestLogMeasure ν + ((largestLogMeasure ν).restrict (Iio 0)).map jumpMap = ν := by
  let μ := largestLogMeasure ν
  let ρ := ((μ.restrict (Iio 0)).map jumpMap)
  have hn : (μ + ρ).restrict (Iio 0) = ν.restrict (Iio 0) := by
    apply exp_map_injective
    rw [Measure.restrict_add, show ρ.restrict (Iio 0) = ρ from restrict_neg_jumpMap μ,
      Measure.map_add _ _ Real.measurable_exp, show ρ.map Real.exp = _ from exp_map_jumpMap μ,
      show (μ.restrict (Iio 0)).map Real.exp = _ from largestLogMeasure_neg_map ν,
      ← exp_preimage_neg, ← Measure.restrict_map Real.measurable_exp measurableSet_Ioo]
    exact (largestRatioMeasure_symmetrize (Measure.restrict_restrict measurableSet_Ioo |>.trans
      (by rw [inter_self])) hs).symm
  have hpos : (μ + ρ).restrict (Ici 0) = ν.restrict (Ici 0) := by
    have hr : ρ.restrict (Ici 0) = 0 := by
      rw [← show ρ.restrict (Iio 0) = ρ from restrict_neg_jumpMap μ,
        Measure.restrict_restrict measurableSet_Ici,
        ← compl_Iio, compl_inter_self, Measure.restrict_empty]
    rw [Measure.restrict_add, hr, add_zero]
    exact largestLogMeasure_nonneg ν
  rw [← Measure.restrict_add_restrict_compl (μ := μ + ρ) measurableSet_Iio,
    compl_Iio, hn, hpos, ← compl_Iio, Measure.restrict_add_restrict_compl measurableSet_Iio]

end GrowthFragmentationMartingales.T51
