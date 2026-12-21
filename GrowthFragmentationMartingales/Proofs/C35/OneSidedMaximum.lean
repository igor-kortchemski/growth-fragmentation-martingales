/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C35.ClockMoment
public import BGW.StableTrees.SupremumLocalTime

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N22

open N5 N13 BGW.Skorokhod BGW.StableTrees

/-- A one-sided Ottaviani bound on a finite grid. The terminal increment after the
first crossing is safe with probability at least one half. -/
theorem measure_grid_crossing_le {Q : Measure ZeroDriver} {d : Characteristics}
    (h : IsDriver d (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    (γ : ℝ) (s : ℝ≥0) (S : Finset ℝ≥0) (hS : ∀ t ∈ S, t ≤ s)
    (u R : ℝ) (hsafe : ∀ t ≤ s, (1 / 2 : ℝ≥0∞) ≤
      Q {f | -R ≤ γ * f.1.1 t}) :
    Q {f | ∃ t ∈ S, u < γ * f.1.1 t} ≤ 2 * Q {f | u - R < γ * f.1.1 s} := by
  classical
  let _ := h.isProbabilityMeasure
  let A (t : ℝ≥0) : Set DLoc := {f | u < γ * f.1 t} ∩
    ⋂ j ∈ S.filter (· < t), {f | γ * f.1 j ≤ u}
  let P (t : ℝ≥0) (f : ZeroDriver) := driverPrefix t f.1
  let E (t : ℝ≥0) : Set ZeroDriver := P t ⁻¹' A t
  let B (t : ℝ≥0) : Set ZeroDriver := {f | -R ≤ γ * f.1.1 (s - t)}
  let F (t : ℝ≥0) : Set ZeroDriver := E t ∩ motherShift t ⁻¹' B t
  have hmA (t : ℝ≥0) : MeasurableSet (A t) := by
    refine (measurableSet_lt measurable_const ((DLoc.measurable_eval t).const_mul γ)).inter ?_
    exact MeasurableSet.biInter (S.filter (· < t)).finite_toSet.countable
      (fun j _ => measurableSet_le ((DLoc.measurable_eval j).const_mul γ) measurable_const)
  have hmP (t : ℝ≥0) : Measurable (P t) :=
    (measurable_driverPrefix t).comp measurable_subtype_coe
  have hmU (t : ℝ≥0) : Measurable (motherShift t) :=
    measurable_motherShift.comp (measurable_const.prodMk measurable_id)
  have hmB (t : ℝ≥0) : MeasurableSet (B t) :=
    measurableSet_le measurable_const ((h.measurable (s - t)).const_mul γ)
  have hmE (t : ℝ≥0) : MeasurableSet (E t) := (hmA t).preimage (hmP t)
  have hmF (t : ℝ≥0) : MeasurableSet (F t) := (hmE t).inter ((hmB t).preimage (hmU t))
  have hE (t : ℝ≥0) (f : ZeroDriver) :
      f ∈ E t ↔ u < γ * f.1.1 t ∧ ∀ j ∈ S, j < t → γ * f.1.1 j ≤ u := by
    change P t f ∈ A t ↔ _
    simp only [A, mem_inter_iff, mem_ofPred_eq, mem_iInter, Finset.mem_filter]
    change (u < γ * f.1.1 (min t t) ∧ _) ↔ _
    rw [min_self]
    apply and_congr_right
    intro _
    constructor
    · intro H j hj hjt
      have hh := H j ⟨hj, hjt⟩
      change γ * f.1.1 (min j t) ≤ u at hh
      simpa only [min_eq_left hjt.le] using hh
    · intro H j hj
      change γ * f.1.1 (min j t) ≤ u
      rw [min_eq_left hj.2.le]
      exact H j hj.1 hj.2
  have hdisj : PairwiseDisjoint (↑S : Set ℝ≥0) E := by
    intro t ht v hv hne
    refine Set.disjoint_left.mpr fun f hf hg => ?_
    have htE := (hE t f).mp hf
    have hvE := (hE v f).mp hg
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact htE.1.not_ge (hvE.2 t ht hlt)
    · exact hvE.1.not_ge (htE.2 v hv hgt)
  have hdisjF : PairwiseDisjoint (↑S : Set ℝ≥0) F :=
    fun t ht v hv hne => (hdisj ht hv hne).mono inter_subset_left inter_subset_left
  have hfirst : {f | ∃ t ∈ S, u < γ * f.1.1 t} = ⋃ t ∈ S, E t := by
    ext f
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨t, ht, ht'⟩
      let T := S.filter fun j => u < γ * f.1.1 j
      have hT : T.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨ht, ht'⟩⟩
      have hmin := Finset.mem_filter.mp (Finset.min'_mem T hT)
      refine ⟨T.min' hT, hmin.1, (hE _ _).mpr ⟨hmin.2, ?_⟩⟩
      intro j hj hjt
      apply le_of_not_gt
      intro hj'
      exact hjt.not_ge (Finset.min'_le T j (Finset.mem_filter.mpr ⟨hj, hj'⟩))
    · rintro ⟨t, ht, ht'⟩
      exact ⟨t, ht, ((hE t f).mp ht').1⟩
  have hprod (t : ℝ≥0) : Q (F t) = Q (E t) * Q (B t) := by
    have H := congrArg (fun μ : Measure (DLoc × ZeroDriver) => μ (A t ×ˢ B t))
      (map_motherPrefix_shift h t)
    rw [Measure.map_apply ((hmP t).prodMk (hmU t)) ((hmA t).prod (hmB t)),
      Measure.prod_prod, Measure.map_apply (hmP t) (hmA t)] at H
    exact H
  have hsub : (⋃ t ∈ S, F t) ⊆ {f | u - R < γ * f.1.1 s} := by
    intro f hf
    simp only [mem_iUnion] at hf
    obtain ⟨t, ht, hft, hfs⟩ := hf
    have he := ((hE t f).mp hft).1
    change -R ≤ γ * (f.1.1 (t + (s - t)) - f.1.1 t) at hfs
    rw [add_tsub_cancel_of_le (hS t ht)] at hfs
    change u - R < γ * f.1.1 s
    linarith [mul_sub γ (f.1.1 s) (f.1.1 t)]
  have hhalf : (1 / 2 : ℝ≥0∞) * Q (⋃ t ∈ S, E t) ≤ Q {f | u - R < γ * f.1.1 s} := by
    calc
      _ = ∑ t ∈ S, (1 / 2 : ℝ≥0∞) * Q (E t) := by
        rw [measure_biUnion_finset hdisj (fun t _ => hmE t), Finset.mul_sum]
      _ ≤ ∑ t ∈ S, Q (F t) := Finset.sum_le_sum fun t _ => by
        rw [hprod, mul_comm (1 / 2 : ℝ≥0∞)]
        exact mul_le_mul_right (hsafe _ tsub_le_self) _
      _ = Q (⋃ t ∈ S, F t) := (measure_biUnion_finset hdisjF (fun t _ => hmF t)).symm
      _ ≤ _ := measure_mono hsub
  rw [hfirst, mul_comm, ← ENNReal.div_le_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  simpa only [div_eq_mul_inv, one_mul, mul_comm] using hhalf

/-- Multiply the values of a càdlàg path by a constant. -/
@[expose] def scaledDriverPath (γ : ℝ) (f : ZeroDriver) : DLoc :=
  ⟨fun t => γ * f.1.1 t, IsCadlag.continuous_comp f.1.2 (continuous_const.mul continuous_id)⟩

@[simp] theorem scaledDriverPath_apply (γ : ℝ) (f : ZeroDriver) (t : ℝ≥0) :
    (scaledDriverPath γ f).1 t = γ * f.1.1 t := rfl

theorem measurable_scaledDriverPath (γ : ℝ) : Measurable (scaledDriverPath γ) := by
  apply Measurable.of_comap_le
  change MeasurableSpace.comap _ (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup, iSup_le_iff]
  intro t
  rw [MeasurableSpace.comap_comp]
  exact ((DLoc.measurable_eval t).comp measurable_subtype_coe |>.const_mul γ).comap_le

/-- The maximum over the whole interval satisfies the same one-sided bound. Right
continuity detects strict crossings at rational times and at the terminal time. -/
theorem measure_supRunning_crossing_le {Q : Measure ZeroDriver} {d : Characteristics}
    (h : IsDriver d (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    (γ : ℝ) (s : ℝ≥0) (u R : ℝ) (hsafe : ∀ t ≤ s, (1 / 2 : ℝ≥0∞) ≤
      Q {f | -R ≤ γ * f.1.1 t}) :
    Q {f | u < supRunning (scaledDriverPath γ f) s} ≤ 2 * Q {f | u - R < γ * f.1.1 s} := by
  classical
  let t (j : Option ℚ) : ℝ≥0 := j.elim s (fun q => min s (Real.toNNReal q))
  let E (T : Finset (Option ℚ)) : Set ZeroDriver := {f | ∃ j ∈ T, u < γ * f.1.1 (t j)}
  have ht (j : Option ℚ) : t j ≤ s := by cases j <;> simp [t]
  have hdir : Directed (· ⊆ ·) E := by
    intro T U
    refine ⟨T ∪ U, ?_, ?_⟩
    · rintro f ⟨j, hj, hval⟩
      exact ⟨j, Finset.mem_union.mpr (Or.inl hj), hval⟩
    · rintro f ⟨j, hj, hval⟩
      exact ⟨j, Finset.mem_union.mpr (Or.inr hj), hval⟩
  have he : {f | u < supRunning (scaledDriverPath γ f) s} = ⋃ T, E T := by
    ext f
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hf
      rcases (lt_supRunning_iff u (scaledDriverPath γ f) s).mp hf with hbefore | hend
      · obtain ⟨q, hq0, hqs, hval⟩ :=
          (DLoc.strictPassageAbove_lt_iff u (scaledDriverPath γ f) s).mp hbefore
        have hq0' : 0 ≤ (q : ℝ) := by exact_mod_cast hq0
        have hqt : Real.toNNReal q ≤ s :=
          NNReal.coe_le_coe.mp (by simpa only [Real.coe_toNNReal _ hq0'] using hqs.le)
        refine ⟨{some q}, some q, Finset.mem_singleton_self _, ?_⟩
        change u < γ * f.1.1 (Real.toNNReal q) at hval
        simpa only [t, Option.elim_some, min_eq_right hqt] using hval
      · exact ⟨{none}, none, Finset.mem_singleton_self _, hend⟩
    · rintro ⟨T, j, _, hval⟩
      exact hval.trans_le (eval_le_supRunning (scaledDriverPath γ f) (ht j))
  rw [he, hdir.measure_iUnion]
  apply iSup_le
  intro T
  have he' : E T = {f | ∃ v ∈ T.image t, u < γ * f.1.1 v} := by
    ext f
    simp [E, Finset.mem_image]
  rw [he']
  exact measure_grid_crossing_le h γ s (T.image t)
    (fun v hv => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact ht j) u R hsafe

/-- Layer cake gives the exponential moment of the maximum from the one-sided tail bound. -/
theorem lintegral_expWeight_supRunning_le {Q : Measure ZeroDriver} {d : Characteristics}
    (h : IsDriver d (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    (γ : ℝ) (s : ℝ≥0) (R : ℝ) (hsafe : ∀ t ≤ s, (1 / 2 : ℝ≥0∞) ≤
      Q {f | -R ≤ γ * f.1.1 t}) :
    (∫⁻ f, expWeight (supRunning (scaledDriverPath γ f) s) ∂Q) ≤
      (2 * expWeight R) * ∫⁻ f, expWeight (γ * f.1.1 s) ∂Q := by
  let _ := h.isProbabilityMeasure
  let U (f : ZeroDriver) := Real.exp (supRunning (scaledDriverPath γ f) s)
  let V (f : ZeroDriver) := Real.exp (R + γ * f.1.1 s)
  have hU : Measurable U := ((measurable_supRunning s).comp (measurable_scaledDriverPath γ)).exp
  have hV : Measurable V := (measurable_const.add ((h.measurable s).const_mul γ)).exp
  have htail (v : ℝ) (hv : 0 < v) : Q {f | v < U f} ≤ 2 * Q {f | v < V f} := by
    have hu : {f | v < U f} = {f | Real.log v < supRunning (scaledDriverPath γ f) s} := by
      ext f
      simp only [U, mem_ofPred_eq]
      rw [← Real.exp_log hv, Real.exp_lt_exp]
      simp only [Real.log_exp]
    have hv' : {f | v < V f} = {f | Real.log v - R < γ * f.1.1 s} := by
      ext f
      simp only [V, mem_ofPred_eq, sub_lt_iff_lt_add, add_comm _ R]
      exact (Real.log_lt_iff_lt_exp hv).symm
    rw [hu, hv']
    exact measure_supRunning_crossing_le h γ s (Real.log v) R hsafe
  have he : (∫⁻ f, ENNReal.ofReal (V f) ∂Q) =
      expWeight R * ∫⁻ f, expWeight (γ * f.1.1 s) ∂Q := by
    have hV' (f : ZeroDriver) : ENNReal.ofReal (V f) =
        expWeight R * expWeight (γ * f.1.1 s) := by
      unfold V expWeight
      rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    simp_rw [hV']
    exact lintegral_const_mul _ ((h.measurable s).const_mul γ).exp.ennreal_ofReal
  change (∫⁻ f, ENNReal.ofReal (U f) ∂Q) ≤ _
  rw [mul_assoc, ← he,
    lintegral_eq_lintegral_meas_lt Q (ae_of_all _ fun _ => Real.exp_nonneg _) hU.aemeasurable,
    lintegral_eq_lintegral_meas_lt Q (ae_of_all _ fun _ => Real.exp_nonneg _) hV.aemeasurable]
  have hm : Measurable (fun v : ℝ => Q {f | v < V f}) :=
    (show Antitone (fun v : ℝ => Q {f | v < V f}) from
      fun _ _ hab => measure_mono fun _ hf => hab.trans_lt hf).measurable
  rw [← lintegral_const_mul _ hm]
  exact setLIntegral_mono' measurableSet_Ioi htail

end GrowthFragmentationMartingales.N22
