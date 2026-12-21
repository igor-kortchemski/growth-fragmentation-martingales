/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.VolumeMatch

/-!
Project the common mixtures to the root to start the depth induction
without a convergence hypothesis on either child.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68P

open T68R N6

private theorem restartRoot_measure (θ : ℝ) (D : ℕ) (Q : ProbabilityMeasure (RestartPathPair D))
    (P : StoppedRestartParent) (X : DepthPath (D + 1)) (A : Prop) [Decidable A]
    {S : Set (CadlagPath ℝ)} (hS : MeasurableSet S) :
    (Q.map (fun z : RestartPathPair D =>
      if A then joinedRestartPath θ D (P, z.1, z.2) else X) : Measure _) (rootCoordinatePath D ⁻¹' S) =
      (diracProba (if A then P.2.2.2 else rootCoordinatePath D X) : Measure _) S := by
  let F (z : RestartPathPair D) := if A then joinedRestartPath θ D (P, z.1, z.2) else X
  have hF : Measurable F :=
    ((measurable_joinedRestartPath θ D).comp
      (show Measurable (fun z : RestartPathPair D => (P, z)) from measurable_const.prodMk measurable_id)).ite
      (by by_cases h : A <;> simp [h])
      measurable_const
  have hpre : MeasurableSet (rootCoordinatePath D ⁻¹' S) := (continuous_rootCoordinatePath D).measurable hS
  have he (z : RestartPathPair D) :
      rootCoordinatePath D (F z) = if A then P.2.2.2 else rootCoordinatePath D X := by
    by_cases h : A
    · simp only [F, h, ite_true, rootCoordinatePath_joinedRestartPath]
    · simp only [F, h, ite_false]
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hF hpre]
  change (Q : Measure _) {z | rootCoordinatePath D (F z) ∈ S} = Measure.dirac _ S
  simp_rw [he]
  by_cases h : (if A then P.2.2.2 else rootCoordinatePath D X) ∈ S
  · rw [show {z : RestartPathPair D | (if A then P.2.2.2 else rootCoordinatePath D X) ∈ S} = univ by ext; simp [h],
      measure_univ, Measure.dirac_apply' _ hS]
    simp [h]
  · rw [show {z : RestartPathPair D | (if A then P.2.2.2 else rootCoordinatePath D X) ∈ S} = ∅ by ext; simp [h],
      measure_empty, Measure.dirac_apply' _ hS]
    simp [h]

set_option maxHeartbeats 600000 in
theorem VolumeRestartMatch.tendsto_root
    {W : Type*} [MeasurableSpace W] {ρ : Measure W}
    {q : ℕ → NNReal} {c γ θ b : ℝ} {hq : IsWeightClass q c γ θ}
    {D : ℕ} {ℓ K : ℕ → ℕ} {v : ℝ≥0}
    {M N : Measure DrivingArray} [IsProbabilityMeasure M] [IsProbabilityMeasure N] {S : Set ℝ}
    (C : VolumeRestartMatch ρ hq D ℓ K b v M N S) :
    Tendsto (fun n => (pointedFillingPathLaw hq (D + 1) (ℓ n) (K n)).map (rootCoordinatePath D)) atTop
      (𝓝 ((cellFillingPathLaw θ v (D + 1) N b).map (rootCoordinatePath D))) := by
  let X (n : ℕ) (w : W) :=
    if w ∈ C.active n then (C.parent n w).2.2.2 else rootCoordinatePath D (C.fallback n w)
  let Y (w : W) := if (C.limitParent w).1 = true then (C.limitParent w).2.2.2
    else rootCoordinatePath D (C.limitFallback w)
  let _ : PseudoMetricSpace (CadlagPath ℝ) := TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
  have hX (n : ℕ) : Measurable (X n) := (C.measurable_parent n).snd.snd.snd.ite
    (C.measurable_active n) ((continuous_rootCoordinatePath D).measurable.comp (C.measurable_fallback n))
  refine tendsto_weighted_restart_mixture_of_le ρ C.weight C.limitWeight
    (fun n w _ => diracProba (X n w)) (fun w _ => diracProba (Y w)) C.aemeasurable_weight
    (fun n _ => Measure.measurable_dirac.comp (hX n))
    C.lower_weight (fun _ => ?_) (fun n T hT => ?_) (fun T hT => ?_)
  · filter_upwards [C.active_match, C.inactive_match] with w hw ha
    apply continuous_diracProba.continuousAt.tendsto.comp
    by_cases h : (C.limitParent w).1 = true
    · obtain ⟨hgate, hlim, _⟩ := hw h
      rw [show Y w = (C.limitParent w).2.2.2 from ite_eq_left h]
      have hπ : Continuous (fun x : StoppedRestartParent => x.2.2.2) := continuous_snd.snd.snd
      exact (hπ.continuousAt.tendsto.comp hlim).congr' (hgate.mono fun _ hn => (ite_eq_left hn).symm)
    · have h' : (C.limitParent w).1 = false := Bool.eq_false_of_not_eq_true h
      obtain ⟨hgate, hlim⟩ := ha h'
      rw [show Y w = rootCoordinatePath D (C.limitFallback w) from ite_eq_right h]
      exact ((continuous_rootCoordinatePath D).continuousAt.tendsto.comp hlim).congr'
        (hgate.mono fun _ hn => (ite_eq_right hn).symm)
  · rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (continuous_rootCoordinatePath D).measurable hT,
      C.map_test n _ ((continuous_rootCoordinatePath D).measurable hT)]
    apply le_of_eq
    refine Finset.sum_congr rfl fun i _ => lintegral_congr fun w => ?_
    exact congrArg (C.weight n w i * ·) (restartRoot_measure θ D _ _ _ _ hT).symm
  · rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (continuous_rootCoordinatePath D).measurable hT,
      C.cell_test _ ((continuous_rootCoordinatePath D).measurable hT)]
    refine Finset.sum_congr rfl fun i _ => lintegral_congr fun w => ?_
    exact congrArg (C.limitWeight w i * ·) (restartRoot_measure θ D _ _ _ _ hT)

private def depthZeroPath (f : CadlagPath ℝ) : DepthPath 0 :=
  ⟨fun t _ => f t, f.isCadlag.continuous_comp (continuous_pi fun _ => continuous_id)⟩

private theorem continuous_depthZeroPath : Continuous depthZeroPath := by
  apply continuous_iff_seqContinuous.mpr
  intro u f h
  apply CadlagPath.tendsto_nhds_iff_j1Tendsto.mpr
  have hc : Continuous (fun x : ℝ => fun _ : cutoffAddresses 0 => x) :=
    continuous_pi fun _ => continuous_id
  exact (CadlagPath.tendsto_nhds_iff_j1Tendsto.mp h).comp_continuous f.isCadlag hc

private theorem depthZeroPath_sampledFillingPath (θ : ℝ) (p K : ℕ) (m : BMap) :
    depthZeroPath (rootCoordinatePath 0 (sampledFillingPath θ 1 p K m)) =
      sampledFillingPath θ 0 p K m := by
  ext t i
  have ha : i.val = [] := cutoffAddresses_zero_eq_nil i
  simp only [depthZeroPath, CadlagPath.coe_mk, rootCoordinatePath_apply, sampledFillingPath, sampledMarkedPath]
  change (finiteRetainedMarkedReadout p K m).1 _ ((cutoffAddresses_succ_equiv 0).symm none).val =
    (finiteRetainedMarkedReadout p K m).1 _ i.val
  rw [ha, cutoffAddresses_succ_equiv_symm_none_val]

private theorem depthZeroPath_movingUnitTreePath (θ : ℝ) (v : ℝ≥0) (z : DrivingArray × ℝ) :
    depthZeroPath (rootCoordinatePath 0 (movingUnitTreePath (1 - θ) v 1 z)) =
      movingUnitTreePath (1 - θ) v 0 z := by
  by_cases hz : RawUnitGood (1 - θ) z.2 z.1
  · simp only [movingUnitTreePath, dite_eq_left hz]
    ext t i
    simp only [depthZeroPath, CadlagPath.coe_mk, rootCoordinatePath_apply, regularUnitTreePath]
    change cellBinaryReadout (1 - θ) 1 z.2 _ _ (v * t) ((cutoffAddresses_succ_equiv 0).symm none).val =
      cellBinaryReadout (1 - θ) 1 z.2 _ _ (v * t) i.val
    rw [cutoffAddresses_zero_eq_nil i, cutoffAddresses_succ_equiv_symm_none_val]
  · simp only [movingUnitTreePath, dite_eq_right hz]
    ext t i
    simp only [depthZeroPath, CadlagPath.coe_mk, rootCoordinatePath_apply, Pi.zero_apply]

/-- At depth zero the common mixture tests only the parent path. -/
theorem VolumeRestartMatch.tendsto_depthZero
    {W : Type*} [MeasurableSpace W] {ρ : Measure W}
    {q : ℕ → NNReal} {c γ θ b : ℝ} {hq : IsWeightClass q c γ θ}
    {ℓ K : ℕ → ℕ} (hℓ : ∀ n, 0 < ℓ n) {v : ℝ≥0}
    {M N : Measure DrivingArray} [IsProbabilityMeasure M] [IsProbabilityMeasure N] {S : Set ℝ}
    (C : VolumeRestartMatch ρ hq 0 ℓ K b v M N S) :
    Tendsto (fun n => pointedFillingPathLaw hq 0 (ℓ n) (K n)) atTop
      (𝓝 (cellFillingPathLaw θ v 0 N b)) := by
  have H := (ProbabilityMeasure.continuous_map continuous_depthZeroPath).continuousAt.tendsto.comp C.tendsto_root
  have hlim : ((cellFillingPathLaw θ v 1 N b).map (rootCoordinatePath 0)).map depthZeroPath =
      cellFillingPathLaw θ v 0 N b := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      toMeasure_cellFillingPathLaw, toMeasure_cellFillingPathLaw]
    have hm : Measurable (fun A => movingUnitTreePath (1 - θ) v 1 (A, b)) :=
      (measurable_movingUnitTreePath _ v _).comp (measurable_id.prodMk measurable_const)
    rw [Measure.map_map (continuous_rootCoordinatePath 0).measurable hm,
      Measure.map_map continuous_depthZeroPath.measurable ((continuous_rootCoordinatePath 0).measurable.comp hm)]
    exact Measure.map_congr (ae_of_all _ fun A => depthZeroPath_movingUnitTreePath θ v (A, b))
  rw [hlim] at H
  refine H.congr' (Eventually.of_forall fun n => ?_)
  apply ProbabilityMeasure.toMeasure_injective
  have hm (d : ℕ) := map_fillingMapLaw_sampledFillingPath hq d (ℓ n) (K n) (hℓ n) true
  change ((pointedFillingPathLaw hq 1 (ℓ n) (K n)).map (rootCoordinatePath 0) |>.map depthZeroPath :
    ProbabilityMeasure (DepthPath 0)).toMeasure = _
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
  simp only [ite_true] at hm
  rw [← hm 1, ← hm 0, Measure.map_map (continuous_rootCoordinatePath 0).measurable
    (measurable_sampledFillingPath ..), Measure.map_map continuous_depthZeroPath.measurable
    ((continuous_rootCoordinatePath 0).measurable.comp (measurable_sampledFillingPath ..))]
  exact Measure.map_congr (ae_of_all _ (depthZeroPath_sampledFillingPath θ (ℓ n) (K n)))

end GrowthFragmentationMartingales.T68P
