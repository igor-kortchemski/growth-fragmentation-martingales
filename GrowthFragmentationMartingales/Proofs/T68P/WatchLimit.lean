/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.Projection
public import GrowthFragmentationMartingales.Proofs.T68P.ProjectedLimit
public import GrowthFragmentationMartingales.Proofs.T68W.InfiniteMapCarrier
public import GrowthFragmentationMartingales.Proofs.T68.PointedCylinder
public import GrowthFragmentationMartingales.Proofs.S42.EntranceTransfer
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitDriverLaw

/-!
Test the stopped watch using later and later projections of the pointed
density. The pathwise lower bound exhausts the full jump power. Its mean-one
identity makes the limiting weighted observation law a probability measure.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68P

open C67 T68I

private theorem mono_jumpPowerSum (f : Path) (p : ℝ) :
    Monotone (jumpPowerSum f p) := by
  intro s t hst
  unfold jumpPowerSum
  apply ENNReal.tsum_le_tsum
  intro u
  split_ifs with h h'
  · exact le_rfl
  · exact (h' ⟨h.1, h.2.1.trans hst, h.2.2⟩).elim
  · exact bot_le
  · exact le_rfl

private theorem iSup_jumpPowerSum_nat (f : Path) (p : ℝ) :
    (⨆ k : ℕ, jumpPowerSum f p (k : ℝ≥0∞)) = jumpPowerSum f p ⊤ := by
  classical
  refine le_antisymm (iSup_le fun k => mono_jumpPowerSum f p le_top) ?_
  unfold jumpPowerSum
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let k := ∑ u ∈ s, ⌈(u : ℝ)⌉₊
  refine le_iSup_of_le k ((Finset.sum_le_sum ?_).trans (ENNReal.sum_le_tsum s))
  intro u hu
  have hk : ⌈(u : ℝ)⌉₊ ≤ k := Finset.single_le_sum (f := fun t : ℝ≥0 => ⌈(t : ℝ)⌉₊) (fun _ _ => Nat.zero_le _) hu
  have h₁ : (u : ℝ) ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have he : (u : ℝ≥0∞) ≤ (k : ℝ≥0∞) := by exact_mod_cast h₁
  simp only [le_top, he, true_and, le_refl]

private theorem aemeasurable_jumpPowerSum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Path} (hX : AEPath μ X) (p : ℝ) (T : ℝ≥0∞) :
    AEMeasurable (fun w => jumpPowerSum (X w) p T) μ := by
  have H := ((N28.measurable_jumpPowerSum_dloc p T).comp
    Lemma17Node.dlocCadlagEquiv.symm.measurable).comp_aemeasurable hX.aemeasurable_ofFun
  refine H.congr ?_
  filter_upwards [hX.ofFun_ae_eq] with w hw
  exact congrArg (fun f => jumpPowerSum f p T) hw

theorem map_weighted_comp {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    [MeasurableSpace E] {μ : Measure Ω} {ν : Measure W} {f : Ω → W} (hf : MeasurePreserving f μ ν)
    {G : W → E} (hG : AEMeasurable G ν) {D : W → ℝ≥0∞} (hD : AEMeasurable D ν) :
    (μ.withDensity (D ∘ f)).map (G ∘ f) = (ν.withDensity D).map G := by
  have hGa : AEMeasurable G (ν.withDensity D) :=
    hG.mono_ac (withDensity_absolutelyContinuous _ _)
  have hGc := (hG.comp_quasiMeasurePreserving hf.quasiMeasurePreserving).mono_ac
    (withDensity_absolutelyContinuous μ (D ∘ f))
  ext S hS
  have hN := hG.nullMeasurableSet_preimage hS
  have hNc := (hG.comp_quasiMeasurePreserving hf.quasiMeasurePreserving).nullMeasurableSet_preimage hS
  rw [Measure.map_apply_of_aemeasurable hGc hS, Measure.map_apply_of_aemeasurable hGa hS,
    withDensity_apply₀ _ hNc, withDensity_apply₀ _ hN, ← lintegral_indicator₀ hNc,
    ← lintegral_indicator₀ hN, ← hf.map_eq]
  have hm : AEMeasurable ((G ⁻¹' S).indicator D) (μ.map f) :=
    hf.map_eq.symm ▸ hD.indicator₀ hN
  change (∫⁻ w, (G ⁻¹' S).indicator D (f w) ∂μ) =
    ∫⁻ w, (G ⁻¹' S).indicator D w ∂μ.map f
  exact (lintegral_map' hm hf.measurable.aemeasurable).symm

/-- Pointing a disk biases its stopped largest-only peeling watch by the
full lower-root jump power of the limiting ordinary watch. -/
theorem tendsto_pointed_stoppedDiskWatchLaw
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {X : Ω → Path}
    (hOrd : TendstoInLaw atTop (fun n => boltzmannLaw q (n + 1))
      (fun n => stoppedDiskPerimeter θ (n + 1)) ν X)
    (hmean : (∫⁻ w, jumpPowerSum (X w) (θ + 1 / 2) ⊤ ∂ν) = 1)
    {T : ℝ≥0} (hT : ∀ᵐ w ∂ν, ContinuousAt (X w) T) :
    ∃ (Q : ℕ → ProbabilityMeasure (CadlagPath ℝ)) (P : ProbabilityMeasure (CadlagPath ℝ)),
      (∀ n, (Q n : Measure _) = (pointedBoltzmannLaw q (n + 1)).map
        (fun m => CadlagPath.ofFun (stop T (stoppedDiskPerimeter θ (n + 1) m.map)))) ∧
      (P : Measure _) = (ν.withDensity (fun w => jumpPowerSum (X w) (θ + 1 / 2) ⊤)).map
        (fun w => CadlagPath.ofFun (stop T (X w))) ∧ Tendsto Q atTop (𝓝 P) := by
  classical
  let ℓ (n : ℕ) := n + 1
  let μ (n : ℕ) := boltzmannLaw q (ℓ n)
  let π (n : ℕ) := pointedBoltzmannLaw q (ℓ n)
  let (n : ℕ) : IsProbabilityMeasure (μ n) :=
    P64.isProbabilityMeasure_boltzmannLaw hq (Nat.succ_pos n)
  let (n : ℕ) : IsProbabilityMeasure (π n) :=
    (weightClassNondegenerate_proof q c γ θ hq (ℓ n) (Nat.succ_pos n)).2.2.2.2
  obtain ⟨A, hA, _, _⟩ := (diskLargestPolicy false).exists_algorithm_replay_all
  let N (s : ℝ≥0) (n : ℕ) := ⌊(ℓ n : ℝ) ^ θ * (s : ℝ)⌋₊
  choose G hG hGe using fun n => exists_measurable_stoppedDiskWatch A hA θ (ℓ n) T
  have hGm (n : ℕ) : Measurable (G n) := (hG n).mono (A.filtration.le _) le_rfl
  let Q (n : ℕ) := ProbabilityMeasure.map (⟨π n, inferInstance⟩ : ProbabilityMeasure PMap)
    (G n ∘ PMap.map)
  let W (w : Ω) := jumpPowerSum (X w) (θ + 1 / 2) ⊤
  let Z (w : Ω) := CadlagPath.ofFun (stop T (X w))
  let νW := ν.withDensity W
  let _ : IsProbabilityMeasure νW := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hmean
  let P := ProbabilityMeasure.map (⟨νW, inferInstance⟩ : ProbabilityMeasure Ω) Z
  refine ⟨Q, P, ?_, rfl, ?_⟩
  · intro n
    change (π n).map (G n ∘ PMap.map) = _
    apply Measure.map_congr
    filter_upwards [T68.ae_pointedBoltzmann_finiteDart q (ℓ n)] with m hm
    let _ := hm
    exact hGe n m.map
  obtain ⟨κ, _, hpr, m, hm, hJ⟩ := T68W.exists_bmap_input_coupling μ hOrd
  let Y (n : ℕ) := G n ∘ m n
  let U (k : ℕ) : ℝ≥0 := T + k + 1
  let D (k n : ℕ) := areaDensity q γ (ℓ n) A (N (U k) n) ∘ m n
  let V (k : ℕ) (w : unitInterval × Ω) := jumpPowerSum (X w.2) (θ + 1 / 2) (k : ℝ≥0∞)
  have hfin : ∀ᵐ w ∂κ, ∀ n, Finite (m n w).Dart :=
    ae_all_iff.mpr fun n => (hm n).quasiMeasurePreserving.ae (P64.ae_finiteDart_boltzmannLaw q (ℓ n))
  have hcad := hpr.quasiMeasurePreserving.ae hOrd.aePath_limit.2
  have hcadY (n : ℕ) (m : BMap) : IsCadlag (stoppedDiskPerimeter θ (ℓ n) m) :=
    K4Clocks.isCadlag_natFloorPath _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (fun i => (((diskLargestActive false m i).map List.length).getD 0 / 2 : ℕ) / (ℓ n : ℝ))
  have hYn (n : ℕ) : Measurable (Y n) := (hGm n).comp (hm n).measurable
  have hZ : AEMeasurable Z ν := (aePath_stop hOrd.aePath_limit T).aemeasurable_ofFun
  let _ : PseudoMetricSpace (CadlagPath ℝ) := TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
  refine tendsto_weightedLaw_of_projected_liminf (Y := Y) (X := Z ∘ Prod.snd) (D := D) (V := V)
    (fun n => (hYn n).aemeasurable) (hZ.comp_quasiMeasurePreserving hpr.quasiMeasurePreserving)
    (fun k n => ((measurable_areaDensity q γ (ℓ n) A (N (U k) n)).comp (hm n).measurable).aemeasurable)
    (fun k => (aemeasurable_jumpPowerSum hOrd.aePath_limit _ _).comp_quasiMeasurePreserving
      hpr.quasiMeasurePreserving)
    (Eventually.of_forall fun w i j hij => mono_jumpPowerSum (X w.2) _ (Nat.cast_le.mpr hij))
    ?_ ?_ ?_ ?_
  · filter_upwards [hfin, hcad, hJ, hpr.quasiMeasurePreserving.ae hT] with w hf hc hj ht
    let (n : ℕ) : Finite (m n w).Dart := hf n
    exact (tendsto_ofFun (fun n => isCadlag_stop (hcadY n (m n w)) T) (isCadlag_stop hc T)
      (j1Tendsto_stop ht hj)).congr (fun n => (hGe n (m n w)).symm)
  · intro k
    filter_upwards [hfin, hcad, hJ] with w hf hc hj
    let (n : ℕ) : Finite (m n w).Dart := hf n
    have H := jumpPowerSum_le_liminf_areaMart hq A hA (fun n => m n w)
      (fun n => hcadY n (m n w)) hc hj (R := (k : ℝ≥0)) (T := U k)
      ((le_add_of_nonneg_left (zero_le : 0 ≤ T)).trans_lt (lt_add_one _))
    simpa only [V, ENNReal.coe_natCast, D, Function.comp_apply,
      areaDensity_eq_ofReal hq (Nat.succ_pos _), N, ℓ, Nat.cast_add, Nat.cast_one] using H
  · intro k n
    have hN : N T n ≤ N (U k) n := Nat.floor_mono
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (show T ≤ U k from (le_add_of_nonneg_right (zero_le : 0 ≤ (k : ℝ≥0))).trans
        (le_add_of_nonneg_right zero_le)))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    change (π n).map (G n ∘ PMap.map) = _
    rw [map_pointed_eq_map_areaDensity hq (Nat.succ_pos n) A _ ((hG n).mono (A.filtration.mono hN) le_rfl)]
    exact (map_weighted_comp (hm n) (hGm n).aemeasurable
      (measurable_areaDensity q γ (ℓ n) A (N (U k) n)).aemeasurable).symm
  · change νW.map Z = _
    simp_rw [V, iSup_jumpPowerSum_nat]
    exact (map_weighted_comp hpr hZ (aemeasurable_jumpPowerSum hOrd.aePath_limit _ _)).symm

end GrowthFragmentationMartingales.T68P
