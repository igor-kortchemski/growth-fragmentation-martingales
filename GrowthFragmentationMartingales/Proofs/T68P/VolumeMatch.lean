/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.CellGeometry
public import GrowthFragmentationMartingales.Proofs.T68P.MapRestartTransport
public import GrowthFragmentationMartingales.Proofs.T68R.OrdinaryCellTests

/-!
Put the exact pointed map and area-tilted cell mixtures on a common
ordinary coupling. Keep the matched mechanics and the volume bounds
available to both the depth-zero and successor arguments.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68P

open T68 T68R T68W N5 N6 N21 K4InverseSampling

abbrev DepthPath (D : ℕ) := CadlagPath (cutoffAddresses D → ℝ)

/-- The three-channel mixtures on a common ordinary coupling. -/
structure VolumeRestartMatch {W : Type*} [MeasurableSpace W] (ρ : Measure W)
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (D : ℕ) (ℓ K : ℕ → ℕ) (b : ℝ) (v : ℝ≥0)
    (M N : Measure DrivingArray) [IsProbabilityMeasure M] [IsProbabilityMeasure N] (S : Set ℝ) where
  active : ℕ → Set W
  parent : ℕ → W → StoppedRestartParent
  limitParent : W → StoppedRestartParent
  perimeter : Bool → ℕ → W → ℕ
  fallback : ℕ → W → DepthPath (D + 1)
  limitFallback : W → DepthPath (D + 1)
  weight : ℕ → W → Option Bool → ℝ≥0∞
  limitWeight : W → Option Bool → ℝ≥0∞
  measurable_active : ∀ n, MeasurableSet (active n)
  measurable_parent : ∀ n, Measurable (parent n)
  measurable_perimeter : ∀ i n, Measurable (perimeter i n)
  measurable_fallback : ∀ n, Measurable (fallback n)
  aemeasurable_weight : ∀ n i, AEMeasurable (fun w => weight n w i) ρ
  lower_weight : ∀ i, ∀ᵐ w ∂ρ, limitWeight w i ≤ liminf (fun n => weight n w i) atTop
  active_match : ∀ᵐ w ∂ρ, (limitParent w).1 = true →
    (∀ᶠ n in atTop, w ∈ active n) ∧ Tendsto (fun n => parent n w) atTop (𝓝 (limitParent w)) ∧
    (∀ i, b / (limitParent w).2.2.1 i ∈ S ∧ Tendsto (fun n => perimeter i n w) atTop atTop ∧
      Tendsto (fun n => (K n : ℝ) / perimeter i n w) atTop (𝓝 (b / (limitParent w).2.2.1 i))) ∧
    0 < (limitParent w).2.1 ∧ (∀ i, 0 < (limitParent w).2.2.1 i) ∧
    (∃ h > (0 : ℝ),
      (∀ t < (limitParent w).2.1, h ≤ (limitParent w).2.2.2 t) ∧
      (∀ t ≥ (limitParent w).2.1, (limitParent w).2.2.2 t = 0) ∧
      (∀ᶠ n in atTop, ∀ t < (parent n w).2.1, h ≤ (parent n w).2.2.2 t) ∧
      (∀ᶠ n in atTop, (parent n w).2.2.2 (parent n w).2.1 = 0)) ∧
    (∀ᵐ z : RestartPathPair D ∂
      ((cellFillingPathLaw θ v D M (b / (limitParent w).2.2.1 false) : Measure (DepthPath D)).prod
        (cellFillingPathLaw θ v D M (b / (limitParent w).2.2.1 true) : Measure (DepthPath D))),
        ∀ (i j : cutoffAddresses D) t, (limitParent w).2.1 < t →
          drop (fun r => fromBirthPath (limitParent w).2.1
            (restartAgePath θ D (limitParent w, z.1, z.2) false) r i) t = 0 ∨
          drop (fun r => fromBirthPath (limitParent w).2.1
            (restartAgePath θ D (limitParent w, z.1, z.2) true) r j) t = 0)
  inactive_match : ∀ᵐ w ∂ρ, (limitParent w).1 = false →
    (∀ᶠ n in atTop, w ∉ active n) ∧ Tendsto (fun n => fallback n w) atTop (𝓝 (limitFallback w))
  map_test : ∀ (n : ℕ) (T : Set (DepthPath (D + 1))), MeasurableSet T →
    (pointedFillingPathLaw hq (D + 1) (ℓ n) (K n) : Measure _) T =
      ∑ i, ∫⁻ w, weight n w i *
        ((siblingPair (fun j => ordinaryFillingPathLaw hq D (perimeter j n w) (K n))
          (fun j => pointedFillingPathLaw hq D (perimeter j n w) (K n)) i).map
          (fun z : RestartPathPair D =>
            if w ∈ active n then joinedRestartPath θ D (parent n w, z.1, z.2)
            else fallback n w) : Measure (DepthPath (D + 1))) T ∂ρ
  cell_test : ∀ (T : Set (DepthPath (D + 1))), MeasurableSet T →
    (cellFillingPathLaw θ v (D + 1) N b : Measure _) T =
      ∑ i, ∫⁻ w, limitWeight w i *
        ((siblingPair (fun j => cellFillingPathLaw θ v D M (b / (limitParent w).2.2.1 j))
          (fun j => cellFillingPathLaw θ v D N (b / (limitParent w).2.2.1 j)) i).map
          (fun z : RestartPathPair D =>
            if (limitParent w).1 = true then joinedRestartPath θ D (limitParent w, z.1, z.2)
            else limitFallback w) : Measure (DepthPath (D + 1))) T ∂ρ

/-- Weak convergence of the depth successor on a matched coupling. -/
theorem VolumeRestartMatch.tendsto
    {W : Type*} [MeasurableSpace W] {ρ : Measure W}
    {q : ℕ → NNReal} {c γ θ b : ℝ} {hq : IsWeightClass q c γ θ}
    {D : ℕ} {ℓ K : ℕ → ℕ} {v : ℝ≥0}
    {M N : Measure DrivingArray} [IsProbabilityMeasure M] [IsProbabilityMeasure N] {S : Set ℝ}
    (C : VolumeRestartMatch ρ hq D ℓ K b v M N S)
    (hQ : ∀ (u k : ℕ → ℕ) {b : ℝ}, b ∈ S → Tendsto u atTop atTop →
      Tendsto (fun n => (k n : ℝ) / u n) atTop (𝓝 b) →
      Tendsto (fun n => ordinaryFillingPathLaw hq D (u n) (k n)) atTop (𝓝 (cellFillingPathLaw θ v D M b)))
    (hO : ∀ (u k : ℕ → ℕ) {b : ℝ}, b ∈ S → Tendsto u atTop atTop →
      Tendsto (fun n => (k n : ℝ) / u n) atTop (𝓝 b) →
      Tendsto (fun n => pointedFillingPathLaw hq D (u n) (k n)) atTop (𝓝 (cellFillingPathLaw θ v D N b)))
    (hAC : N ≪ M) :
    Tendsto (fun n => pointedFillingPathLaw hq (D + 1) (ℓ n) (K n)) atTop
      (𝓝 (cellFillingPathLaw θ v (D + 1) N b)) := by
  refine tendsto_weighted_binary_join_at_random_cutoff ρ θ D (ordinaryFillingPathLaw hq D)
    (pointedFillingPathLaw hq D) (cellFillingPathLaw θ v D M) (cellFillingPathLaw θ v D N)
    hQ hO (fun b _ => ?_) C.measurable_perimeter (fun _ => measurable_const)
    C.measurable_parent C.measurable_fallback C.active C.measurable_active C.active_match C.inactive_match
    C.weight C.limitWeight C.aemeasurable_weight C.lower_weight
    (fun n T hT => (C.map_test n T hT).ge) C.cell_test
  rw [toMeasure_cellFillingPathLaw, toMeasure_cellFillingPathLaw]
  exact hAC.map ((measurable_movingUnitTreePath _ v D).comp (measurable_id.prodMk measurable_const))

private theorem ae_restartPathPair_iff {D : ℕ}
    (M N : ProbabilityMeasure (BinaryDepthObservation D)) (G : RestartPathPair D → Prop) :
    (∀ᵐ z ∂((M.map Prod.fst).prod (N.map Prod.fst) : Measure (RestartPathPair D)), G z) ↔
      ∀ᵐ z : BinaryDepthObservation D × BinaryDepthObservation D ∂((M : Measure (BinaryDepthObservation D)).prod (N : Measure (BinaryDepthObservation D))), G (z.1.1, z.2.1) := by
  let e : BinaryDepthObservation D ≃ᵐ DepthPath D :=
    { toFun := Prod.fst
      invFun := fun x => (x, ())
      left_inv := fun z => by cases z.2; rfl
      right_inv := fun _ => rfl
      measurable_toFun := measurable_fst
      measurable_invFun := measurable_id.prodMk measurable_const }
  rw [ProbabilityMeasure.toMeasure_prod, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_prod_map _ _ measurable_fst measurable_fst]
  exact (e.prodCongr e).measurableEmbedding.ae_map_iff

set_option maxHeartbeats 1300000 in
/-- Construct the two tested mixtures and their weight lower bounds
on the same calibrated map and ordinary cell coupling. -/
theorem nonempty_volumeRestartMatch_of_calibrated_mesh
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {cL : Characteristics} [NullSingletonClass cL.levy]
    {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W] {μ : Measure Ω} {ρ : Measure W}
    [IsProbabilityMeasure μ]
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving cL ξ ζ μ) (D₀ : DrivingArray)
    (hm : cL.IsLowerRoot (θ + 1 / 2) (θ + 3 / 2)) (had : cL.IsAdmissible (θ + 3 / 2))
    {Ar : Ω → Measure (ℕ → ℕ)} {Aμ : Measure (Ω × (ℕ → ℕ))} [IsProbabilityMeasure Aμ]
    (hAr : ∀ᵐ w ∂μ, IsAreaMeasure (1 - θ) 1 (ξ w) (ζ w) (θ + 1 / 2) (Ar w))
    (hAμ : IsAreaTiltedLaw 1 μ (θ + 1 / 2) Ar Aμ)
    {b : ℝ≥0} (hb : 0 < b) (D : ℕ) {a v : ℝ≥0} (ha : 0 < a) (hv : 0 < v)
    (e : ℕ → JumpCutIndex) (he : Function.Surjective e)
    {ℓ K : ℕ → ℕ} (hℓ : ∀ n, 0 < ℓ n) (hℓInf : Tendsto ℓ atTop atTop)
    (hK : Tendsto (fun n => (K n : ℝ) / ℓ n) atTop (𝓝 (b : ℝ)))
    {m : ℕ → W → BMap} (hmap : ∀ n, MeasurePreserving (m n) ρ (boltzmannLaw q (ℓ n)))
    {J : W → Ω} (hJ : MeasurePreserving J ρ μ)
    {S : Set ℝ} :
    let α := 1 - θ
    let d (w : Ω) := drivingArray hξ w []
    let g (w : Ω) := cell α 1 (ξ w) (ζ w) []
    let F (w : Ω) (t : ℝ≥0) := cellProcess (-θ) 1 (ξ w []) (ζ w []) (a * t)
    let G (w : Ω) (t : ℝ≥0) := g w (v * t)
    let τ (w : Ω) := (lowerPassageHistory (Real.log b) (d w).1).1
    let Z (w : Ω) := lampertiTotal (-θ) (ξ w []) (ζ w []) / a
    let clock (w : Ω) := calibratedHeight θ (ξ w []) a v
    let scale (n : ℕ) := Real.toNNReal ((ℓ n : ℝ) ^ θ)
    let P (w : Ω) := ordinaryCellParent θ v e one_pos b (d w)
    let Y (w : Ω) (t : ℝ≥0) (i : cutoffAddresses (D + 1)) :=
      cellBinaryReadout α 1 b (ξ w) (ζ w) (v * t) i.val
    let M := μ.map (drivingArray hξ)
    let N := Aμ.map (drivingArray hξ ∘ Prod.fst)
    letI : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (μ.map (drivingArray hξ)))
    letI : IsProbabilityMeasure N := Measure.isProbabilityMeasure_map_iff
      ((measurable_drivingArray hξ).comp measurable_fst).aemeasurable |>.mpr inferInstance
    (∀ᵐ w ∂ρ,
      J1Tendsto (fun n => meshPath (scale n) (fun j => (layerAlgorithm.perimLargest (m n w) j : ℝ) / ℓ n))
        (F (J w)) ∧
      (∀ T ∈ beforeAbsorption (Z (J w)), TendstoUniformlyOn (fun n => meshPath (scale n) (fun j =>
        (layerWatchHeight (m n w) EdgePeelingAlgorithm.pickLargest j : ℝ≥0) /
          Real.toNNReal ((ℓ n : ℝ) ^ (θ - 1)))) (clock (J w)) atTop (Iic T)) ∧
      J1Tendsto (fun n t => retainedLabelPathAt θ (K n) (ℓ n) (m n w) t [])
        (fun t => if (t : ℝ≥0∞) < watchRetainedStop b b (G (J w)) then G (J w) t else 0)) →
    (∀ᵐ w ∂ρ, ∀ k : ℕ, ∀ i : Bool, ∀ᶠ n in atTop, ∀ t j,
      RetainedSplitSlot layerAlgorithm (K n) [] i (m n w) (t + 1) j →
      ((k : ℝ) + 1)⁻¹ * ℓ n ≤ daughterHalfPerim (m n w) (t + 1) j 0 →
      (daughterHalfPerim (m n w) (t + 1) j 0 : ℝ) ≤ ((k : ℝ) + 1) * ℓ n →
      ¬ DaughterWindowBad (m n w) (t + 1) j (((k : ℝ) + 1)⁻¹ * ℓ n)) →
    (∀ᵐ w ∂μ, IsCadlag (F w) ∧ SmallBeforeAbsorption (Z w) (F w) ∧
      RegularWatchCutoff b (F w) ∧ RegularWatchCutoff b (cellProcess (-θ) 1 (ξ w []) (ζ w [])) ∧
      b < cellProcess (-θ) 1 (ξ w []) (ζ w []) 0) →
    (∀ᵐ w ∂μ, (0 < τ w ∧ τ w < ζ w []) ∧ RegularWatchCutoff b (g w) ∧
      jumpPowerSum (g w) (θ + 1 / 2) ⊤ ≠ ⊤ ∧ IsCadlag (g w) ∧ (∀ j : ℕ, 0 < ζ w [j]) ∧
      ∀ t, (retainedBirths α 1 b (ξ w) (ζ w) t).Finite) →
    (∀ᵐ A ∂M, (∀ u, IsCadlag (cell α 1 (fun v => (A v).1.1) (fun v => (A v).2) u)) ∧
        ∀ r > (0 : ℝ), {u : Ulam | ∃ t, r < cellAt α 1 (fun v => (A v).1.1) (fun v => (A v).2) u t}.Finite) →
    (∀ᵐ A ∂M, RawUnitGood α b A) →
    AEPath μ Y →
    (∀ᵐ w ∂μ, (P w).1 = true →
      (∀ i, (b : ℝ) / (P w).2.2.1 i ∈ S) ∧
      ∀ᵐ z : BinaryDepthObservation D × BinaryDepthObservation D ∂
        ((unitRestartObservationLaw θ v D M (b / (P w).2.2.1 false) : Measure (BinaryDepthObservation D)).prod
          (unitRestartObservationLaw θ v D M (b / (P w).2.2.1 true) : Measure (BinaryDepthObservation D))),
        ∀ (i j : cutoffAddresses D) t, (P w).2.1 < t →
          drop (fun r => fromBirthPath (P w).2.1
            (restartAgePath θ D (P w, z.1.1, z.2.1) false) r i) t = 0 ∨
          drop (fun r => fromBirthPath (P w).2.1
            (restartAgePath θ D (P w, z.1.1, z.2.1) true) r j) t = 0) →
    Nonempty (VolumeRestartMatch ρ hq D ℓ K b v M N S) := by
  intro α d g F G τ Z clock scale P Y M N hmesh hwin hF hg hM hraw hY hsep
  let : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (μ.map (drivingArray hξ)))
  let : IsProbabilityMeasure N := (Measure.isProbabilityMeasure_map_iff
    ((measurable_drivingArray hξ).comp measurable_fst).aemeasurable).mpr inferInstance
  let C (n : ℕ) := Classical.choice (nonempty_mapRestartMixture hq (hℓ n) (K n) D)
  let A (n : ℕ) := m n ⁻¹' (C n).active
  let T (n : ℕ) (w : W) := (C n).parent (m n w)
  let X (n : ℕ) (w : W) := sampledFillingPath θ (D + 1) (ℓ n) (K n) (m n w)
  let p (i : Bool) (n : ℕ) (w : W) := (C n).perimeter i (m n w)
  let p' (w : W) := P (J w)
  let y (w : W) := CadlagPath.ofFun (Y (J w))
  let wt (n : ℕ) (w : W) (i : Option Bool) := (C n).weight (m n w) i
  let wt' (w : W) (i : Option Bool) := cellHistoryWeight α (θ + 1 / 2) b e (d (J w)) i
  have hb' : (0 : ℝ) < b := hb
  have hspos (n : ℕ) : 0 < scale n :=
    Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hℓ n)) _)
  have hsInf : Tendsto scale atTop atTop :=
    Real.tendsto_toNNReal_atTop.comp ((tendsto_rpow_atTop (by linarith : 0 < θ)).comp
      (tendsto_natCast_atTop_atTop.comp hℓInf))
  have hfinite (n : ℕ) := (hmap n).quasiMeasurePreserving.ae
    (P64.ae_finiteDart_perimeter_boltzmannLaw q (ℓ n))
  have hgeo : ∀ᵐ w ∂ρ,
      ((p' w).1 = true → (∀ᶠ n in atTop, w ∈ A n) ∧
        Tendsto (fun n => T n w) atTop (𝓝 (p' w)) ∧
        (∀ i, (b : ℝ) < (p' w).2.2.1 i ∧
          Tendsto (fun n => (p i n w : ℝ) / ℓ n) atTop (𝓝 ((p' w).2.2.1 i))) ∧
        0 < (p' w).2.1 ∧ (∀ t < (p' w).2.1, (b : ℝ) ≤ (p' w).2.2.2 t) ∧
        (∀ t ≥ (p' w).2.1, (p' w).2.2.2 t = 0) ∧
        (∀ᶠ n in atTop, (∀ t < (T n w).2.1, (b : ℝ) / 2 ≤ (T n w).2.2.2 t) ∧
          (T n w).2.2.2 (T n w).2.1 = 0)) ∧
      ((p' w).1 = false → (∀ᶠ n in atTop, w ∉ A n) ∧
        Tendsto (fun n => X n w) atTop (𝓝 (y w))) := by
    filter_upwards [hmesh, hwin, ae_all_iff.mpr hfinite,
      hJ.quasiMeasurePreserving.ae hF, hJ.quasiMeasurePreserving.ae hg] with w hmes hw hf hF' hg'
    have hcc := (calibratedHeight_regular (θ := θ) (ζ := ζ (J w) [])
      ((hξ.isDriver []).cadlag (J w)) ha hv).1
    obtain ⟨hrootP, hsplitP, hfreezeP⟩ :=
      cellParent_geometry hξ e he θ ha hv hb' (J w) hg'.2.2.2.1 hF'.1 hg'.2.1 hF'.2.1
    obtain ⟨h₁, h₀⟩ := mapRestart_geometry_of_calibrated_mesh hq hθ hb' D hℓ hℓInf hK
      (fun n => m n w) (fun n => (hf n).1) (fun n => (hf n).2) C hspos hsInf hF'.1 hF'.2.2.1
      hcc hmes.1 hmes.2.1 hmes.2.2 hw hrootP hsplitP hfreezeP
    refine ⟨h₁, fun hn => ?_⟩
    have hi : ordinaryRawSplitIndex e 1 b (d (J w)) = none := by
      cases h : ordinaryRawSplitIndex e 1 b (d (J w)) with
      | none => rfl
      | some n => simp only [p', P, ordinaryCellParent, h] at hn; contradiction
    have hy := ordinaryCellParent_eq_readout_when_inactive hξ e he θ D hv hb' hm.1.le
      (J w) hi hg'.2.2.1 hg'.2.2.2.1 hg'.2.2.2.2.1 hg'.2.2.2.2.2 hg'.2.1
    obtain ⟨hA, hlim⟩ := h₀ hn
    refine ⟨hA, ?_⟩
    have heq : joinedRestartPath θ D (p' w, ⟨0, IsCadlag.const⟩, ⟨0, IsCadlag.const⟩) = y w :=
      hy ((⟨0, IsCadlag.const⟩, ()), (⟨0, IsCadlag.const⟩, ()))
    exact heq ▸ hlim
  refine ⟨{
    active := A
    parent := T
    limitParent := p'
    perimeter := p
    fallback := X
    limitFallback := y
    weight := wt
    limitWeight := wt'
    measurable_active := fun n => (hmap n).measurable (C n).measurable_active
    measurable_parent := fun n => (C n).measurable_parent.comp (hmap n).measurable
    measurable_perimeter := fun i n => ((C n).measurable_perimeter i).comp (hmap n).measurable
    measurable_fallback := fun n => (measurable_sampledFillingPath ..).comp (hmap n).measurable
    aemeasurable_weight := fun n i => ((C n).aemeasurable_weight i).comp_quasiMeasurePreserving
      (hmap n).quasiMeasurePreserving
    lower_weight := ?_
    active_match := ?_
    inactive_match := hgeo.mono fun _ h => h.2
    map_test := fun n T hT => (C n).measure_apply_on_coupling (hmap n) hT
    cell_test := fun T hT => cellFillingPathLaw_measure_apply_on_coupling hξ D₀ hm had hb e he D hv
      hAr hAμ hJ hT hg hM hY hraw }⟩
  · intro i
    filter_upwards [hgeo, hmesh, ae_all_iff.mpr hfinite, hJ.quasiMeasurePreserving.ae hF,
      hJ.quasiMeasurePreserving.ae hg] with w hgeo' hmesh' hf hF' hg'
    let : ∀ n, Finite (m n w).Dart := fun n => (hf n).1
    cases h : ordinaryRawSplitIndex e 1 b (d (J w)) with
    | none =>
      have hflag : (p' w).1 = false := by simp only [p', P, ordinaryCellParent, h]
      have hno : FreezeNoRawSplit b (lowerPassageHistory (Real.log b) (d (J w)).1) :=
        (freeze_or_rawSplitCodeEvent (α := α) (hξ.isDriver []) e he (J w) hb'
          hg'.2.2.2.1 hg'.2.1 hg'.1.2).mpr fun ⟨n, hn⟩ => by
            have hh := (ordinaryRawSplitIndex_eq_some_iff e 1 b (d (J w)) n).mpr hn
            rw [h] at hh
            contradiction
      exact cellHistoryWeight_le_liminf_at_freeze hq hb' D hℓ hℓInf hK (fun n => m n w) C ha e h
        hg'.1.1 hg'.1.2 hno hg'.2.2.2.1 hg'.2.1 hF'.1 hF'.2.2.1 hF'.2.2.2.1 hF'.2.2.2.2
        hmesh'.1 (hgeo'.2 hflag).1 i
    | some n =>
      have hflag : (p' w).1 = true := by simp only [p', P, ordinaryCellParent, h]; rfl
      have hcode := (ordinaryRawSplitIndex_eq_some_iff e 1 b (d (J w)) n).mp h
      have H := hgeo'.1 hflag
      exact cellHistoryWeight_le_liminf_at_split hq hb' D hℓ hℓInf hK (fun n => m n w) C ha hv e hcode
        hg'.2.2.1 hF'.1 (isCadlag_mul_time hg'.2.2.2.1 v) hF'.2.2.1 hmesh'.1 H.1 (fun i => (H.2.2.1 i).2) i
  · filter_upwards [hgeo, hJ.quasiMeasurePreserving.ae hsep] with w h hs ht
    obtain ⟨hA, hP, hmass, hdate, hlive, hstop, hroot⟩ := h.1 ht
    obtain ⟨had, hsep⟩ := hs ht
    refine ⟨hA, hP, fun i => ?_, hdate, fun i => hb'.trans (hmass i).1,
      ⟨(b : ℝ) / 2, half_pos hb', fun t ht => (half_lt_self hb').le.trans (hlive t ht),
        hstop, hroot.mono fun _ h => h.1, hroot.mono fun _ h => h.2⟩, ?_⟩
    · obtain ⟨hinf, hfrac, _⟩ :=
        tendsto_inherited_cutoff_at_continuation_perimeters hℓInf (hb'.trans (hmass i).1) (hmass i).2 hK
      exact ⟨had i, hinf, hfrac⟩
    · exact (ae_restartPathPair_iff _ _ _).mpr hsep

end GrowthFragmentationMartingales.T68P
