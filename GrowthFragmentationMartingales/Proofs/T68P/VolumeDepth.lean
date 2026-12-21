/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.VolumeSubsequence

/-!
Run the ordinary and pointed moving-cutoff inductions together. The
root uses the projected mixture. Each successor uses the ordinary
child law and the two singly pointed restart channels.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68P

open T68 T68R N6

private theorem restore_unit {E : Type*} [MeasurableSpace E] (M : ProbabilityMeasure (E × Unit)) :
    (M.map Prod.fst).map (fun x => (x, ())) = M := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, Measure.map_map
    (show Measurable (fun x : E => (x, ())) from measurable_id.prodMk measurable_const) measurable_fst]
  have h : (fun x : E => (x, ())) ∘ Prod.fst = (id : E × Unit → E × Unit) := by
    funext z
    cases z.2
    rfl
  rw [h, Measure.map_id]

private theorem tendstoInLaw_pointed_of_fillingPaths
    {q : ℕ → NNReal} {c γ θ b : ℝ} (hq : IsWeightClass q c γ θ)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {cL : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving cL ξ ζ μ) {Ar : Ω → Measure (ℕ → ℕ)}
    {Aμ : Measure (Ω × (ℕ → ℕ))} [IsProbabilityMeasure Aμ]
    (hAr : ∀ᵐ w ∂μ, IsAreaMeasure (1 - θ) 1 (ξ w) (ζ w) (θ + 1 / 2) (Ar w))
    (hAμ : IsAreaTiltedLaw 1 μ (θ + 1 / 2) Ar Aμ)
    (D : ℕ) {p K : ℕ → ℕ} (hpos : ∀ n, 0 < p n)
    (hgood : ∀ᵐ A ∂μ.map (drivingArray hξ), RawUnitGood (1 - θ) b A) :
    let v := (2 * cq c θ / aq q γ).toNNReal
    let N := Aμ.map (drivingArray hξ ∘ Prod.fst)
    letI : IsProbabilityMeasure N := Measure.isProbabilityMeasure_map_iff
      ((measurable_drivingArray hξ).comp measurable_fst).aemeasurable |>.mpr inferInstance
    Tendsto (fun n => pointedFillingPathLaw hq D (p n) (K n)) atTop (𝓝 (cellFillingPathLaw θ v D N b)) →
    TendstoInLaw atTop (fun n => pointedBoltzmannLaw q (p n))
      (fun n m t (i : cutoffAddresses D) => retainedLabelPathAt θ (K n) (p n) m.map t i.val)
      Aμ (fun w t (i : cutoffAddresses D) => scaledCellBinaryReadoutAt q c γ θ ξ ζ b w.1 t i.val) := by
  intro v N hlim
  let : IsProbabilityMeasure N := (Measure.isProbabilityMeasure_map_iff
    ((measurable_drivingArray hξ).comp measurable_fst).aemeasurable).mpr inferInstance
  let (n : ℕ) : IsProbabilityMeasure (pointedBoltzmannLaw q (p n)) :=
    N12.pointedBoltzmannLaw_prob q (hpos n) (P63.partWpt_pos hq (hpos n))
      (P63.partWpt_ne_top hq (hpos n)).lt_top
  let X (n : ℕ) (u : PMap) (t : ℝ≥0) (i : cutoffAddresses D) :=
    retainedLabelPathAt θ (K n) (p n) u.map t i.val
  let Y (w : Ω) (t : ℝ≥0) (i : cutoffAddresses D) :=
    cellBinaryReadout (1 - θ) 1 b (ξ w) (ζ w) (v * t) i.val
  have hX (n : ℕ) : AEPath (pointedBoltzmannLaw q (p n)) (X n) := by
    have hu : Measurable PMap.map := fun _ _ => trivial
    refine (aePath_coe ((measurable_sampledFillingPath θ D (p n) (K n)).comp hu).aemeasurable).congr ?_
    filter_upwards [ae_pointedBoltzmann_finiteDart q (p n)] with u h
    let : Finite u.map.Dart := h
    exact sampleMarkedBinary_eq_retainedLabelPathAt θ (p n) (K n) D u.map
  have hY₀ := aePath_cellBinaryReadout_of_rawUnitGood hξ θ v D b hgood
  have hAmap : Aμ.map Prod.fst ≪ μ := by
    rw [map_fst_areaTilted_eq_withDensity_genLimit hAr hAμ]
    exact withDensity_absolutelyContinuous _ _
  have hY : AEPath Aμ (Y ∘ Prod.fst) :=
    ⟨fun t => ((hY₀.1 t).mono_ac hAmap).comp_quasiMeasurePreserving
      ⟨measurable_fst, Measure.AbsolutelyContinuous.rfl⟩,
      ae_of_ae_map measurable_fst.aemeasurable (hAmap.ae_le hY₀.2)⟩
  have hscale (t : ℝ≥0) : (2 * cq c θ / aq q γ * (t : ℝ)).toNNReal = v * t := by
    simpa only [v, mul_comm, Real.toNNReal_coe] using
      (Real.toNNReal_mul (p := (t : ℝ)) (q := 2 * cq c θ / aq q γ) (NNReal.coe_nonneg t))
  simp only [scaledCellBinaryReadoutAt, hscale]
  apply TendstoInLawJoint.tendstoInLaw (M := Unit)
  have hSX (n : ℕ) : AEMeasurable (fun _ : PMap => ()) (pointedBoltzmannLaw q (p n)) := aemeasurable_const
  have hSY : AEMeasurable (fun _ : Ω × (ℕ → ℕ) => ()) Aμ := aemeasurable_const
  exact (tendstoInLawJoint_iff_tendsto hX hSX hY hSY).mpr (by
    have hm (n : ℕ) : ((pointedFillingPathLaw hq D (p n) (K n)).map (fun x => (x, ()))) =
        jointLaw (pointedBoltzmannLaw q (p n)) (X n) (fun _ => ()) := by
      rw [pointedFillingPathLaw, restore_unit]
      unfold pointedBinaryDepthObservationLaw
      simp only [max_eq_left (show 1 ≤ p n from hpos n)]
      rfl
    have hn : (cellFillingPathLaw θ v D N b).map (fun x => (x, ())) =
        jointLaw Aμ (Y ∘ Prod.fst) (fun _ => ()) := by
      rw [cellFillingPathLaw, restore_unit, unitRestartObservationLaw_areaTilted_eq_jointLaw
        hξ v D hAr hAμ hgood]
      rfl
    have hc : Continuous (fun x : DepthPath D => (x, ())) := continuous_id.prodMk continuous_const
    have h := (ProbabilityMeasure.continuous_map hc).continuousAt.tendsto.comp hlim
    change Tendsto (fun n => (pointedFillingPathLaw hq D (p n) (K n)).map (fun x => (x, ()))) atTop
      (𝓝 ((cellFillingPathLaw θ v D N b).map (fun x => (x, ())))) at h
    simpa only [hm, hn] using h)

set_option maxHeartbeats 1300000 in
/-- Uniform moving-cutoff pointed laws at every finite depth off one
countable set. The ordinary successor uses its existing parent matches. -/
theorem exists_countable_pointed_moving_binary
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ + 3 / 2)) (hm : cm.IsShiftOf cL (θ + 1 / 2))
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving cL ξ ζ μ)
    {Ar : Ω → Measure (ℕ → ℕ)} {Aμ : Measure (Ω × (ℕ → ℕ))} [IsProbabilityMeasure Aμ]
    (hAr : ∀ᵐ w ∂μ, IsAreaMeasure (1 - θ) 1 (ξ w) (ζ w) (θ + 1 / 2) (Ar w))
    (hAμ : IsAreaTiltedLaw 1 μ (θ + 1 / 2) Ar Aμ)
    {Ωp : Type} [MeasurableSpace Ωp] {μp : Measure Ωp} {yp : Ωp → Path} {ζp : Ωp → ℝ≥0∞}
    (hyp : IsDriver cp yp ζp μp)
    {Ωm : Type} [MeasurableSpace Ωm] {μm : Measure Ωm} {ym : Ωm → Path} {ζm : Ωm → ℝ≥0∞}
    (hym : IsDriver cm ym ζm μm) :
    ∃ B : Set ℝ, B.Countable ∧ ∀ D b, b ∈ Ioo (0 : ℝ) 1 → b ∉ B →
      PointedMovingBinaryDepthLaw q c γ θ b D Aμ ξ ζ := by
  let α := 1 - θ
  let v := (2 * cq c θ / aq q γ).toNNReal
  let M := μ.map (drivingArray hξ)
  let N := Aμ.map (drivingArray hξ ∘ Prod.fst)
  let : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (μ.map (drivingArray hξ)))
  let : IsProbabilityMeasure N := (Measure.isProbabilityMeasure_map_iff
    ((measurable_drivingArray hξ).comp measurable_fst).aemeasurable).mpr inferInstance
  have hAC : N ≪ M := by
    change Aμ.map (drivingArray hξ ∘ Prod.fst) ≪ _
    rw [map_areaTilted_drivingArray_eq_density hξ hAr hAμ]
    exact withDensity_absolutelyContinuous _ _
  have hscale (t : ℝ≥0) : (2 * cq c θ / aq q γ * (t : ℝ)).toNNReal = v * t := by
    simpa only [v, mul_comm, Real.toNNReal_coe] using
      (Real.toNNReal_mul (p := (t : ℝ)) (q := 2 * cq c θ / aq q γ) (NNReal.coe_nonneg t))
  have aux (D : ℕ) :
      ∃ B : Set ℝ, B.Countable ∧ ∀ b ∈ Ioo (0 : ℝ) 1, b ∉ B →
        (∀ᵐ A ∂M, RawUnitGood α b A) ∧ OrdinaryMovingBinaryDepthLaw q c γ θ b D μ ξ ζ ∧
        PointedMovingBinaryDepthLaw q c γ θ b D Aμ ξ ζ := by
    induction D with
    | zero =>
      obtain ⟨B, hB, hOrd⟩ :=
        exists_countable_badCutoffs_binary_moving_depthZero h66 hq hθ hL hp hm hξ hyp hym
      obtain ⟨C, hC, hPt⟩ := exists_countable_volume_moving_matches h66 hq hθ hL hp hm hξ hAr hAμ hyp hym
        0 (B := ∅) countable_empty
      refine ⟨B ∪ C, hB.union hC, fun b hb hn => ?_⟩
      obtain ⟨hraw, hmatch⟩ := hPt b hb (fun h => hn (Or.inr h))
      refine ⟨hraw, hOrd b hb (fun h => hn (Or.inl h)), ?_⟩
      intro p K hpos hInf hK
      refine tendstoInLaw_pointed_of_fillingPaths hq hξ hAr hAμ 0 hpos hraw ?_
      apply tendsto_of_subseq_tendsto
      intro j hj
      obtain ⟨φ, _, hφ⟩ := strictMono_subseq_of_tendsto_atTop hj
      obtain ⟨k, _, ρ, ⟨V⟩⟩ := hmatch p K hpos hInf hK (j ∘ φ) hφ
      exact ⟨φ ∘ k, V.tendsto_depthZero (fun n => hpos _)⟩
    | succ D ih =>
      obtain ⟨B, hB, hprev⟩ := ih
      obtain ⟨C, hC, hPt⟩ := exists_countable_volume_moving_matches h66 hq hθ hL hp hm hξ hAr hAμ hyp hym D hB
      obtain ⟨C', hC', hOrd⟩ := exists_countable_ordinary_moving_parent_matches h66 hq hθ hL hp hm hξ hyp hym D hB
      refine ⟨C ∪ C', hC.union hC', fun b hb hn => ?_⟩
      obtain ⟨hraw, hmatch⟩ := hPt b hb (fun h => hn (Or.inl h))
      obtain ⟨hZ, hOrdMatch⟩ := hOrd b hb (fun h => hn (Or.inr h))
      refine ⟨hraw, ordinaryMovingBinaryDepthLaw_succ_of_parent_matches hq
        (fun a ha => (hprev a ha.1 ha.2).2.1) hZ hOrdMatch, ?_⟩
      intro p K hpos hInf hK
      refine tendstoInLaw_pointed_of_fillingPaths hq hξ hAr hAμ (D + 1) hpos hraw ?_
      apply tendsto_of_subseq_tendsto
      intro j hj
      obtain ⟨φ, _, hφ⟩ := strictMono_subseq_of_tendsto_atTop hj
      obtain ⟨k, _, ρ, ⟨V⟩⟩ := hmatch p K hpos hInf hK (j ∘ φ) hφ
      refine ⟨φ ∘ k, V.tendsto ?_ ?_ hAC⟩
      · intro p K a ha hp hK
        obtain ⟨hraw, H, _⟩ := hprev a ha.1 ha.2
        have H' := tendsto_ordinaryBinaryDepthObservationLaw hq H hp hK
        have hcell := unitRestartObservationLaw_eq_cell_jointLaw hξ θ v D a hraw
        have hh := (ProbabilityMeasure.continuous_map
          (show Continuous (fun z : DepthPath D × Unit => z.1) from continuous_fst)).continuousAt.tendsto.comp H'
        have heq : unitRestartObservationLaw θ v D M a =
            jointLaw μ (fun w t (i : cutoffAddresses D) =>
              scaledCellBinaryReadoutAt q c γ θ ξ ζ a w t i.val) (fun _ => ()) := by
          simpa only [scaledCellBinaryReadoutAt, hscale] using hcell
        change Tendsto (fun n => (ordinaryBinaryDepthObservationLaw hq D (p n) (K n)).map Prod.fst) atTop
          (𝓝 ((unitRestartObservationLaw θ v D M a).map Prod.fst))
        rw [heq]
        exact hh
      · intro p K a ha hp hK
        obtain ⟨hraw, _, H⟩ := hprev a ha.1 ha.2
        have H' := tendsto_pointedBinaryDepthObservationLaw hq H hp hK
        have hcell := unitRestartObservationLaw_areaTilted_eq_jointLaw hξ v D hAr hAμ hraw
        have hh := (ProbabilityMeasure.continuous_map
          (show Continuous (fun z : DepthPath D × Unit => z.1) from continuous_fst)).continuousAt.tendsto.comp H'
        have heq : unitRestartObservationLaw θ v D N a =
            jointLaw Aμ (fun w t (i : cutoffAddresses D) =>
              scaledCellBinaryReadoutAt q c γ θ ξ ζ a w.1 t i.val) (fun _ => ()) := by
          simpa only [scaledCellBinaryReadoutAt, hscale] using hcell
        change Tendsto (fun n => (pointedBinaryDepthObservationLaw hq D (p n) (K n)).map Prod.fst) atTop
          (𝓝 ((unitRestartObservationLaw θ v D N a).map Prod.fst))
        rw [heq]
        exact hh
  choose B hB hdepth using aux
  exact ⟨⋃ D, B D, countable_iUnion hB, fun D b hb hn =>
    (hdepth D b hb (fun h => hn (mem_iUnion.mpr ⟨D, h⟩))).2.2⟩

end GrowthFragmentationMartingales.T68P
