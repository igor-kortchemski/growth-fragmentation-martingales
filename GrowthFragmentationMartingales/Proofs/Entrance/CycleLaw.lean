/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.PassageDecomposition
public import GrowthFragmentationMartingales.Proofs.L32.DriverLaw

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N17

noncomputable def markTerminalValue (p : ℝ × ℝ≥0∞ × Path) : ℝ :=
  Filter.limsup (fun n : ℕ => p.2.2 n) atTop

theorem measurable_markTerminalValue : Measurable markTerminalValue :=
  Measurable.limsup fun n =>
    (measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) (n : ℝ≥0)).comp
      (measurable_snd.comp measurable_snd)

theorem markTerminalValue_passageMark (a : ℝ) (y : Path) :
    markTerminalValue (passageMark a y) = y (upperPassage a y).toNNReal := by
  let T := (upperPassage a y).toNNReal
  change Filter.limsup (fun n : ℕ => y (min n T)) atTop = y T
  apply Filter.Tendsto.limsup_eq
  apply tendsto_const_nhds.congr'
  obtain ⟨n, hn⟩ := exists_nat_ge T
  filter_upwards [eventually_ge_atTop n] with k hk
  rw [min_eq_right (hn.trans (by exact_mod_cast hk))]

theorem dloc_measurableSpace_eq_comap :
    (inferInstance : MeasurableSpace DLoc) =
      MeasurableSpace.comap (fun f : DLoc => f.1) (inferInstance : MeasurableSpace Path) := by
  change (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) =
    MeasurableSpace.comap (fun f : DLoc => f.1)
      (⨆ t : ℝ≥0, MeasurableSpace.comap (fun f : Path => f t) inferInstance)
  rw [MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp]
  rfl

/-- Any measurable observation of the stopped cycle is independent of the
restarted càdlàg driver, whose law equals that of the initial driver. -/
theorem map_passageObservation_future {Ω : Type*} [MeasurableSpace Ω] {c : Characteristics}
    {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞} (hy : IsDriver c y ζ μ)
    (hdrift : ∀ᵐ w ∂μ, ζ w = ⊤ ∧ Tendsto (y w) atTop atTop)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {A : Type*} [MeasurableSpace A]
    {G : (ℝ × ℝ≥0∞ × Path) → A} (hG : Measurable G) :
    let T (p : Ω × ℝ) := (upperPassage p.2 (y p.1)).toNNReal
    let H (p : Ω × ℝ) := G (passageMark p.2 (y p.1))
    let F (p : Ω × ℝ) := DLoc.shift (T p) (N4.driverPath hy p.1)
    (μ.prod ν).map (fun p => (H p, F p)) = ((μ.prod ν).map H).prod (μ.map (N4.driverPath hy)) := by
  dsimp only
  let _ := hy.isProbabilityMeasure
  let T (p : Ω × ℝ) := (upperPassage p.2 (y p.1)).toNNReal
  let H (p : Ω × ℝ) := G (passageMark p.2 (y p.1))
  let F (p : Ω × ℝ) := DLoc.shift (T p) (N4.driverPath hy p.1)
  let P (p : Ω × ℝ) := passageMark p.2 (y p.1)
  have hP : Measurable P := by
    -- Apply the mark construction on the product to the lifted driver path.
    exact measurable_passageMark_dloc measurable_snd ((N4.measurable_driverPath hy).comp measurable_fst)
  have hT : Measurable T := ENNReal.measurable_toNNReal.comp
    (measurable_upperPassage measurable_snd (fun t => (hy.measurable t).comp measurable_fst)
      fun p => hy.cadlag p.1)
  have hF : Measurable F := DLoc.measurable_shift.comp
    (hT.prodMk ((N4.measurable_driverPath hy).comp measurable_fst))
  have hH : Measurable H := hG.comp hP
  apply Measure.ext_prod
  intro U V hU hV
  have hV' := hV
  change @MeasurableSet DLoc (inferInstance) V at hV'
  have ⟨W, hW, hWV⟩ := MeasurableSpace.measurableSet_comap.mp
    (Eq.mp (congrArg (fun m => @MeasurableSet DLoc m V) dloc_measurableSpace_eq_comap) hV')
  let B : Set (Path × ℝ≥0∞) := Prod.fst ⁻¹' W
  let S : Set (ℝ × ℝ≥0∞ × Path) := G ⁻¹' U
  have hB : MeasurableSet B := measurable_fst hW
  have hA : MeasurableSet S := hG hU
  have he : (μ.prod ν) (H ⁻¹' U ∩ F ⁻¹' V) =
      (μ.prod ν) (H ⁻¹' U) * μ ((N4.driverPath hy) ⁻¹' V) := by
    have hu : H ⁻¹' U = P ⁻¹' S := rfl
    have hv : F ⁻¹' V = (fun p : Ω × ℝ => passageFuture p.2 (y p.1) (ζ p.1)) ⁻¹' B := by
      rw [← hWV]
      rfl
    have hb : (N4.driverPath hy) ⁻¹' V = (fun w => (y w, ζ w)) ⁻¹' B := by
      rw [← hWV]
      rfl
    rw [hu, hv, hb, Measure.prod_apply_symm ((hP hA).inter ?_), Measure.prod_apply_symm (hP hA)]
    · calc
        _ = ∫⁻ a, μ ((fun w => (w, a)) ⁻¹' (P ⁻¹' S)) *
            μ ((fun w => (y w, ζ w)) ⁻¹' B) ∂ν := by
          apply lintegral_congr
          intro a
          exact measure_passageMark_inter_future hy hdrift a hA hB
        _ = _ := lintegral_mul_const _ (measurable_measure_prodMk_right (hP hA))
    · rw [← hv]
      exact hF hV
  change (μ.prod ν).map (fun p => (H p, F p)) (U ×ˢ V) = _
  rw [Measure.map_apply (hH.prodMk hF) (hU.prod hV), Measure.prod_prod,
    Measure.map_apply hH hU, Measure.map_apply (N4.measurable_driverPath hy) hV]
  exact he

/-- After an independently triggered cycle, the height and the restarted
càdlàg driver have the product of the height law and the original driver law. -/
theorem map_cycleHeight_future {Ω : Type*} [MeasurableSpace Ω] {c : Characteristics}
    {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞} (hy : IsDriver c y ζ μ)
    (hdrift : ∀ᵐ w ∂μ, ζ w = ⊤ ∧ Tendsto (y w) atTop atTop)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    let T (p : Ω × ℝ) := (upperPassage p.2 (y p.1)).toNNReal
    let H (p : Ω × ℝ) := y p.1 (T p)
    let F (p : Ω × ℝ) := DLoc.shift (T p) (N4.driverPath hy p.1)
    (μ.prod ν).map (fun p => (H p, F p)) = ((μ.prod ν).map H).prod (μ.map (N4.driverPath hy)) := by
  dsimp only
  simpa only [markTerminalValue_passageMark] using
    map_passageObservation_future hy hdrift ν measurable_markTerminalValue

/-- The full stopped mark and restarted path factor after every independent trigger. -/
theorem map_passageMark_future {Ω : Type*} [MeasurableSpace Ω] {c : Characteristics}
    {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞} (hy : IsDriver c y ζ μ)
    (hdrift : ∀ᵐ w ∂μ, ζ w = ⊤ ∧ Tendsto (y w) atTop atTop)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    let P (p : Ω × ℝ) := passageMark p.2 (y p.1)
    let F (p : Ω × ℝ) := DLoc.shift (upperPassage p.2 (y p.1)).toNNReal (N4.driverPath hy p.1)
    (μ.prod ν).map (fun p => (P p, F p)) = ((μ.prod ν).map P).prod (μ.map (N4.driverPath hy)) :=
  map_passageObservation_future hy hdrift ν measurable_id


/-- Splitting a canonical driver at the trigger records the entire stopped
cycle and returns the translated residual driver. -/
@[expose] noncomputable def splitDriverCycle (p : DLoc × ℝ) : (ℝ × ℝ≥0∞ × Path) × DLoc :=
  (passageMark p.2 p.1.1, DLoc.shift (upperPassage p.2 p.1.1).toNNReal p.1)

theorem measurable_splitDriverCycle : Measurable splitDriverCycle :=
  (measurable_passageMark_dloc measurable_snd measurable_fst).prodMk
    (DLoc.measurable_shift.comp
      ((ENNReal.measurable_toNNReal.comp
        (measurable_upperPassage measurable_snd (fun t => (DLoc.measurable_eval t).comp
          measurable_fst) fun p : DLoc × ℝ => p.1.2)).prodMk measurable_fst))

/-- The factorization applies on canonical path space, so the residual path
law can serve directly as input to the next split. -/
theorem measurePreserving_splitDriverCycle {Ω : Type*} [MeasurableSpace Ω]
    {c : Characteristics} {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) (hdrift : ∀ᵐ w ∂μ, ζ w = ⊤ ∧ Tendsto (y w) atTop atTop)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    let D := μ.map (N4.driverPath hy)
    let M := (μ.prod ν).map (fun p : Ω × ℝ => passageMark p.2 (y p.1))
    MeasurePreserving splitDriverCycle (D.prod ν) (M.prod D) := by
  dsimp only
  refine ⟨measurable_splitDriverCycle, ?_⟩
  have he : (μ.map (N4.driverPath hy)).prod ν =
      (μ.prod ν).map (Prod.map (N4.driverPath hy) id) := by
    simpa only [Measure.map_id] using
      Measure.map_prod_map μ ν (N4.measurable_driverPath hy) measurable_id
  rw [he, Measure.map_map measurable_splitDriverCycle
    ((N4.measurable_driverPath hy).prodMap measurable_id)]
  exact map_passageMark_future hy hdrift ν


/-- Equality of driver laws on the evaluation sigma-algebra also holds on
canonical càdlàg path space. -/
theorem map_driverPath_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {c : Characteristics} {μ : Measure Ω} {ν : Measure Ω'}
    {y : Ω → Path} {η : Ω' → Path} {ζ : Ω → ℝ≥0∞} {ζ' : Ω' → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) (hη : IsDriver c η ζ' ν) :
    μ.map (N4.driverPath hy) = ν.map (N4.driverPath hη) := by
  ext S hS
  have ⟨W, hW, hWS⟩ := MeasurableSpace.measurableSet_comap.mp
    (Eq.mp (congrArg (fun m => @MeasurableSet DLoc m S) dloc_measurableSpace_eq_comap) hS)
  rw [Measure.map_apply (N4.measurable_driverPath hy) hS,
    Measure.map_apply (N4.measurable_driverPath hη) hS, ← hWS]
  change μ (y ⁻¹' W) = ν (η ⁻¹' W)
  rw [← Measure.map_apply (measurable_pi_iff.mpr hy.measurable) hW,
    ← Measure.map_apply (measurable_pi_iff.mpr hη.measurable) hW, N6.driverPathLaw_eq hy hη]

end GrowthFragmentationMartingales.N17
