/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.Restart
public import GrowthFragmentationMartingales.Proofs.P22.DriverRestart

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)
open PlanarMapsGrowthFragmentations.TailAtomless (futurePath)

namespace GrowthFragmentationMartingales.N17

/-- Keeping a path constant past a horizon preserves first passage on the event
where the passage is strictly before that horizon. -/
theorem upperPassage_eq_of_eqOn_before {a : ℝ} {y z : Path} {b : ℝ≥0}
    (hyz : EqOn y z (Iic b)) (hy : upperPassage a y < (b : ℝ≥0∞)) :
    upperPassage a z = upperPassage a y := by
  have he (t : ℝ≥0) (ht : t ≤ b) :
      upperPassage a z < (t : ℝ≥0∞) ↔ upperPassage a y < (t : ℝ≥0∞) := by
    rw [upperPassage_lt_iff, upperPassage_lt_iff]
    exact exists_congr fun s => and_congr_right fun hs => by rw [hyz (hs.le.trans ht)]
  have hz := (he b le_rfl).mpr hy
  apply le_antisymm
  · by_contra! h
    have h' := (he (upperPassage a z).toNNReal (ENNReal.coe_le_coe.mp
      ((ENNReal.coe_toNNReal (ne_top_of_lt hz)).trans_le hz.le))).mpr
      ((ENNReal.coe_toNNReal (ne_top_of_lt hz)).symm ▸ h)
    rw [ENNReal.coe_toNNReal (ne_top_of_lt hz)] at h'
    exact (lt_irrefl _) h'
  · by_contra! h
    have h' := (he (upperPassage a y).toNNReal (ENNReal.coe_le_coe.mp
      ((ENNReal.coe_toNNReal (ne_top_of_lt hy)).trans_le hy.le))).mp
      ((ENNReal.coe_toNNReal (ne_top_of_lt hy)).symm ▸ h)
    rw [ENNReal.coe_toNNReal (ne_top_of_lt hy)] at h'
    exact (lt_irrefl _) h'

/-- The trigger, passage time and the path held constant after first passage. -/
@[expose] noncomputable def passageMark (a : ℝ) (y : Path) : ℝ × ℝ≥0∞ × Path :=
  (a, upperPassage a y, fun t => y (min t (upperPassage a y).toNNReal))

/-- The residual driver translated to the first-passage point. -/
@[expose] noncomputable def passageFuture (a : ℝ) (y : Path) (ζ : ℝ≥0∞) : Path × ℝ≥0∞ :=
  (futurePath y (upperPassage a y).toNNReal, ζ - ((upperPassage a y).toNNReal : ℝ≥0∞))

theorem measurable_passageMark_dloc {Ω : Type*} [MeasurableSpace Ω]
    {a : Ω → ℝ} {f : Ω → DLoc} (ha : Measurable a) (hf : Measurable f) :
    Measurable fun w => passageMark (a w) (f w).1 := by
  have hτ := measurable_upperPassage ha (fun t => (DLoc.measurable_eval t).comp hf)
    (fun w => (f w).2)
  exact ha.prodMk (hτ.prodMk (measurable_pi_iff.mpr fun t =>
    DLoc.measurable_eval₂.comp (hf.prodMk (measurable_const.min
      (ENNReal.measurable_toNNReal.comp hτ)))))

set_option maxHeartbeats 600000 in
theorem measurable_passageMark {Ω : Type*} [MeasurableSpace Ω]
    {c : Characteristics} {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) {a : Ω → ℝ} (ha : Measurable a) :
    Measurable fun w => passageMark (a w) (y w) :=
  measurable_passageMark_dloc ha (N4.measurable_driverPath hy)

private theorem measurable_dloc_passageFuture {Ω : Type*} [MeasurableSpace Ω]
    {a : Ω → ℝ} {f : Ω → DLoc} {ζ : Ω → ℝ≥0∞}
    (ha : Measurable a) (hf : Measurable f) (hζ : Measurable ζ) :
    Measurable fun w => passageFuture (a w) (f w).1 (ζ w) := by
  have hτ := ENNReal.measurable_toNNReal.comp
    (measurable_upperPassage ha (fun t => (DLoc.measurable_eval t).comp hf) (fun w => (f w).2))
  exact (measurable_pi_iff.mpr fun t =>
    (DLoc.measurable_eval₂.comp (hf.prodMk (hτ.add_const t))).sub
      (DLoc.measurable_eval₂.comp (hf.prodMk hτ))).prodMk
    (hζ.sub (measurable_coe_nnreal_ennreal.comp hτ))

/-- The passage mark can be recovered from the deterministic past on each strict
slice of the passage time. -/
theorem beforeCut_passageMark {Ω : Type*} [MeasurableSpace Ω]
    {c : Characteristics} {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) (a : ℝ) {S : Set (ℝ × ℝ≥0∞ × Path)} (hS : MeasurableSet S) :
    N6.BeforeCut y (fun w => upperPassage a (y w)) ((fun w => passageMark a (y w)) ⁻¹' S) := by
  intro b
  obtain ⟨C, hC, hCe⟩ := beforeCut_upperPassage hy.cadlag a b
  let f (w : Ω) : DLoc := N5.driverPrefix b (N4.driverPath hy w)
  let m := (inferInstance : MeasurableSpace (Iic b → ℝ)).comap (N6.driverPast y b)
  have hf : Measurable[m] f := by
    apply Measurable.of_comap_le
    change MeasurableSpace.comap f
      (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤ m
    rw [MeasurableSpace.comap_iSup, iSup_le_iff]
    intro t
    rw [MeasurableSpace.comap_comp]
    let r : Iic b := ⟨min t b, min_le_right _ _⟩
    change MeasurableSpace.comap ((fun g : Iic b → ℝ => g r) ∘ N6.driverPast y b) _ ≤ m
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply r).comap_le
  have hm : Measurable[m] (fun w => passageMark a (f w).1) :=
    @measurable_passageMark_dloc Ω m _ f (@measurable_const _ Ω _ m a) hf
  obtain ⟨D, hD, hDe⟩ := (show MeasurableSet[m] ((fun w => passageMark a (f w).1) ⁻¹' S)
    from hm hS)
  refine ⟨D ∩ C, hD.inter hC, ?_⟩
  rw [preimage_inter, ← hCe, hDe, univ_inter]
  ext w
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
  refine and_congr_left fun hw => ?_
  have hEq : EqOn (y w) (f w).1 (Iic b) := fun t ht => by
    change y w t = y w (min t b)
    rw [min_eq_left (show t ≤ b from ht)]
  have hτ := upperPassage_eq_of_eqOn_before hEq hw
  have htime := ENNReal.coe_le_coe.mp
    ((ENNReal.coe_toNNReal (ne_top_of_lt hw)).trans_le hw.le)
  have he : passageMark a (y w) = passageMark a (f w).1 := by
    unfold passageMark
    rw [hτ]
    congr 2
    funext t
    exact hEq ((min_le_right _ _).trans htime)
  rw [he]

/-- For a fixed trigger, the restarted driver has its original law on each mark
event, scaled by the mass of that event. -/
theorem measure_passageMark_inter_future {Ω : Type*} [MeasurableSpace Ω]
    {c : Characteristics} {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) (hdrift : ∀ᵐ w ∂μ, ζ w = ⊤ ∧ Tendsto (y w) atTop atTop)
    (a : ℝ) {S : Set (ℝ × ℝ≥0∞ × Path)} {V : Set (Path × ℝ≥0∞)}
    (hS : MeasurableSet S) (hV : MeasurableSet V) :
    μ ((fun w => passageMark a (y w)) ⁻¹' S ∩ (fun w => passageFuture a (y w) (ζ w)) ⁻¹' V) =
      μ ((fun w => passageMark a (y w)) ⁻¹' S) * μ ((fun w => (y w, ζ w)) ⁻¹' V) := by
  let A := (fun w => passageMark a (y w)) ⁻¹' S
  let F (w : Ω) := passageFuture a (y w) (ζ w)
  let E := A ∩ {w | upperPassage a (y w) < ζ w}
  have hEA : E =ᵐ[μ] A := hdrift.mono fun w hw => by
    have hl : upperPassage a (y w) < ζ w := hw.1 ▸ upperPassage_lt_top hw.2
    exact propext (and_iff_left hl)
  have hF : Measurable F := measurable_dloc_passageFuture measurable_const
    (N4.measurable_driverPath hy) hy.measurable_lifetime
  have hbase := (measurable_pi_iff.mpr hy.measurable).prodMk hy.measurable_lifetime
  have h := N6.map_driverRestart_stopped hy
    (measurable_upperPassage measurable_const hy.measurable hy.cadlag)
    (measurable_passageMark hy measurable_const hS) (beforeCut_passageMark hy a hS)
  change (μ.restrict E).map F = μ E • μ.map (fun w => (y w, ζ w)) at h
  rw [Measure.restrict_congr_set hEA, measure_congr hEA] at h
  have hV' := congrArg (fun (m : Measure (Path × ℝ≥0∞)) => m V) h
  rw [Measure.map_apply hF hV, Measure.restrict_apply (hF hV), Measure.smul_apply,
    Measure.map_apply hbase hV, smul_eq_mul, inter_comm] at hV'
  exact hV'

/-- Randomizing the trigger independently of the driver preserves independence of the
complete stopped mark and the residual driver. -/
theorem indepFun_passageMark_future {Ω : Type*} [MeasurableSpace Ω]
    {c : Characteristics} {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) (hdrift : ∀ᵐ w ∂μ, ζ w = ⊤ ∧ Tendsto (y w) atTop atTop)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IndepFun (fun p : Ω × ℝ => passageMark p.2 (y p.1))
      (fun p : Ω × ℝ => passageFuture p.2 (y p.1) (ζ p.1)) (μ.prod ν) := by
  let _ := hy.isProbabilityMeasure
  let P (p : Ω × ℝ) := passageMark p.2 (y p.1)
  let F (p : Ω × ℝ) := passageFuture p.2 (y p.1) (ζ p.1)
  have hP : Measurable P := measurable_passageMark_dloc measurable_snd
    ((N4.measurable_driverPath hy).comp measurable_fst)
  have hF : Measurable F := measurable_dloc_passageFuture measurable_snd
    ((N4.measurable_driverPath hy).comp measurable_fst) (hy.measurable_lifetime.comp measurable_fst)
  have he (S : Set (ℝ × ℝ≥0∞ × Path)) (V : Set (Path × ℝ≥0∞))
      (hS : MeasurableSet S) (hV : MeasurableSet V) :
      μ.prod ν (P ⁻¹' S ∩ F ⁻¹' V) =
        μ.prod ν (P ⁻¹' S) * μ ((fun w => (y w, ζ w)) ⁻¹' V) := by
    rw [Measure.prod_apply_symm ((hP hS).inter (hF hV)), Measure.prod_apply_symm (hP hS)]
    calc
      _ = ∫⁻ a, μ ((fun w => (w, a)) ⁻¹' (P ⁻¹' S)) * μ ((fun w => (y w, ζ w)) ⁻¹' V) ∂ν := by
        apply lintegral_congr
        intro a
        exact measure_passageMark_inter_future hy hdrift a hS hV
      _ = _ := lintegral_mul_const _ (measurable_measure_prodMk_right (hP hS))
  have hlaw (V : Set (Path × ℝ≥0∞)) (hV : MeasurableSet V) :
      μ.prod ν (F ⁻¹' V) = μ ((fun w => (y w, ζ w)) ⁻¹' V) := by
    simpa only [preimage_univ, univ_inter, measure_univ, one_mul] using he univ V MeasurableSet.univ hV
  exact indepFun_iff_measure_inter_preimage_eq_mul.mpr fun S V hS hV =>
    (he S V hS hV).trans (congrArg (fun m => μ.prod ν (P ⁻¹' S) * m) (hlaw V hV).symm)

end GrowthFragmentationMartingales.N17
