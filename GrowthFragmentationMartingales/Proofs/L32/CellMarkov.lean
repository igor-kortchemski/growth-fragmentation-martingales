/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.CellStopping
public import GrowthFragmentationMartingales.Proofs.L32.PopulationMeasurable

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N6

open N5

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}

theorem dloc_le_comap : (inferInstance : MeasurableSpace DLoc) ≤
    (inferInstance : MeasurableSpace Path).comap (fun f : DLoc => f.1) := by
  change (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤ _
  refine iSup_le fun t => ?_
  change MeasurableSpace.comap ((fun f : Path => f t) ∘ (fun f : DLoc => f.1)) inferInstance ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply t).comap_le

private theorem restart_dloc_law (hξ : IsDriver c ξ ζ μ) {α x : ℝ} (hx : 0 < x)
    (t : ℝ≥0) {B : Set (Iic t → ℝ)} (hB : MeasurableSet B) :
    let a (w : Ω) := (clockCut (-α) (clockScale α x * t) (ξ w)).toNNReal
    let E := (fun w (s : Iic t) => cellProcess α x (ξ w) (ζ w) s) ⁻¹' B ∩
      {w | 0 < cellProcess α x (ξ w) (ζ w) t}
    (μ.restrict E).map (fun w => (DLoc.shift (a w) (N4.driverPath hξ w), ζ w - (a w : ℝ≥0∞))) =
      μ E • μ.map (fun w => (N4.driverPath hξ w, ζ w)) := by
  let := hξ.isProbabilityMeasure
  let a (w : Ω) := (clockCut (-α) (clockScale α x * t) (ξ w)).toNNReal
  let E := (fun w (s : Iic t) => cellProcess α x (ξ w) (ζ w) s) ⁻¹' B ∩
    {w | 0 < cellProcess α x (ξ w) (ζ w) t}
  let R (w : Ω) := (DLoc.shift (a w) (N4.driverPath hξ w), ζ w - (a w : ℝ≥0∞))
  let D (w : Ω) := (N4.driverPath hξ w, ζ w)
  change (μ.restrict E).map R = μ E • μ.map D
  have ha : Measurable a := ENNReal.measurable_toNNReal.comp (measurable_clockCut hξ _ _)
  have hR : Measurable R :=
    (DLoc.measurable_shift.comp (ha.prodMk (N4.measurable_driverPath hξ))).prodMk
      (hξ.measurable_lifetime.sub (measurable_coe_nnreal_ennreal.comp ha))
  have hD : Measurable D := (N4.measurable_driverPath hξ).prodMk hξ.measurable_lifetime
  have : IsFiniteMeasure (μ E • μ.map D) := (μ.map D).smul_finite (measure_ne_top μ E)
  apply Measure.ext_prod
  intro U V hU hV
  obtain ⟨U', hU', rfl⟩ := dloc_le_comap U hU
  have hm : Measurable (fun f : DLoc => f.1) := measurable_pi_iff.mpr DLoc.measurable_eval
  have hmR : Measurable (fun w => ((R w).1.1, (R w).2)) :=
    (hm.comp hR.fst).prodMk hR.snd
  have hmD : Measurable (fun w => ((D w).1.1, (D w).2)) :=
    (hm.comp hD.fst).prodMk hD.snd
  have he := congrArg (fun M : Measure (Path × ℝ≥0∞) => M (U' ×ˢ V))
    (map_cellRestart_restrict hξ (α := α) hx t hB)
  change (μ.restrict E).map (fun w => ((R w).1.1, (R w).2)) (U' ×ˢ V) =
    (μ E • μ.map (fun w => ((D w).1.1, (D w).2))) (U' ×ˢ V) at he
  rw [Measure.map_apply hR ((hm hU').prod hV), Measure.smul_apply,
    Measure.map_apply hD ((hm hU').prod hV)]
  rw [Measure.map_apply hmR (hU'.prod hV), Measure.smul_apply,
    Measure.map_apply hmD (hU'.prod hV)] at he
  exact he

/-- On the living part of a past event, the stopped cell history and the
centered driver with residual lifetime have the product of their past and
original driver laws, with the past marginal restricted to the event. -/
theorem map_cellPast_restartDriver (hξ : IsDriver c ξ ζ μ) {α x : ℝ} (hx : 0 < x)
    (t : ℝ≥0) {B : Set (Iic t → ℝ)} (hB : MeasurableSet B) :
    let X (w : Ω) := cellProcess α x (ξ w) (ζ w)
    let Y (w : Ω) (s : Iic t) := X w s
    let E := Y ⁻¹' B ∩ {w | 0 < X w t}
    let a (w : Ω) := (clockCut (-α) (clockScale α x * t) (ξ w)).toNNReal
    let R (w : Ω) := (DLoc.shift (a w) (N4.driverPath hξ w), ζ w - (a w : ℝ≥0∞))
    (μ.restrict E).map (fun w => (Y w, R w)) =
      ((μ.restrict E).map Y).prod (μ.map (fun w => (N4.driverPath hξ w, ζ w))) := by
  let := hξ.isProbabilityMeasure
  let X (w : Ω) := cellProcess α x (ξ w) (ζ w)
  let Y (w : Ω) (s : Iic t) := X w s
  let E := Y ⁻¹' B ∩ {w | 0 < X w t}
  let a (w : Ω) := (clockCut (-α) (clockScale α x * t) (ξ w)).toNNReal
  let R (w : Ω) := (DLoc.shift (a w) (N4.driverPath hξ w), ζ w - (a w : ℝ≥0∞))
  let D (w : Ω) := (N4.driverPath hξ w, ζ w)
  let L := μ.map D
  let P := (μ.restrict E).map Y
  change (μ.restrict E).map (fun w => (Y w, R w)) = P.prod L
  have ha : Measurable a := ENNReal.measurable_toNNReal.comp (measurable_clockCut hξ _ _)
  have hR : Measurable R :=
    (DLoc.measurable_shift.comp (ha.prodMk (N4.measurable_driverPath hξ))).prodMk
      (hξ.measurable_lifetime.sub (measurable_coe_nnreal_ennreal.comp ha))
  have hY : Measurable Y := Measurable.of_eval fun _ =>
    measurable_cellProcess_eval measurable_const (N4.measurable_driverPath hξ)
      hξ.measurable_lifetime measurable_const α
  apply Measure.ext_prod
  intro U V hU hV
  rw [Measure.map_apply (hY.prodMk hR) (hU.prod hV),
    Measure.restrict_apply ((hY.prodMk hR) (hU.prod hV)), Measure.prod_prod,
    Measure.map_apply hY hU, Measure.restrict_apply (hY hU)]
  let E' := Y ⁻¹' (B ∩ U) ∩ {w | 0 < X w t}
  have he := congrArg (fun M : Measure (DLoc × ℝ≥0∞) => M V)
    (restart_dloc_law hξ (α := α) hx t (hB.inter hU))
  change (μ.restrict E').map R V = (μ E' • L) V at he
  rw [Measure.map_apply hR hV, Measure.restrict_apply (hR hV),
    Measure.smul_apply, smul_eq_mul] at he
  have h₁ : (fun w => (Y w, R w)) ⁻¹' (U ×ˢ V) ∩ E = R ⁻¹' V ∩ E' := by
    ext w
    simp only [E, E', mem_inter_iff, mem_preimage, mem_prod, mem_ofPred_eq]
    tauto
  have h₂ : Y ⁻¹' U ∩ E = E' := by
    ext w
    simp only [E, E', mem_inter_iff, mem_preimage, mem_ofPred_eq]
    tauto
  rwa [h₁, h₂]

/-- At physical time `t`, on a past event where the cell is alive, its future has
the mixture of fresh cell laws started at the observed size at `t`. -/
theorem lintegral_cellProcess_restart_with_past (hξ : IsDriver c ξ ζ μ) {α x : ℝ} (hx : 0 < x)
    (t : ℝ≥0) {B : Set (Iic t → ℝ)} (hB : MeasurableSet B)
    {G : (Iic t → ℝ) × Path → ℝ≥0∞} (hG : Measurable G) :
    let X (w : Ω) := cellProcess α x (ξ w) (ζ w)
    let E := (fun w (s : Iic t) => X w s) ⁻¹' B ∩ {w | 0 < X w t}
    ∫⁻ w in E, G ((fun s : Iic t => X w s), (fun s => X w (t + s))) ∂μ =
      ∫⁻ w in E, ∫⁻ w', G ((fun s : Iic t => X w s),
        cellProcess α (X w t) (ξ w') (ζ w')) ∂μ ∂μ := by
  let := hξ.isProbabilityMeasure
  let X (w : Ω) := cellProcess α x (ξ w) (ζ w)
  let Y (w : Ω) (s : Iic t) := X w s
  let E := Y ⁻¹' B ∩ {w | 0 < X w t}
  let a (w : Ω) := (clockCut (-α) (clockScale α x * t) (ξ w)).toNNReal
  let R (w : Ω) := (DLoc.shift (a w) (N4.driverPath hξ w), ζ w - (a w : ℝ≥0∞))
  let D (w : Ω) := (N4.driverPath hξ w, ζ w)
  let L := μ.map D
  let P := (μ.restrict E).map Y
  let r : Iic t := ⟨t, le_rfl⟩
  let F (p : (Iic t → ℝ) × (DLoc × ℝ≥0∞)) :=
    G (p.1, cellProcess α (p.1 r) p.2.1.1 p.2.2)
  change (∫⁻ w in E, G (Y w, fun s => X w (t + s)) ∂μ) =
    ∫⁻ w in E, ∫⁻ w', F (Y w, D w') ∂μ ∂μ
  have ha : Measurable a := ENNReal.measurable_toNNReal.comp (measurable_clockCut hξ _ _)
  have hR : Measurable R :=
    (DLoc.measurable_shift.comp (ha.prodMk (N4.measurable_driverPath hξ))).prodMk
      (hξ.measurable_lifetime.sub (measurable_coe_nnreal_ennreal.comp ha))
  have hD : Measurable D := (N4.measurable_driverPath hξ).prodMk hξ.measurable_lifetime
  have hX (s : ℝ≥0) : Measurable fun w => X w s :=
    measurable_cellProcess_eval measurable_const (N4.measurable_driverPath hξ)
      hξ.measurable_lifetime measurable_const α
  have hY : Measurable Y := measurable_pi_iff.mpr fun s => hX s
  have hE : MeasurableSet E := (hY hB).inter (measurableSet_lt measurable_const (hX t))
  have hF : Measurable F := hG.comp (measurable_fst.prodMk (measurable_pi_iff.mpr fun s =>
    measurable_cellProcess_eval ((measurable_pi_apply r).comp measurable_fst)
      measurable_snd.fst measurable_snd.snd measurable_const α))
  have hprod : (μ.restrict E).map (fun w => (Y w, R w)) = P.prod L :=
    map_cellPast_restartDriver hξ hx t hB
  have hpath : (fun w => G (Y w, fun s => X w (t + s))) =ᵐ[μ.restrict E]
      (fun w => F (Y w, R w)) := by
    filter_upwards [ae_restrict_mem hE] with w hw
    apply congrArg (fun f => G (Y w, f))
    funext s
    exact cellProcess_restart_clockCut (hξ.cadlag w) hx hw.2 s
  rw [lintegral_congr_ae hpath, ← lintegral_map hF (hY.prodMk hR), hprod,
    lintegral_prod _ hF.aemeasurable]
  have hpart : Measurable (fun p => ∫⁻ z, F (p, z) ∂L) :=
    hF.lintegral_prod_right'
  rw [lintegral_map hpart hY]
  apply lintegral_congr
  intro w
  exact lintegral_map (hF.comp measurable_prodMk_left) hD

/-- Conditional restart for a test of the future alone. -/
theorem lintegral_cellProcess_restart (hξ : IsDriver c ξ ζ μ) {α x : ℝ} (hx : 0 < x)
    (t : ℝ≥0) {B : Set (Iic t → ℝ)} (hB : MeasurableSet B)
    {G : Path → ℝ≥0∞} (hG : Measurable G) :
    let X (w : Ω) := cellProcess α x (ξ w) (ζ w)
    let E := (fun w (s : Iic t) => X w s) ⁻¹' B ∩ {w | 0 < X w t}
    ∫⁻ w in E, G (fun s => X w (t + s)) ∂μ =
      ∫⁻ w in E, ∫⁻ w', G (cellProcess α (X w t) (ξ w') (ζ w')) ∂μ ∂μ :=
  lintegral_cellProcess_restart_with_past hξ hx t hB (hG.comp measurable_snd)

end GrowthFragmentationMartingales.N6
