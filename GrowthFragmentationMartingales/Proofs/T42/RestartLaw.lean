/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.JumpCuts
public import GrowthFragmentationMartingales.Proofs.L32.DriverArrays

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)
open PlanarMapsGrowthFragmentations.TailAtomless (futurePath)

namespace GrowthFragmentationMartingales.N21

/-- At the first occurrence of an enumerated live jump, the stopped history
and the mother's restarted driver have a product law. The first marginal
carries the mass of the event. -/
theorem map_jumpCutHistory_restart_first {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (e : ℕ → JumpCutIndex) (n : ℕ) :
    let τ (w : Ω) := jumpCut (e n) (ξ w)
    let E := {w | (∀ j : Fin n, jumpCut (e j) (ξ w) ≠ τ w) ∧ τ w < ζ w}
    let H (w : Ω) := jumpCutHistory (e n) (N4.driverPath hξ w)
    let R (w : Ω) := (futurePath (ξ w) (τ w).toNNReal, ζ w - ((τ w).toNNReal : ℝ≥0∞))
    (μ.restrict E).map (fun w => (H w, R w)) =
      ((μ.restrict E).map H).prod (μ.map (fun w => (ξ w, ζ w))) := by
  let := hξ.isProbabilityMeasure
  let τ (w : Ω) := jumpCut (e n) (ξ w)
  let E := {w | (∀ j : Fin n, jumpCut (e j) (ξ w) ≠ τ w) ∧ τ w < ζ w}
  let H (w : Ω) := jumpCutHistory (e n) (N4.driverPath hξ w)
  let R (w : Ω) := (futurePath (ξ w) (τ w).toNNReal, ζ w - ((τ w).toNNReal : ℝ≥0∞))
  have hτ (j : ℕ) : Measurable (fun w => jumpCut (e j) (ξ w)) :=
    measurable_jumpCut hξ.measurable hξ.cadlag (e j)
  have ha := (hτ n).ennreal_toNNReal
  have hH : Measurable H := (measurable_jumpCutHistory (e n)).comp (N4.measurable_driverPath hξ)
  have heval (s : ℝ≥0) : Measurable (fun w => ξ w ((τ w).toNNReal + s)) :=
    DLoc.measurable_eval₂.comp ((N4.measurable_driverPath hξ).prodMk (ha.add_const s))
  have hR : Measurable R :=
    (Measurable.of_eval fun s => (heval s).sub ((DLoc.measurable_eval₂.comp
      ((N4.measurable_driverPath hξ).prodMk ha)))).prodMk
      (hξ.measurable_lifetime.sub (measurable_coe_nnreal_ennreal.comp ha))
  have hD : Measurable (fun w => (ξ w, ζ w)) :=
    (Measurable.of_eval hξ.measurable).prodMk hξ.measurable_lifetime
  have hdistinct : MeasurableSet {w | ∀ j : Fin n, jumpCut (e j) (ξ w) ≠ τ w} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j : Fin n => (measurableSet_eq_fun (hτ j) (hτ n)).compl
  change (μ.restrict E).map (fun w => (H w, R w)) =
    ((μ.restrict E).map H).prod (μ.map (fun w => (ξ w, ζ w)))
  apply Measure.ext_prod
  intro A B hA hB
  let C := {w | H w ∈ A ∧ ∀ j : Fin n, jumpCut (e j) (ξ w) ≠ τ w}
  have hC : MeasurableSet C := (hH hA).inter hdistinct
  have hcut := map_driverRestart_jumpCut hξ (e n) hC (beforeCut_jumpCutHistory_first hξ e n hA)
  have hE : H ⁻¹' A ∩ E = C ∩ {w | τ w < ζ w} := by
    ext w
    simp only [E, C, mem_inter_iff, mem_preimage, mem_ofPred_eq, and_assoc]
  have hB' := congrArg (fun M : Measure (Path × ℝ≥0∞) => M B) hcut
  change (μ.restrict (C ∩ {w | τ w < ζ w})).map R B =
    (μ (C ∩ {w | τ w < ζ w}) • μ.map (fun w => (ξ w, ζ w))) B at hB'
  rw [Measure.map_apply hR hB, Measure.restrict_apply (hR hB), Measure.smul_apply, smul_eq_mul] at hB'
  rw [Measure.map_apply (hH.prodMk hR) (hA.prod hB), Measure.prod_prod,
    Measure.map_apply hH hA, Measure.restrict_apply ((hH.prodMk hR) (hA.prod hB)),
    Measure.restrict_apply (hH hA), hE, ← hB']
  congr 1
  rw [← hE]
  ext w
  simp only [mem_inter_iff, mem_preimage, mem_prod]
  tauto

/-- Event that the enumerated cut is the first representative of a live jump. -/
@[expose] def firstLiveJump (e : ℕ → JumpCutIndex) (n : ℕ) (d : N6.KilledDriver) : Prop :=
  (∀ j : Fin n, jumpCut (e j) d.1.1 ≠ jumpCut (e n) d.1.1) ∧ jumpCut (e n) d.1.1 < d.2

theorem measurableSet_firstLiveJump (e : ℕ → JumpCutIndex) (n : ℕ) :
    MeasurableSet {d | firstLiveJump e n d} := by
  have hm (j : ℕ) : Measurable (fun d : N6.KilledDriver => jumpCut (e j) d.1.1) :=
    (measurable_jumpCut DLoc.measurable_eval (fun f : DLoc => f.2) (e j)).comp measurable_fst
  unfold firstLiveJump
  refine MeasurableSet.inter ?_ (measurableSet_lt (hm n) measurable_snd)
  have hh (j : Fin n) : MeasurableSet {d : N6.KilledDriver |
      jumpCut (e j) d.1.1 ≠ jumpCut (e n) d.1.1} := (measurableSet_eq_fun (hm j) (hm n)).compl
  have he : {d : N6.KilledDriver | ∀ j : Fin n,
      jumpCut (e j) d.1.1 ≠ jumpCut (e n) d.1.1} =
      ⋂ j : Fin n, {d | jumpCut (e j) d.1.1 ≠ jumpCut (e n) d.1.1} := by
    ext d
    simp
  change MeasurableSet {d : N6.KilledDriver | ∀ j : Fin n,
    jumpCut (e j) d.1.1 ≠ jumpCut (e n) d.1.1}
  rw [he]
  exact MeasurableSet.iInter hh

/-- Center the original driver at the enumerated jump and retain the residual
killing time. -/
@[expose] noncomputable def jumpRestart (i : JumpCutIndex) (d : N6.KilledDriver) : N6.KilledDriver :=
  let a := (jumpCut i d.1.1).toNNReal
  (DLoc.shift a d.1, d.2 - (a : ℝ≥0∞))

theorem measurable_jumpRestart (i : JumpCutIndex) : Measurable (jumpRestart i) := by
  have ha : Measurable (fun d : N6.KilledDriver => (jumpCut i d.1.1).toNNReal) :=
    ((measurable_jumpCut DLoc.measurable_eval (fun f : DLoc => f.2) i).comp measurable_fst).ennreal_toNNReal
  exact (DLoc.measurable_shift.comp (ha.prodMk measurable_fst)).prodMk
    (measurable_snd.sub (measurable_coe_nnreal_ennreal.comp ha))

private def forgetRestartCarrier {B : Type*} (p : B × N6.KilledDriver) : B × (Path × ℝ≥0∞) :=
  (p.1, p.2.1.1, p.2.2)

private theorem measurable_forgetRestartCarrier {B : Type*} [MeasurableSpace B] :
    Measurable (forgetRestartCarrier (B := B)) :=
  measurable_fst.prodMk (((measurable_pi_iff.mpr DLoc.measurable_eval).comp measurable_snd.fst).prodMk
    measurable_snd.snd)

private theorem map_forgetRestartCarrier_injective {B : Type*} [MeasurableSpace B] :
    Function.Injective (fun M : Measure (B × N6.KilledDriver) => M.map forgetRestartCarrier) := by
  intro M N he
  ext S hS
  have hle : (inferInstance : MeasurableSpace (B × N6.KilledDriver)) ≤
      (inferInstance : MeasurableSpace (B × (Path × ℝ≥0∞))).comap forgetRestartCarrier := by
    change (inferInstance : MeasurableSpace B).prod ((inferInstance : MeasurableSpace DLoc).prod
      (inferInstance : MeasurableSpace ℝ≥0∞)) ≤
      ((inferInstance : MeasurableSpace B).prod ((inferInstance : MeasurableSpace Path).prod
        (inferInstance : MeasurableSpace ℝ≥0∞))).comap (Prod.map id (Prod.map (fun p : DLoc => p.1) id))
    rw [MeasurableSpace.comap_prodMap, MeasurableSpace.comap_prodMap,
      MeasurableSpace.comap_id, MeasurableSpace.comap_id]
    apply sup_le_sup_left
    apply MeasurableSpace.comap_mono
    exact sup_le_sup_right (MeasurableSpace.comap_mono N6.dloc_le_comap) _
  obtain ⟨T, hT, rfl⟩ := hle S hS
  simpa only [Measure.map_apply measurable_forgetRestartCarrier hT] using
    congrArg (fun P : Measure (B × (Path × ℝ≥0∞)) => P T) he

/-- The stopped history and the restarted killed driver have a product law in
the càdlàg carriers used by the cell system. -/
theorem map_killedHistory_jumpRestart_first {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (e : ℕ → JumpCutIndex) (n : ℕ) :
    let d (w : Ω) : N6.KilledDriver := (N4.driverPath hξ w, ζ w)
    let E := {w | firstLiveJump e n (d w)}
    let H (w : Ω) := jumpCutHistory (e n) (d w).1
    (μ.restrict E).map (fun w => (H w, jumpRestart (e n) (d w))) =
      ((μ.restrict E).map H).prod (μ.map d) := by
  let := hξ.isProbabilityMeasure
  let d (w : Ω) : N6.KilledDriver := (N4.driverPath hξ w, ζ w)
  let E := {w | firstLiveJump e n (d w)}
  let H (w : Ω) := jumpCutHistory (e n) (d w).1
  have hd : Measurable d := (N4.measurable_driverPath hξ).prodMk hξ.measurable_lifetime
  have hH : Measurable H := (measurable_jumpCutHistory (e n)).comp hd.fst
  have hR : Measurable (fun w => jumpRestart (e n) (d w)) := (measurable_jumpRestart _).comp hd
  have hf : Measurable (Prod.map (fun v : DLoc => v.1) (id : ℝ≥0∞ → ℝ≥0∞)) :=
    (measurable_pi_iff.mpr DLoc.measurable_eval).prodMap measurable_id
  apply map_forgetRestartCarrier_injective
  change ((μ.restrict E).map (fun w => (H w, jumpRestart (e n) (d w)))).map
    forgetRestartCarrier = _
  rw [Measure.map_map measurable_forgetRestartCarrier (hH.prodMk hR)]
  change _ = (((μ.restrict E).map H).prod (μ.map d)).map (Prod.map id
    (Prod.map (fun v : DLoc => v.1) id))
  rw [← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id, Measure.map_map hf hd]
  exact map_jumpCutHistory_restart_first hξ e n

end GrowthFragmentationMartingales.N21
