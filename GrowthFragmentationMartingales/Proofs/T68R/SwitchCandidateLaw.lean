/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.SwitchReadoutMass
public import GrowthFragmentationMartingales.Proofs.T68R.SwitchReadoutTransfer

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.Xi
open BGW.Skorokhod (DLoc)
open scoped NNReal ENNReal

namespace GrowthFragmentationMartingales.T68R

open N6 N21

private theorem measurable_restartCandidateDate_comp
    {W V : Type*} [MeasurableSpace W] [MeasurableSpace V]
    {β : ℝ} (hβ : 0 ≤ β) (b : ℝ≥0)
    {C : V × ℝ → ℝ≥0∞} (hC : Measurable C)
    {v : W → V} (hv : Measurable v) {m : W → ℝ≥0} (hm : Measurable m) :
    Measurable (fun w => restartCandidateDate β b (fun z => C (v w, z)) (m w)) :=
  (measurable_coe_nnreal_ennreal.comp
    ((NNReal.continuous_rpow_const hβ).measurable.comp hm)).mul
    (hC.comp (hv.prodMk (measurable_const.div (measurable_coe_nnreal_real.comp hm))))

/-- The countable date test on switch rows, with the physical restart
masses and the gate that makes the selected daughter row active. -/
@[expose] def SwitchCandidateSeparated {I : Type*} (α : ℝ) {x : ℝ} (hx : 0 < x)
    (b : ℝ≥0) (C : I → DrivingArray × ℝ → ℝ≥0∞) (p : SelectedSwitchRows) : Prop :=
  SwitchTaggedLive α hx p.1 → ∀ i j,
    let l := restartCandidateDate (-α) b (fun z => C i (p.2.1, z)) (switchMass x p.1).toNNReal
    let r := restartCandidateDate (-α) b (fun z => C j (p.2.2.1, z)) (switchBirthSize α hx p.1).toNNReal
    0 < l → l < ⊤ → l ≠ r

theorem measurableSet_switchCandidateSeparated {I : Type*} [Countable I]
    {α x : ℝ} (hα : α ≤ 0) (hx : 0 < x) (b : ℝ≥0)
    {C : I → DrivingArray × ℝ → ℝ≥0∞} (hC : ∀ i, Measurable (C i)) :
    MeasurableSet {p | SwitchCandidateSeparated α hx b C p} := by
  let L (i : I) (p : SelectedSwitchRows) :=
    restartCandidateDate (-α) b (fun z => C i (p.2.1, z)) (switchMass x p.1).toNNReal
  let R (j : I) (p : SelectedSwitchRows) :=
    restartCandidateDate (-α) b (fun z => C j (p.2.2.1, z)) (switchBirthSize α hx p.1).toNNReal
  have hL (i : I) : Measurable (L i) :=
    measurable_restartCandidateDate_comp (neg_nonneg.mpr hα) b (hC i) measurable_snd.fst
      (continuous_real_toNNReal.measurable.comp ((measurable_switchMass x).comp measurable_fst))
  have hR (j : I) : Measurable (R j) :=
    measurable_restartCandidateDate_comp (neg_nonneg.mpr hα) b (hC j) measurable_snd.snd.fst
      (continuous_real_toNNReal.measurable.comp ((measurable_switchBirthSize α hx).comp measurable_fst))
  let B (i j : I) := {p : SelectedSwitchRows | 0 < L i p ∧ L i p < ⊤ ∧ L i p = R j p}
  have hB (i j : I) : MeasurableSet (B i j) :=
    (measurableSet_lt measurable_const (hL i)).inter
      ((measurableSet_lt (hL i) measurable_const).inter (measurableSet_eq_fun (hL i) (hR j)))
  have he : {p | SwitchCandidateSeparated α hx b C p} =
      (Prod.fst ⁻¹' {H | SwitchTaggedLive α hx H})ᶜ ∪ (⋃ i, ⋃ j, B i j)ᶜ := by
    ext p
    simp only [SwitchCandidateSeparated, mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage,
      mem_iUnion, not_exists, B, L, R]
    by_cases h : SwitchTaggedLive α hx p.1
    · simp only [h, true_implies, not_true_eq_false, false_or]
      exact forall_congr' fun i => forall_congr' fun j => by tauto
    · simp [h]
  rw [he]
  exact ((measurableSet_switchTaggedLive α hx).preimage measurable_fst).compl.union
    (MeasurableSet.iUnion fun i => MeasurableSet.iUnion (hB i)).compl

/-- On the product law, compensation excludes a collision of the
candidate dates for the two physical restart masses. -/
theorem ae_switchCandidateSeparated_product
    {W : Type*} [MeasurableSpace W] {μ : Measure W}
    {c : Characteristics} [NullSingletonClass c.levy]
    {ξ : W → Path} {ζ : W → ℝ≥0∞} (hξ : IsDriver c ξ ζ μ)
    (k : JumpCutIndex) {E : Set W} (hE : MeasurableSet E)
    (hlive : ∀ w ∈ E, jumpCut k (ξ w) < ζ w)
    {α x : ℝ} (hα : α < 0) (hx : 0 < x) {b : ℝ≥0} (hb : 0 < b)
    (hraw : ∀ w ∈ E, let H := jumpCutHistory k (N4.driverPath hξ w)
      FirstRetainedRawSplit x b H.1 H.2.1)
    (M : Measure DrivingArray) [IsProbabilityMeasure M]
    {I : Type*} [Countable I] {C : I → DrivingArray × ℝ → ℝ≥0∞}
    (hC : ∀ i, Measurable (C i)) (hCa : ∀ i v, Antitone (fun z => C i (v, z))) :
    let H (w : W) := jumpCutHistory k (N4.driverPath hξ w)
    ∀ᵐ p ∂((μ.restrict E).map H).prod (M.prod (M.prod (Measure.infinitePi fun _ : ℕ => M))),
      SwitchCandidateSeparated α hx b C p := by
  intro H
  let σ := M.prod (M.prod (Measure.infinitePi fun _ : ℕ => M))
  let ν := (μ.restrict E).map H
  let L (i : I) (v : (DrivingArray × DrivingArray × (ℕ → DrivingArray)) × ℝ) := C i (v.1.1, v.2)
  let R (i : I) (v : (DrivingArray × DrivingArray × (ℕ → DrivingArray)) × ℝ) := C i (v.1.2.1, v.2)
  have hL (i : I) : Measurable (L i) := (hC i).comp (measurable_fst.fst.prodMk measurable_snd)
  have hR (i : I) : Measurable (R i) := (hC i).comp (measurable_fst.snd.fst.prodMk measurable_snd)
  have hH : Measurable H := (measurable_jumpCutHistory k).comp (N4.measurable_driverPath hξ)
  have hraw' : ∀ᵐ h ∂ν, FirstRetainedRawSplit x b h.1 h.2.1 := by
    refine (ae_map_iff hH.aemeasurable (measurableSet_firstRetainedRawSplit x hb)).mpr ?_
    exact (ae_restrict_mem hE).mono hraw
  have h := ae_stoppedHistory_prod_restartCandidate_disjoint (σ := σ) hξ k hE hlive hx
    (neg_pos.mpr hα) b hL hR (fun i v => hCa i v.1) (fun j v => hCa j v.2.1)
  have hraw'' := (Measure.quasiMeasurePreserving_fst (ν := σ)).ae hraw'
  filter_upwards [h, hraw''] with p hp hr
  obtain ⟨hneg, hM, hD⟩ := firstRetainedRawSplit_switchMasses (α := α) hx hb p.1 hr
  unfold SwitchCandidateSeparated
  intro _ i j
  rw [hM, hD, Real.toNNReal_coe, Real.toNNReal_coe]
  dsimp only
  intro hl hl'
  exact hp hneg i j _ hl hl' rfl |>.symm

/-- The active slots determine the candidate test on both branches. -/
theorem switchCandidateSeparated_switchTrees_congr
    {α x : ℝ} (hx : 0 < x) (H : ℝ≥0 × DLoc) (R : KilledDriver)
    {D D' : SwitchSlot → DrivingArray}
    (h : ∀ k, switchActive (switchAge α x H) (switchPrefix α hx H).1
      (motherPath α (switchMass x H) R) k → D k = D' k)
    {b : ℝ≥0} {I : Type*} {C : I → DrivingArray × ℝ → ℝ≥0∞}
    (hC : ∀ (i : I) (v v' : DrivingArray),
      (∀ u, birthTime α 1 (fun w => (v w).1.1) (fun w => (v w).2) u =
        birthTime α 1 (fun w => (v' w).1.1) (fun w => (v' w).2) u) →
      (∀ u, cellAt α 1 (fun w => (v w).1.1) (fun w => (v w).2) u =
        cellAt α 1 (fun w => (v' w).1.1) (fun w => (v' w).2) u) →
      (∀ u, birthTime α 1 (fun w => (v w).1.1) (fun w => (v w).2) u ≠ ⊤ →
        cell α 1 (fun w => (v w).1.1) (fun w => (v w).2) u =
          cell α 1 (fun w => (v' w).1.1) (fun w => (v' w).2) u) →
      ∀ r, C i (v, r) = C i (v', r)) :
    SwitchCandidateSeparated α hx b C (H, switchTrees R D) ↔
      SwitchCandidateSeparated α hx b C (H, switchTrees R D') := by
  by_cases hlive : SwitchTaggedLive α hx H
  · have hD : (switchTrees R D).2.1 = (switchTrees R D').2.1 := h .tagged hlive
    have hM (i : I) (r : ℝ) : C i ((switchTrees R D).1, r) = C i ((switchTrees R D').1, r) :=
      unitRestartObservation_switchTrees_mother_congr hx H R h (fun v => C i (v, r))
        (fun v v' hv hv' hage => hC i v v' hv hv' hage r)
    simp only [SwitchCandidateSeparated, hlive, true_implies, hM, hD]
  · simp only [SwitchCandidateSeparated, hlive, false_implies]

/-- On the original selected rows, a live retained split has no
positive finite collision of the candidate dates of its restarted
mother and selected daughter. -/
theorem ae_firstRetainedRawSplit_switchCandidateSeparated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} [NullSingletonClass c.levy]
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (D₀ : DrivingArray)
    {α x q : ℝ} (hα : α < 0) (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    {b : ℝ≥0} (hb : 0 < b) (e : ℕ → JumpCutIndex) (n : ℕ)
    {I : Type*} [Countable I] {C : I → DrivingArray × ℝ → ℝ≥0∞}
    (hC : ∀ i, Measurable (C i)) (hCa : ∀ i v, Antitone (fun z => C i (v, z)))
    (hrows : ∀ (H : ℝ≥0 × DLoc) (R : KilledDriver) (D D' : SwitchSlot → DrivingArray),
      (∀ k, switchActive (switchAge α x H) (switchPrefix α hx H).1
        (motherPath α (switchMass x H) R) k → D k = D' k) →
      (SwitchCandidateSeparated α hx b C (H, switchTrees R D) ↔
        SwitchCandidateSeparated α hx b C (H, switchTrees R D'))) :
    let d (w : Ω) := drivingArray hξ w []
    let H (w : Ω) := jumpCutHistory (e n) (d w).1
    let E := {w | firstLiveJump e n (d w) ∧ FirstRetainedRawSplit x b (H w).1 (H w).2.1}
    ∀ᵐ w ∂μ.restrict E, SwitchCandidateSeparated α hx b C
      (H w, originalSwitchTrees α hx D₀ (e n) (d w) (fun j u => drivingArray hξ w (u ++ [j]))) := by
  intro d H E
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let M := μ.map (drivingArray hξ)
  let : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff (measurable_drivingArray hξ).aemeasurable).mpr inferInstance
  have hd : Measurable d := (measurable_pi_apply []).comp (measurable_drivingArray hξ)
  have hH : Measurable H := (measurable_jumpCutHistory (e n)).comp hd.fst
  have hE : MeasurableSet E := (hd (measurableSet_firstLiveJump e n)).inter
    (hH (measurableSet_firstRetainedRawSplit x hb))
  have hlive (w : Ω) (hw : w ∈ E) : jumpCut (e n) (ξ w []) < ζ w [] := hw.1.2
  have hraw (w : Ω) (hw : w ∈ E) : FirstRetainedRawSplit x b (H w).1 (H w).2.1 := hw.2
  let A := {p | SwitchCandidateSeparated α hx b C p}
  have hA : MeasurableSet A := measurableSet_switchCandidateSeparated hα.le hx b hC
  have ha := ae_switchCandidateSeparated_product (hξ.isDriver []) (e n) hE hlive hα hx hb hraw M hC hCa
  exact ae_mem_firstRetainedRawSplit_of_switch_product hξ D₀ hx hq hneg hb e n hA hrows ha

end GrowthFragmentationMartingales.T68R
