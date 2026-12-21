/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.MovingCellReadout
public import GrowthFragmentationMartingales.Proofs.T68R.CellSplitReadout

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open BGW.Skorokhod (DLoc)
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68R

open N5 N6 N21

/-- The stopped mother, split date, and physical masses read from the
raw stopped history. -/
@[expose] noncomputable def rawSplitParent (α : ℝ) (speed : ℝ≥0) {x : ℝ} (hx : 0 < x)
    (H : ℝ≥0 × DLoc) : StoppedRestartParent :=
  (true, switchAge α x H / speed,
    fun i => if i then switchBirthSize α hx H else switchMass x H,
    ⟨fun t => if speed * t < switchAge α x H then (switchPrefix α hx H).1 (speed * t) else 0,
      by
        have h := isCadlag_mul_time (isCadlag_eraseAt (switchPrefix α hx H).2
          (switchAge α x H : ℝ≥0∞)) speed
        simpa only [ENNReal.coe_lt_coe] using h⟩)

theorem measurable_rawSplitParent (α : ℝ) (speed : ℝ≥0) {x : ℝ} (hx : 0 < x) :
    Measurable (rawSplitParent α speed hx) := by
  refine measurable_const.prodMk (((measurable_switchAge α x).div_const speed).prodMk
    ((Measurable.of_eval fun i => ?_).prodMk ?_))
  · cases i
    · exact measurable_switchMass x
    · exact measurable_switchBirthSize α hx
  · apply CadlagPath.measurableEmbedding_evalRat.measurable_comp_iff.mp
    apply Measurable.of_eval
    intro r
    exact ((DLoc.measurable_eval _).comp (measurable_switchPrefix α hx)).ite
      (measurableSet_lt measurable_const (measurable_switchAge α x)) measurable_const

/-- Join the stopped raw mother with its two unit-mass restart paths. -/
@[expose] noncomputable def rawSwitchJoinedPath (θ : ℝ) (speed : ℝ≥0) (D : ℕ)
    {x : ℝ} (hx : 0 < x) (b : ℝ) (z : SelectedSwitchRows) :
    CadlagPath (cutoffAddresses (D + 1) → ℝ) :=
  joinedRestartPath θ D (rawSplitParent (1 - θ) speed hx z.1,
    movingUnitTreePath (1 - θ) speed D (z.2.1, b / switchMass x z.1),
    movingUnitTreePath (1 - θ) speed D (z.2.2.1, b / switchBirthSize (1 - θ) hx z.1))

theorem measurable_rawSwitchJoinedPath (θ : ℝ) (speed : ℝ≥0) (D : ℕ)
    {x : ℝ} (hx : 0 < x) (b : ℝ) : Measurable (rawSwitchJoinedPath θ speed D hx b) :=
  (measurable_joinedRestartPath θ D).comp
    (((measurable_rawSplitParent _ speed hx).comp measurable_fst).prodMk
      (((measurable_movingUnitTreePath _ speed D).comp
        (measurable_snd.fst.prodMk (measurable_const.div ((measurable_switchMass x).comp measurable_fst)))).prodMk
       ((measurable_movingUnitTreePath _ speed D).comp
        (measurable_snd.snd.fst.prodMk
          (measurable_const.div ((measurable_switchBirthSize _ hx).comp measurable_fst))))))

private theorem movingUnitTreePath_assembleDrivers_congr
    (α : ℝ) (speed : ℝ≥0) (D : ℕ) (b : ℝ)
    (R : KilledDriver) {A A' : ℕ → DrivingArray}
    (h : ∀ j, negJumpTime (motherPath α 1 R) j ≠ ⊤ → A j = A' j) :
    movingUnitTreePath α speed D (assembleDrivers R A, b) =
      movingUnitTreePath α speed D (assembleDrivers R A', b) := by
  have he : RawUnitGood α b (assembleDrivers R A) ↔ RawUnitGood α b (assembleDrivers R A') := by
    simp only [RawUnitGood, cell_assembleDrivers_congr R h, cellAt_assembleDrivers_congr R h]
  unfold movingUnitTreePath
  by_cases hg : RawUnitGood α b (assembleDrivers R A)
  · rw [dite_eq_left hg, dite_eq_left (he.mp hg)]
    apply CadlagPath.ext
    intro t
    funext a
    exact congrFun (cellBinaryReadout_assembleDrivers_congr R h _) a.val
  · rw [dite_eq_right hg, dite_eq_right (he.not.mp hg)]

theorem rawSwitchJoinedPath_switchTrees_congr
    (θ : ℝ) (speed : ℝ≥0) (D : ℕ) {x : ℝ} (hx : 0 < x) (b : ℝ)
    (H : ℝ≥0 × DLoc) (R : KilledDriver) {A A' : SwitchSlot → DrivingArray}
    (hgate : SwitchTaggedLive (1 - θ) hx H)
    (h : ∀ k, switchActive (switchAge (1 - θ) x H) (switchPrefix (1 - θ) hx H).1
      (motherPath (1 - θ) (switchMass x H) R) k → A k = A' k) :
    rawSwitchJoinedPath θ speed D hx b (H, switchTrees R A) =
      rawSwitchJoinedPath θ speed D hx b (H, switchTrees R A') := by
  have hm : 0 < switchMass x H := mul_pos hx (Real.exp_pos _)
  have ht := h .tagged hgate
  have hl (j : ℕ) (hj : negJumpTime (motherPath (1 - θ) 1 R) j ≠ ⊤) :
      A (.late j) = A' (.late j) :=
    h (.late j) ((motherPath_negJumpTime_ne_top_iff_unit hm R j).mpr hj)
  unfold rawSwitchJoinedPath
  simp only [switchTrees, ht]
  rw [movingUnitTreePath_assembleDrivers_congr _ _ _ _ _ hl]

/-- At each selected raw split the joined cell test has the stopped-history
product law. The live gate enables the inactive-row congruence in the
stopped-history identity. -/
theorem lintegral_firstRetainedRawSplit_joinedPath
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (D₀ : DrivingArray)
    {θ x q b : ℝ} (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (hb : 0 < b) (e : ℕ → JumpCutIndex) (n D : ℕ) (speed : ℝ≥0)
    (f : CadlagPath (cutoffAddresses (D + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    let d (w : Ω) := drivingArray hξ w []
    let H (w : Ω) := jumpCutHistory (e n) (d w).1
    let E := {w | firstLiveJump e n (d w) ∧ FirstRetainedRawSplit x b (H w).1 (H w).2.1}
    let M := μ.map (drivingArray hξ)
    let F (z : SelectedSwitchRows) := if SwitchTaggedLive (1 - θ) hx z.1 then
      f (rawSwitchJoinedPath θ speed D hx b z) else 0
    (∫⁻ w in E, F (H w, originalSwitchTrees (1 - θ) hx D₀ (e n) (d w)
      (fun j u => drivingArray hξ w (u ++ [j]))) ∂μ) =
      ∫⁻ z, F z ∂(((μ.restrict E).map H).prod (M.prod (M.prod (Measure.infinitePi fun _ : ℕ => M)))) := by
  intro d H E M F
  have hF : Measurable F := (hf.comp (measurable_rawSwitchJoinedPath _ _ _ hx b)).ite
    (measurable_fst (measurableSet_switchTaggedLive _ hx)) measurable_const
  apply lintegral_firstRetainedRawSplit_switchTrees hξ D₀ hx hq hneg hb e n hF
  intro H R A A' h
  by_cases hgate : SwitchTaggedLive (1 - θ) hx H
  · simp only [F, hgate, ite_true]
    rw [rawSwitchJoinedPath_switchTrees_congr θ speed D hx b H R hgate h]
  · simp only [F, hgate, ite_false]

/-- On the selected retained split the joined path with the original
restart rows equals the chronological binary cell path. -/
theorem rawSwitchJoinedPath_eq_cellBinaryReadout
    (A D₀ : DrivingArray) (i : JumpCutIndex) {θ x b p : ℝ} {speed : ℝ≥0}
    (hx : 0 < x) (hb : 0 < b) (hp : 0 ≤ p) (hv : 0 < speed) (D : ℕ) :
    let α := 1 - θ
    let ξ (u : Ulam) := (A u).1.1
    let ζ (u : Ulam) := (A u).2
    let d := A []
    let H := jumpCutHistory i d.1
    let τ := switchAge α x H
    let g := cell α x ξ ζ []
    let U := originalSwitchTrees α hx D₀ i d (fun j u => A (u ++ [j]))
    jumpCut i d.1.1 < d.2 → jumpPowerSum g p ⊤ ≠ ⊤ →
    IsCadlag g → (∀ j : ℕ, ξ [j] 0 = 0) → (∀ j : ℕ, 0 < ζ [j]) →
    (∀ t, (retainedBirths α x b ξ ζ t).Finite) →
    WatchRetainedSplit b b g τ → (∀ s < τ, ¬ WatchRetainedSplit b b g s) →
    RawUnitGood α (b / switchMass x H) U.1 →
    RawUnitGood α (b / switchBirthSize α hx H) U.2.1 →
    rawSwitchJoinedPath θ speed D hx b (H, U) =
      CadlagPath.ofFun (fun t (a : cutoffAddresses (D + 1)) => cellBinaryReadout α x b ξ ζ (speed * t) a.val) := by
  intro α ξ ζ d H τ g U hl hpow hg hzero hlife hfin hsplit hfirst hmother hdaughter
  have hB (bit : Bool) (t : ℝ≥0) :
      let m := if bit then switchBirthSize α hx H else switchMass x H
      let S := if bit then U.2.1 else U.1
      (retainedBirths α 1 (b / m) (fun u => (S u).1.1) (fun u => (S u).2) t).Finite := by
    cases bit
    · exact finite_retainedBirths (hmother.2.subset fun _ ⟨s, _, hlt⟩ => ⟨s, hlt⟩)
    · exact finite_retainedBirths (hdaughter.2.subset fun _ ⟨s, _, hlt⟩ => ⟨s, hlt⟩)
  have he := cellBinaryReadout_eq_scaled_originalSwitchTrees A D₀ i (α := α) hx hb hp hv
    hl hpow hg hzero hlife hfin hsplit hfirst hB
  have hstop : watchRetainedStop b b g = (τ : ℝ≥0∞) := by
    apply watchRetainedStop_eq_of_first_split hsplit
    exact hfirst
  have hroot (t : ℝ≥0) :
      (rawSplitParent α speed hx H).2.2.2 t =
        if ((speed * t : ℝ≥0) : ℝ≥0∞) < watchRetainedStop b b g then g (speed * t) else 0 := by
    rw [hstop]
    change (if speed * t < τ then (switchPrefix α hx H).1 (speed * t) else 0) = _
    by_cases h : speed * t < τ
    · rw [ite_eq_left h, ite_eq_left (ENNReal.coe_lt_coe.mpr h)]
      have he := congrFun (switchPrefix_jumpCutHistory (α := α) hx i d hl) (speed * t)
      change _ = motherPath α x d (min (speed * t) τ) at he
      rw [min_eq_left h.le] at he
      exact he
    · rw [ite_eq_right h, ite_eq_right (fun hs => h (ENNReal.coe_lt_coe.mp hs))]
  have hpoint (t : ℝ≥0) (a : cutoffAddresses (D + 1)) :
      rawSwitchJoinedPath θ speed D hx b (H, U) t a =
        cellBinaryReadout α x b ξ ζ (speed * t) a.val := by
    obtain ⟨z, rfl⟩ := (cutoffAddresses_succ_equiv D).symm.surjective a
    have Hread := he t ((cutoffAddresses_succ_equiv D).symm z).val
    change joinedRestartReadout θ D _ t _ = _
    cases z with
    | none =>
      rw [cutoffAddresses_succ_equiv_symm_none_val] at Hread
      simp only [joinedRestartReadout, Equiv.apply_symm_apply, cutoffAddresses_succ_equiv_symm_none_val]
      change (rawSplitParent α speed hx H).2.2.2 t = _
      exact (hroot t).trans Hread.symm
    | some z =>
      obtain ⟨bit, j⟩ := z
      simp only [joinedRestartReadout, Equiv.apply_symm_apply, cutoffAddresses_succ_equiv_symm_some_val] at Hread ⊢
      have hage : (rawSplitParent (1 - θ) speed hx H).2.1 = τ / speed := rfl
      have hflag : (rawSplitParent (1 - θ) speed hx H).1 = true := rfl
      simp only [hflag, hage, ite_true]
      have hbranch : fromBirthPath (τ / speed) (restartAgePath θ D
          (rawSplitParent α speed hx H,
            movingUnitTreePath α speed D (U.1, b / switchMass x H),
            movingUnitTreePath α speed D (U.2.1, b / switchBirthSize α hx H)) bit) t j =
          fromBirthPath (τ / speed) (fun s a =>
            let m := if bit then switchBirthSize α hx H else switchMass x H
            let V := if bit then U.2.1 else U.1
            m * cellBinaryReadout α 1 (b / m) (fun u => (V u).1.1) (fun u => (V u).2)
              (speed * ((m ^ α).toNNReal * s)) a.val) t j := by
        unfold fromBirthPath
        split
        · cases bit
          · unfold restartAgePath
            rw [show (rawSplitParent α speed hx H).2.2.1 false = switchMass x H from rfl]
            simp only [Bool.false_eq_true, ite_false, Pi.smul_apply, smul_eq_mul, movingUnitTreePath,
              dite_eq_left hmother]
            rfl
          · unfold restartAgePath
            rw [show (rawSplitParent α speed hx H).2.2.1 true = switchBirthSize α hx H from rfl]
            simp only [ite_true, Pi.smul_apply, smul_eq_mul, movingUnitTreePath, dite_eq_left hdaughter]
            rfl
        · rfl
      rw [hbranch]
      simpa only [fromBirthPath, ite_apply, Pi.zero_apply] using Hread.symm
  have heq : ⇑(rawSwitchJoinedPath θ speed D hx b (H, U)) =
      fun t (a : cutoffAddresses (D + 1)) => cellBinaryReadout α x b ξ ζ (speed * t) a.val :=
    funext fun t => funext (hpoint t)
  rw [← heq, CadlagPath.ofFun_coe]

/-- The restarted cell observation law in unit-mass units, with the
external time factor kept fixed across the induction. -/
@[expose] noncomputable def unitRestartObservationLaw (θ : ℝ) (speed : ℝ≥0) (D : ℕ)
    (M : Measure DrivingArray) [IsProbabilityMeasure M] (b : ℝ) :
    ProbabilityMeasure (CadlagPath (cutoffAddresses D → ℝ) × Unit) :=
  ProbabilityMeasure.map ⟨M, inferInstance⟩ (fun A => (movingUnitTreePath (1 - θ) speed D (A, b), ()))

theorem measurePreserving_unitRestartObservationLaw
    (θ : ℝ) (speed : ℝ≥0) (D : ℕ) (M : Measure DrivingArray) [IsProbabilityMeasure M] (b : ℝ) :
    MeasurePreserving (fun A => (movingUnitTreePath (1 - θ) speed D (A, b), ())) M
      (unitRestartObservationLaw θ speed D M b : Measure (CadlagPath (cutoffAddresses D → ℝ) × Unit)) :=
  ⟨((measurable_movingUnitTreePath _ speed D).comp
    (measurable_id.prodMk measurable_const)).prodMk measurable_const, rfl⟩

/-- On a cutoff regular almost surely, the gated Borel observation has
the actual chronological cell law. -/
theorem unitRestartObservationLaw_eq_jointLaw
    (θ : ℝ) (speed : ℝ≥0) (D : ℕ) (M : Measure DrivingArray) [IsProbabilityMeasure M] (b : ℝ)
    (h : ∀ᵐ A ∂M, RawUnitGood (1 - θ) b A) :
    unitRestartObservationLaw θ speed D M b =
      jointLaw M (fun A t (a : cutoffAddresses D) =>
        cellBinaryReadout (1 - θ) 1 b (fun u => (A u).1.1) (fun u => (A u).2) (speed * t) a.val)
        (fun _ => ()) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_jointLaw]
  change M.map (fun A => (movingUnitTreePath (1 - θ) speed D (A, b), ())) = _
  apply Measure.map_congr
  filter_upwards [h] with A hA
  apply Prod.ext
  · have H : movingUnitTreePath (1 - θ) speed D (A, b) =
        regularUnitTreePath (1 - θ) speed D ⟨(A, b), hA⟩ := dite_eq_left hA
    change movingUnitTreePath (1 - θ) speed D (A, b) = CadlagPath.ofFun _
    rw [H]
    exact (CadlagPath.ofFun_coe (regularUnitTreePath (1 - θ) speed D ⟨(A, b), hA⟩)).symm
  · rfl

/-- The measured unit-tree readout represents the cell path on the
original driver space at every almost-sure regular cutoff. -/
theorem unitRestartObservationLaw_eq_cell_jointLaw
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (θ : ℝ) (speed : ℝ≥0) (D : ℕ) (b : ℝ)
    (h : ∀ᵐ A ∂μ.map (drivingArray hξ), RawUnitGood (1 - θ) b A) :
    unitRestartObservationLaw θ speed D (μ.map (drivingArray hξ)) b =
      jointLaw μ (fun w t (a : cutoffAddresses D) =>
        cellBinaryReadout (1 - θ) 1 b (ξ w) (ζ w) (speed * t) a.val) (fun _ => ()) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_jointLaw]
  let F (A : DrivingArray) := (movingUnitTreePath (1 - θ) speed D (A, b), ())
  have hF : Measurable F := ((measurable_movingUnitTreePath _ _ _).comp
    (measurable_id.prodMk measurable_const)).prodMk measurable_const
  change (μ.map (drivingArray hξ)).map F = _
  rw [Measure.map_map hF (measurable_drivingArray hξ)]
  apply Measure.map_congr
  filter_upwards [ae_of_ae_map (measurable_drivingArray hξ).aemeasurable h] with w hw
  apply Prod.ext
  · change movingUnitTreePath (1 - θ) speed D (drivingArray hξ w, b) = CadlagPath.ofFun _
    rw [movingUnitTreePath, dite_eq_left hw]
    exact (CadlagPath.ofFun_coe (regularUnitTreePath (1 - θ) speed D ⟨_, hw⟩)).symm
  · rfl

theorem aePath_cellBinaryReadout_of_rawUnitGood
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (θ : ℝ) (speed : ℝ≥0) (D : ℕ) (b : ℝ)
    (h : ∀ᵐ A ∂μ.map (drivingArray hξ), RawUnitGood (1 - θ) b A) :
    AEPath μ (fun w t (a : cutoffAddresses D) =>
      cellBinaryReadout (1 - θ) 1 b (ξ w) (ζ w) (speed * t) a.val) := by
  let F (w : Ω) := movingUnitTreePath (1 - θ) speed D (drivingArray hξ w, b)
  have hF : Measurable F := (measurable_movingUnitTreePath _ _ _).comp
    ((measurable_drivingArray hξ).prodMk measurable_const)
  have he : ∀ᵐ w ∂μ, ∀ t (a : cutoffAddresses D),
      F w t a = cellBinaryReadout (1 - θ) 1 b (ξ w) (ζ w) (speed * t) a.val := by
    filter_upwards [ae_of_ae_map (measurable_drivingArray hξ).aemeasurable h] with w hw t a
    unfold F movingUnitTreePath
    rw [dite_eq_left hw]
    rfl
  refine ⟨fun t => ((CadlagPath.measurable_eval t).comp hF).aemeasurable.congr
    (he.mono fun _ hw => funext (hw t)), he.mono fun w hw => ?_⟩
  have H := funext fun t => funext (hw t)
  change IsCadlag (fun t (a : cutoffAddresses D) => cellBinaryReadout (1 - θ) 1 b (ξ w) (ζ w) (speed * t) a.val)
  rw [← H]
  exact (F w).isCadlag

/-- The expected test of an active joined observation is measurable
in the stopped history, including both moving child cutoffs. -/
theorem measurable_lintegral_unitRestartJoin
    (θ : ℝ) (speed : ℝ≥0) (D : ℕ) {x : ℝ} (hx : 0 < x) (b : ℝ)
    (M : Measure DrivingArray) [IsProbabilityMeasure M]
    {f : CadlagPath (cutoffAddresses (D + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun H : ℝ≥0 × DLoc =>
      ∫⁻ z : (CadlagPath (cutoffAddresses D → ℝ) × Unit) ×
                (CadlagPath (cutoffAddresses D → ℝ) × Unit),
        f (joinedRestartPath θ D (rawSplitParent (1 - θ) speed hx H, z.1.1, z.2.1))
        ∂((unitRestartObservationLaw θ speed D M (b / switchMass x H) : Measure _).prod
          (unitRestartObservationLaw θ speed D M (b / switchBirthSize (1 - θ) hx H) : Measure _))) := by
  let V (H : ℝ≥0 × DLoc) := fun z : (CadlagPath (cutoffAddresses D → ℝ) × Unit) ×
                (CadlagPath (cutoffAddresses D → ℝ) × Unit) =>
    f (joinedRestartPath θ D (rawSplitParent (1 - θ) speed hx H, z.1.1, z.2.1))
  have hV (H : ℝ≥0 × DLoc) : Measurable (V H) := hf.comp
    ((measurable_joinedRestartPath θ D).comp
      (measurable_const.prodMk (measurable_fst.fst.prodMk measurable_snd.fst)))
  let I (H : ℝ≥0 × DLoc) (Z : DrivingArray × DrivingArray) :=
    (H, Z.1, Z.2, fun _ : ℕ => Z.1)
  have hI : Measurable (fun z : (ℝ≥0 × DLoc) × (DrivingArray × DrivingArray) => I z.1 z.2) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk
      (measurable_snd.snd.prodMk (Measurable.of_eval fun _ => measurable_snd.fst)))
  have ht (H : ℝ≥0 × DLoc) := ((measurePreserving_unitRestartObservationLaw θ speed D M
    (b / switchMass x H)).prod (measurePreserving_unitRestartObservationLaw θ speed D M
      (b / switchBirthSize (1 - θ) hx H))).lintegral_comp (hV H)
  have hm := Measurable.lintegral_prod_right' (ν := M.prod M)
    ((hf.comp (measurable_rawSwitchJoinedPath θ speed D hx b)).comp hI)
  convert hm using 1
  funext H
  exact (ht H).symm

/-- After pushing the two independent raw arrays to their paths, the
stopped cell law is an integral of the same conditional join as on the
map side. -/
theorem lintegral_rawSwitchJoinedPath_restartObservationLaw
    {μ : Measure (ℝ≥0 × DLoc)} [SFinite μ] (M : Measure DrivingArray) [IsProbabilityMeasure M]
    (θ : ℝ) (speed : ℝ≥0) (D : ℕ) {x : ℝ} (hx : 0 < x) (b : ℝ)
    (f : CadlagPath (cutoffAddresses (D + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    let G (H : ℝ≥0 × DLoc) := if SwitchTaggedLive (1 - θ) hx H then 1 else (0 : ℝ≥0∞)
    let L (H : ℝ≥0 × DLoc) := unitRestartObservationLaw θ speed D M (b / switchMass x H)
    let R (H : ℝ≥0 × DLoc) := unitRestartObservationLaw θ speed D M (b / switchBirthSize (1 - θ) hx H)
    (∫⁻ z : SelectedSwitchRows, G z.1 * f (rawSwitchJoinedPath θ speed D hx b z)
        ∂(μ.prod (M.prod (M.prod (Measure.infinitePi fun _ : ℕ => M))))) =
      ∫⁻ H, G H * ∫⁻ z : (CadlagPath (cutoffAddresses D → ℝ) × Unit) ×
                (CadlagPath (cutoffAddresses D → ℝ) × Unit),
          f (joinedRestartPath θ D (rawSplitParent (1 - θ) speed hx H, z.1.1, z.2.1))
        ∂((L H : Measure _).prod (R H : Measure _)) ∂μ := by
  intro G L R
  have hG : Measurable G := measurable_const.ite (measurableSet_switchTaggedLive _ hx)
    measurable_const
  have hF : Measurable (fun z : SelectedSwitchRows => G z.1 * f (rawSwitchJoinedPath θ speed D hx b z)) :=
    (hG.comp measurable_fst).mul (hf.comp (measurable_rawSwitchJoinedPath θ speed D hx b))
  rw [lintegral_prod _ hF.aemeasurable]
  apply lintegral_congr
  intro H
  let k := (1 - θ)
  let U (z : DrivingArray × DrivingArray) := f (joinedRestartPath θ D
    (rawSplitParent k speed hx H, movingUnitTreePath k speed D (z.1, b / switchMass x H),
     movingUnitTreePath k speed D (z.2, b / switchBirthSize k hx H)))
  let V (z : (CadlagPath (cutoffAddresses D → ℝ) × Unit) ×
      (CadlagPath (cutoffAddresses D → ℝ) × Unit)) :=
    f (joinedRestartPath θ D (rawSplitParent k speed hx H, z.1.1, z.2.1))
  have hV : Measurable V := hf.comp ((measurable_joinedRestartPath θ D).comp
    (measurable_const.prodMk (measurable_fst.fst.prodMk measurable_snd.fst)))
  have hL := measurePreserving_unitRestartObservationLaw θ speed D M (b / switchMass x H)
  have hR := measurePreserving_unitRestartObservationLaw θ speed D M (b / switchBirthSize k hx H)
  have hproj : MeasurePreserving
      (fun z : DrivingArray × (DrivingArray × (ℕ → DrivingArray)) => (z.1, z.2.1))
      (M.prod (M.prod (Measure.infinitePi fun _ : ℕ => M))) (M.prod M) :=
    (MeasurePreserving.id M).prod (measurePreserving_fst (μ := M)
      (ν := Measure.infinitePi fun _ : ℕ => M))
  have hU : Measurable U := hV.comp (hL.prod hR).measurable
  have hGU : Measurable (fun z => G H * U z) := measurable_const.mul hU
  calc
    _ = ∫⁻ z, G H * U z ∂(M.prod M) := hproj.lintegral_comp hGU
    _ = G H * ∫⁻ z, U z ∂(M.prod M) := lintegral_const_mul _ hU
    _ = _ := congrArg (G H * ·) ((hL.prod hR).lintegral_comp hV)

/-- The selected chronological cell trajectory has the conditional
join law once the stopped code selects its first retained split and
the two original restart paths are regular. -/
theorem lintegral_cellBinaryReadout_on_selected_raw_split
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (D₀ : DrivingArray)
    {θ x q : ℝ} {b : ℝ≥0} (hx : 0 < x) (hq : c.IsRoot q) (hq0 : 0 ≤ q)
    (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) (hb : 0 < b)
    (e : ℕ → JumpCutIndex) (n D : ℕ) {speed : ℝ≥0} (hv : 0 < speed)
    (f : CadlagPath (cutoffAddresses (D + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    let α := 1 - θ
    let d (w : Ω) := drivingArray hξ w []
    let H (w : Ω) := jumpCutHistory (e n) (d w).1
    let E := {w | firstLiveJump e n (d w) ∧ FirstRetainedRawSplit x b (H w).1 (H w).2.1}
    let M := μ.map (drivingArray hξ)
    letI : IsProbabilityMeasure M := by
      let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
      infer_instance
    let U (w : Ω) := originalSwitchTrees α hx D₀ (e n) (d w) (fun j u => drivingArray hξ w (u ++ [j]))
    let g (w : Ω) := cell α x (ξ w) (ζ w) []
    let L (H : ℝ≥0 × DLoc) := unitRestartObservationLaw θ speed D M (b / switchMass x H)
    let R (H : ℝ≥0 × DLoc) := unitRestartObservationLaw θ speed D M (b / switchBirthSize α hx H)
    (∀ᵐ w ∂μ.restrict E,
      jumpPowerSum (g w) q ⊤ ≠ ⊤ ∧ IsCadlag (g w) ∧ (∀ j : ℕ, 0 < ζ w [j]) ∧
      (∀ t, (retainedBirths α x b (ξ w) (ζ w) t).Finite) ∧
      WatchRetainedSplit b b (g w) (switchAge α x (H w)) ∧
      (∀ t < switchAge α x (H w), ¬ WatchRetainedSplit b b (g w) t) ∧
      SwitchReadoutsGood α hx b (H w, U w)) →
    (∫⁻ w in E, f (CadlagPath.ofFun (fun t (a : cutoffAddresses (D + 1)) =>
      cellBinaryReadout α x b (ξ w) (ζ w) (speed * t) a.val)) ∂μ) =
      ∫⁻ h, (if SwitchTaggedLive α hx h then 1 else (0 : ℝ≥0∞)) *
        ∫⁻ z : (CadlagPath (cutoffAddresses D → ℝ) × Unit) ×
                (CadlagPath (cutoffAddresses D → ℝ) × Unit),
          f (joinedRestartPath θ D (rawSplitParent α speed hx h, z.1.1, z.2.1))
        ∂((L h : Measure _).prod (R h : Measure _)) ∂(μ.restrict E).map H := by
  intro α d H E M U g L R hw
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (μ.map (drivingArray hξ)))
  have hbR : 0 < (b : ℝ) := hb
  have hd : Measurable d := (measurable_pi_apply []).comp (measurable_drivingArray hξ)
  have hH : Measurable H := (measurable_jumpCutHistory (e n)).comp hd.fst
  have hE : MeasurableSet E := (hd (measurableSet_firstLiveJump e n)).inter
    (hH (measurableSet_firstRetainedRawSplit x hbR))
  let G (z : SelectedSwitchRows) := if SwitchTaggedLive α hx z.1 then
    f (rawSwitchJoinedPath θ speed D hx b z) else 0
  calc
    _ = ∫⁻ w in E, G (H w, U w) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hE, hw] with w he h
      obtain ⟨hp, hg, hl, hfin, hs, hfirst, hgood⟩ := h
      have hgate : SwitchTaggedLive α hx (H w) :=
        switchTaggedLive_of_firstRetainedRawSplit (α := α) hx hbR hq0 (e n) (d w) he.1.2 hp he.2
      have Hm := firstRetainedRawSplit_lt_switchMasses (α := α) hx hbR (H w) he.2
      obtain ⟨hleft, hright⟩ := hgood hgate
      rw [Real.toNNReal_of_nonneg (hbR.trans Hm.1).le] at hleft
      rw [Real.toNNReal_of_nonneg (hbR.trans Hm.2).le] at hright
      have H' := rawSwitchJoinedPath_eq_cellBinaryReadout (drivingArray hξ w) D₀ (e n)
        hx hbR hq0 hv D he.1.2 hp hg (fun j => (hξ.isDriver [j]).zero w)
        hl hfin hs hfirst hleft hright
      simp only [G, hgate, ite_true]
      exact congrArg f H'.symm
    _ = ∫⁻ z, G z ∂(((μ.restrict E).map H).prod
        (M.prod (M.prod (Measure.infinitePi fun _ : ℕ => M)))) :=
      lintegral_firstRetainedRawSplit_joinedPath hξ D₀ hx hq hneg hbR e n D speed f hf
    _ = _ := by
      have he (z : SelectedSwitchRows) : G z =
          (if SwitchTaggedLive α hx z.1 then 1 else (0 : ℝ≥0∞)) *
            f (rawSwitchJoinedPath θ speed D hx b z) := by
        by_cases h : SwitchTaggedLive α hx z.1 <;> simp only [G, h, ite_true, ite_false, one_mul, zero_mul]
      simp only [he]
      exact lintegral_rawSwitchJoinedPath_restartObservationLaw M θ speed D hx b f hf

end GrowthFragmentationMartingales.T68R
