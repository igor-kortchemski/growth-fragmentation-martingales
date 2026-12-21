/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.RawRestartDates

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.Xi
open BGW.Skorokhod (DLoc)
open scoped NNReal ENNReal Topology

namespace GrowthFragmentationMartingales.T68R

open N6 N21

private theorem rawCell_rightContinuous (α : ℝ) (A : DrivingArray) (u : Ulam) (t : ℝ≥0) :
    ContinuousWithinAt (cell α 1 (fun v => (A v).1.1) (fun v => (A v).2) u) (Ioi t) t := by
  rw [raw_cell_eq_cellProcess]
  exact N26.tendsto_cellProcess_nhdsGT (A u).1.2 t

theorem isCadlag_rawCellAt_of_age (α : ℝ) (A : DrivingArray) (u : Ulam)
    (h : IsCadlag (cell α 1 (fun v => (A v).1.1) (fun v => (A v).2) u)) :
    IsCadlag (cellAt α 1 (fun v => (A v).1.1) (fun v => (A v).2) u) := by
  let b := birthTime α 1 (fun v => (A v).1.1) (fun v => (A v).2) u
  by_cases hb : b = ⊤
  · have he : cellAt α 1 (fun v => (A v).1.1) (fun v => (A v).2) u = 0 := by
      funext t
      unfold cellAt
      rw [show birthTime α 1 (fun v => (A v).1.1) (fun v => (A v).2) u = ⊤ from hb,
        ite_eq_right ENNReal.coe_lt_top.not_ge]
      rfl
    rw [he]
    exact IsCadlag.const
  · have he : cellAt α 1 (fun v => (A v).1.1) (fun v => (A v).2) u =
        Corollary19Node.fromBirth b.toNNReal (cell α 1 (fun v => (A v).1.1) (fun v => (A v).2) u) := by
      funext t
      have ht : b ≤ (t : ℝ≥0∞) ↔ b.toNNReal ≤ t := by
        rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hb]
      unfold cellAt Corollary19Node.fromBirth
      exact if_congr ht rfl rfl
    rw [he]
    exact Corollary19Node.isCadlag_fromBirth _ h

/-- Ordinary unit-tree cutoff conditions in terms of age paths and
the labels ever above the inherited cutoff. -/
@[expose] def RawUnitGood (α b : ℝ) (A : DrivingArray) : Prop :=
  (∀ u, IsCadlag (cell α 1 (fun v => (A v).1.1) (fun v => (A v).2) u) ∧
    b ∉ rationalPrefixInfima (cell α 1 (fun v => (A v).1.1) (fun v => (A v).2) u)) ∧
  {u : Ulam | ∃ t, b < cellAt α 1 (fun v => (A v).1.1) (fun v => (A v).2) u t}.Finite

theorem RawUnitGood.restartReadoutRegular {α : ℝ} {b m : ℝ≥0} {A : DrivingArray}
    (h : RawUnitGood α ((b : ℝ) / m) A) :
    RestartReadoutRegular α b m A :=
  ⟨fun u => isCadlag_rawCellAt_of_age α A u (h.1 u).1, h.1,
    fun _ => finite_retainedBirths (h.2.subset fun _ ⟨t, _, ht⟩ => ⟨t, ht⟩)⟩

/-- The good-tree test is measurable with a varying inherited cutoff. -/
theorem measurableSet_rawUnitGood (α : ℝ) :
    MeasurableSet {p : DrivingArray × ℝ | RawUnitGood α p.2 p.1} := by
  obtain ⟨R, hR, hrec⟩ := exists_measurable_cadlag_recovery
  let E (u : Ulam) (A : DrivingArray) :=
    R (fun r : ℚ => cell α 1 (fun v => (A v).1.1) (fun v => (A v).2) u (Real.toNNReal r))
  have hE (u : Ulam) : Measurable (E u) :=
    hR.comp (Measurable.of_eval fun r : ℚ => measurable_raw_cellEval α u (Real.toNNReal r))
  let P (u : Ulam) (r : ℚ) := {p : DrivingArray × ℝ |
    (E u p.1).1 (Real.toNNReal r) = cell α 1 (fun v => (p.1 v).1.1) (fun v => (p.1 v).2) u (Real.toNNReal r)}
  have hP (u : Ulam) (r : ℚ) : MeasurableSet (P u r) :=
    measurableSet_eq_fun ((DLoc.measurable_eval _).comp ((hE u).comp measurable_fst))
      ((measurable_raw_cellEval α u _).comp measurable_fst)
  let Q (u : Ulam) (r : ℚ) := {p : DrivingArray × ℝ |
    sInf ((E u p.1).1 '' Iic (Real.toNNReal r)) ≠ p.2}
  have hQ (u : Ulam) (r : ℚ) : MeasurableSet (Q u r) :=
    (measurableSet_eq_fun ((measurable_dloc_prefixInf _).comp ((hE u).comp measurable_fst)) measurable_snd).compl
  let F (A : Finset Ulam) (u : Ulam) (r : ℚ) := {p : DrivingArray × ℝ |
    p.2 < cellAt α 1 (fun v => (p.1 v).1.1) (fun v => (p.1 v).2) u (Real.toNNReal r) → u ∈ A}
  have hF (A : Finset Ulam) (u : Ulam) (r : ℚ) : MeasurableSet (F A u r) := by
    by_cases h : u ∈ A
    · have he : F A u r = univ := by ext p; simp [F, h]
      rw [he]
      exact MeasurableSet.univ
    · have he : F A u r = {p | ¬ p.2 < cellAt α 1 (fun v => (p.1 v).1.1) (fun v => (p.1 v).2) u
          (Real.toNNReal r)} := by ext p; simp [F, h]
      rw [he]
      exact (measurableSet_lt measurable_snd ((measurable_raw_cellAtEval α u _).comp measurable_fst)).compl
  have he : {p : DrivingArray × ℝ | RawUnitGood α p.2 p.1} =
      (⋂ u, ⋂ r, P u r ∩ Q u r) ∩ ⋃ A : Finset Ulam, ⋂ u, ⋂ r, F A u r := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion]
    constructor
    · intro h
      have hEq (u : Ulam) : (E u p.1).1 = cell α 1 (fun v => (p.1 v).1.1) (fun v => (p.1 v).2) u :=
        congrArg Subtype.val (hrec ⟨_, (h.1 u).1⟩)
      refine ⟨fun u r => ⟨?_, ?_⟩, h.2.toFinset, ?_⟩
      · change (E u p.1).1 _ = _
        rw [hEq u]
      · change sInf ((E u p.1).1 '' Iic (Real.toNNReal r)) ≠ p.2
        rw [hEq u]
        exact fun hr => (h.1 u).2 ⟨r, hr⟩
      · intro u r hlt
        exact h.2.mem_toFinset.mpr ⟨Real.toNNReal r, hlt⟩
    · rintro ⟨hpq, A, hFin⟩
      have hEq (u : Ulam) : (E u p.1).1 = cell α 1 (fun v => (p.1 v).1.1) (fun v => (p.1 v).2) u :=
        eq_of_eval_rat_eq_of_rightContinuous (E u p.1).2.isRightContinuous (rawCell_rightContinuous α p.1 u)
          (fun r => (hpq u r).1)
      have hcad (u : Ulam) : IsCadlag (cell α 1 (fun v => (p.1 v).1.1) (fun v => (p.1 v).2) u) :=
        hEq u ▸ (E u p.1).2
      refine ⟨fun u => ⟨hcad u, ?_⟩, A.finite_toSet.subset ?_⟩
      · rintro ⟨r, hr⟩
        exact (hpq u r).2 (by rw [hEq u]; exact hr)
      · rintro u ⟨t, ht⟩
        have hRight := (isCadlag_rawCellAt_of_age α p.1 u (hcad u)).isRightContinuous t
        obtain ⟨s, hs, hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hRight.tendsto (Ioi_mem_nhds ht))
        obtain ⟨r, _, h₁, h₂⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).mp hs
        exact hFin u r (hh ⟨h₁, h₂⟩)
  rw [he]
  exact (MeasurableSet.iInter fun u => MeasurableSet.iInter fun r => (hP u r).inter (hQ u r)).inter
    (MeasurableSet.iUnion fun A => MeasurableSet.iInter fun u => MeasurableSet.iInter (hF A u))

/-- The two physical restart sizes extend the measurable good-tree
test to the switch rows. -/
@[expose] def SwitchReadoutsGood (α : ℝ) {x : ℝ} (hx : 0 < x)
    (b : ℝ≥0) (p : SelectedSwitchRows) : Prop :=
  SwitchTaggedLive α hx p.1 →
    RawUnitGood α ((b : ℝ) / (switchMass x p.1).toNNReal) p.2.1 ∧
    RawUnitGood α ((b : ℝ) / (switchBirthSize α hx p.1).toNNReal) p.2.2.1

theorem measurableSet_switchReadoutsGood {α x : ℝ} (hx : 0 < x) (b : ℝ≥0) :
    MeasurableSet {p | SwitchReadoutsGood α hx b p} := by
  let L (p : SelectedSwitchRows) := (p.2.1, (b : ℝ) / (switchMass x p.1).toNNReal)
  let R (p : SelectedSwitchRows) := (p.2.2.1, (b : ℝ) / (switchBirthSize α hx p.1).toNNReal)
  have he {f : SelectedSwitchRows → ℝ} (hf : Measurable f) :
      Measurable (fun p => (b : ℝ) / (f p).toNNReal) := measurable_const.div
    (measurable_coe_nnreal_real.comp (continuous_real_toNNReal.measurable.comp hf))
  have hL : Measurable L := measurable_snd.fst.prodMk (he ((measurable_switchMass x).comp measurable_fst))
  have hR : Measurable R := measurable_snd.snd.fst.prodMk
    (he ((measurable_switchBirthSize α hx).comp measurable_fst))
  have heq : {p | SwitchReadoutsGood α hx b p} =
      (Prod.fst ⁻¹' {H | SwitchTaggedLive α hx H})ᶜ ∪
        (L ⁻¹' {p | RawUnitGood α p.2 p.1}) ∩ (R ⁻¹' {p | RawUnitGood α p.2 p.1}) := by
    ext p
    simp only [SwitchReadoutsGood, mem_ofPred_eq, mem_compl_iff, mem_preimage, mem_union, mem_inter_iff,
      imp_iff_not_or, L, R]
  rw [heq]
  exact ((measurableSet_switchTaggedLive α hx).preimage measurable_fst).compl.union
    ((hL (measurableSet_rawUnitGood α)).inter (hR (measurableSet_rawUnitGood α)))

theorem switchReadoutsGood_switchTrees_congr {α x : ℝ} (hx : 0 < x) (b : ℝ≥0)
    (H : ℝ≥0 × DLoc) (R : KilledDriver) {D D' : SwitchSlot → DrivingArray}
    (h : ∀ k, switchActive (switchAge α x H) (switchPrefix α hx H).1
      (motherPath α (switchMass x H) R) k → D k = D' k) :
    SwitchReadoutsGood α hx b (H, switchTrees R D) ↔ SwitchReadoutsGood α hx b (H, switchTrees R D') := by
  by_cases hg : SwitchTaggedLive α hx H
  · have hD : (switchTrees R D).2.1 = (switchTrees R D').2.1 := h .tagged hg
    have hm : 0 < switchMass x H := mul_pos hx (Real.exp_pos _)
    have hlate (j : ℕ) (hj : negJumpTime (motherPath α 1 R) j ≠ ⊤) : D (.late j) = D' (.late j) :=
      h (.late j) ((motherPath_negJumpTime_ne_top_iff_unit hm R j).mpr hj)
    simp only [SwitchReadoutsGood, hg, true_implies, hD]
    change RawUnitGood α _ (assembleDrivers R (fun j => D (.late j))) ∧ _ ↔
      RawUnitGood α _ (assembleDrivers R (fun j => D' (.late j))) ∧ _
    simp only [RawUnitGood, cell_assembleDrivers_congr R hlate, cellAt_assembleDrivers_congr R hlate]
  · simp only [SwitchReadoutsGood, hg, false_implies]

/-- At the two random masses the raw good-tree conditions hold on
the selected history product with fresh ordinary trees. -/
theorem ae_switchReadoutsGood_product
    {W : Type*} [MeasurableSpace W] {μ : Measure W}
    {c : Characteristics} [NullSingletonClass c.levy]
    {ξ : W → Path} {ζ : W → ℝ≥0∞} (hξ : IsDriver c ξ ζ μ)
    (k : JumpCutIndex) {E : Set W} (hE : MeasurableSet E)
    (hlive : ∀ w ∈ E, jumpCut k (ξ w) < ζ w)
    {α x : ℝ} (hx : 0 < x) {b : ℝ≥0} (hb : 0 < b)
    (hraw : ∀ w ∈ E, let H := jumpCutHistory k (N4.driverPath hξ w)
      FirstRetainedRawSplit x b H.1 H.2.1)
    (M : Measure DrivingArray) [IsProbabilityMeasure M]
    (hM : ∀ᵐ A ∂M, (∀ u, IsCadlag (cell α 1 (fun v => (A v).1.1) (fun v => (A v).2) u)) ∧
      ∀ r > (0 : ℝ), {u : Ulam | ∃ t, r < cellAt α 1 (fun v => (A v).1.1) (fun v => (A v).2) u t}.Finite) :
    let H (w : W) := jumpCutHistory k (N4.driverPath hξ w)
    ∀ᵐ p ∂((μ.restrict E).map H).prod (M.prod (M.prod (Measure.infinitePi fun _ : ℕ => M))),
      SwitchReadoutsGood α hx b p := by
  intro H
  let V := DrivingArray × DrivingArray × (ℕ → DrivingArray)
  let σ : Measure V := M.prod (M.prod (Measure.infinitePi fun _ : ℕ => M))
  let ν := (μ.restrict E).map H
  let A (v : V) := v.1
  let B (v : V) := v.2.1
  have hA := (Measure.quasiMeasurePreserving_fst (μ := M) (ν := M.prod (Measure.infinitePi fun _ : ℕ => M))).ae hM
  have hB := ((Measure.quasiMeasurePreserving_fst (μ := M) (ν := Measure.infinitePi fun _ : ℕ => M)).comp
    (Measure.quasiMeasurePreserving_snd (μ := M))).ae hM
  choose F hF eF using fun u : Ulam => exists_measurable_cadlag_version
    (fun t => (measurable_raw_cellEval α u t).comp (measurable_fst : Measurable A))
    (hA.mono fun v hv => hv.1 u)
  choose G hG eG using fun u : Ulam => exists_measurable_cadlag_version
    (fun t => (measurable_raw_cellEval α u t).comp (measurable_snd.fst : Measurable B))
    (hB.mono fun v hv => hv.1 u)
  let K (i : Ulam × ℚ × Bool) (v : V) :=
    sInf ((if i.2.2 then (G i.1 v).1 else (F i.1 v).1) '' Iic (Real.toNNReal i.2.1))
  have hK (i : Ulam × ℚ × Bool) : Measurable (K i) := by
    obtain ⟨u, r, bit⟩ := i
    cases bit
    · exact (measurable_dloc_prefixInf _).comp (hF u)
    · exact (measurable_dloc_prefixInf _).comp (hG u)
  have hv := ae_stoppedHistory_prod_inherited_cutoff_avoid (σ := σ) hξ k hE hlive hx hb hK
  have hH : Measurable H := (measurable_jumpCutHistory k).comp (N4.measurable_driverPath hξ)
  have hR : ∀ᵐ h ∂ν, FirstRetainedRawSplit x b h.1 h.2.1 :=
    (ae_map_iff hH.aemeasurable (measurableSet_firstRetainedRawSplit x hb)).mpr ((ae_restrict_mem hE).mono hraw)
  filter_upwards [hv, (Measure.quasiMeasurePreserving_fst (ν := σ)).ae hR,
    (Measure.quasiMeasurePreserving_snd (μ := ν)).ae hA,
    (Measure.quasiMeasurePreserving_snd (μ := ν)).ae hB,
    (Measure.quasiMeasurePreserving_snd (μ := ν)).ae (ae_all_iff.mpr eF),
    (Measure.quasiMeasurePreserving_snd (μ := ν)).ae (ae_all_iff.mpr eG)] with p hp hr ha hb' hf hg
  intro hgate
  let a := stoppedHistoryMark p.1
  let P := (x * Real.exp a.1).toNNReal
  let m := ((P : ℝ) * Real.exp a.2).toNNReal
  obtain ⟨hneg, hM, hD⟩ := firstRetainedRawSplit_switchMasses (α := α) hx hb p.1 hr
  have hPr : (P : ℝ) = x * Real.exp a.1 := Real.coe_toNNReal _ (mul_pos hx (Real.exp_pos _)).le
  have hmrpos : 0 < (P : ℝ) * Real.exp a.2 := by rw [hPr]; exact mul_pos (mul_pos hx (Real.exp_pos _)) (Real.exp_pos _)
  have hmr : (m : ℝ) = (P : ℝ) * Real.exp a.2 := Real.coe_toNNReal _ hmrpos.le
  have hmP : m < P := NNReal.coe_lt_coe.mp (by
    rw [hmr, hPr]
    exact mul_lt_of_lt_one_right (mul_pos hx (Real.exp_pos _)) (Real.exp_lt_one_iff.mpr hneg))
  change RawUnitGood α _ (A p.2) ∧ RawUnitGood α _ (B p.2)
  have hM' : (switchMass x p.1).toNNReal = m := by rw [hM, Real.toNNReal_coe]
  have hD' : (switchBirthSize α hx p.1).toNNReal = P - m := by rw [hD, Real.toNNReal_coe]
  rw [hM', hD', NNReal.coe_sub hmP.le]
  have hmpos : 0 < (m : ℝ) := by rwa [hmr]
  refine ⟨⟨fun u => ⟨ha.1 u, ?_⟩, ha.2 _ (div_pos hb hmpos)⟩,
    ⟨fun u => ⟨hb'.1 u, ?_⟩, hb'.2 _ (div_pos hb (sub_pos.mpr hmP))⟩⟩
  · rintro ⟨r, hr⟩
    have H := (hp hneg (u, r, false)).1
    change (b : ℝ) / (x * Real.exp a.1 * Real.exp a.2) ≠ _ at H
    rw [← hPr, ← hmr] at H
    exact H (by simpa only [K, Bool.false_eq_true, ite_false, hf u, A, Function.comp_def] using hr.symm)
  · rintro ⟨r, hr⟩
    have H := (hp hneg (u, r, true)).2
    change (b : ℝ) / (x * Real.exp a.1 - x * Real.exp a.1 * Real.exp a.2) ≠ _ at H
    rw [← hPr, ← hmr] at H
    exact H (by simpa only [K, ite_true, hg u, B, Function.comp_def] using hr.symm)

/-- The selected original rows inherit the random-cutoff good-tree
conditions by the same active-row transfer as the candidate test. -/
theorem ae_firstRetainedRawSplit_switchReadoutsGood
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} [NullSingletonClass c.levy]
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (D₀ : DrivingArray)
    {α x q : ℝ} (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    {b : ℝ≥0} (hb : 0 < b) (e : ℕ → JumpCutIndex) (n : ℕ)
    (hM : ∀ᵐ A ∂μ.map (drivingArray hξ),
      (∀ u, IsCadlag (cell α 1 (fun v => (A v).1.1) (fun v => (A v).2) u)) ∧
        ∀ r > (0 : ℝ), {u : Ulam | ∃ t, r < cellAt α 1 (fun v => (A v).1.1) (fun v => (A v).2) u t}.Finite) :
    let d (w : Ω) := drivingArray hξ w []
    let H (w : Ω) := jumpCutHistory (e n) (d w).1
    let E := {w | firstLiveJump e n (d w) ∧ FirstRetainedRawSplit x b (H w).1 (H w).2.1}
    ∀ᵐ w ∂μ.restrict E, SwitchReadoutsGood α hx b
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
  have hA := measurableSet_switchReadoutsGood (α := α) hx b
  have ha := ae_switchReadoutsGood_product (hξ.isDriver []) (e n) hE hlive hx hb hraw M hM
  exact ae_mem_firstRetainedRawSplit_of_switch_product hξ D₀ hx hq hneg hb e n hA
    (fun H R _ _ h => switchReadoutsGood_switchTrees_congr hx b H R h) ha

/-- At each ordinary selected split the two original restart
readouts have disjoint discontinuities at positive ages. -/
theorem ae_firstRetainedRawSplit_restart_readouts_disjoint_of_unit
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} [NullSingletonClass c.levy]
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (D₀ : DrivingArray)
    {α x q : ℝ} (hα : α < 0) (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    {b : ℝ≥0} (hb : 0 < b) (e : ℕ → JumpCutIndex) (n : ℕ)
    (hpow : ∀ᵐ w ∂μ, jumpPowerSum (cell α x (ξ w) (ζ w) []) q ⊤ ≠ ⊤)
    (hM : ∀ᵐ A ∂μ.map (drivingArray hξ),
      (∀ u, IsCadlag (cell α 1 (fun v => (A v).1.1) (fun v => (A v).2) u)) ∧
        ∀ r > (0 : ℝ), {u : Ulam | ∃ t, r < cellAt α 1 (fun v => (A v).1.1) (fun v => (A v).2) u t}.Finite) :
    let d (w : Ω) := drivingArray hξ w []
    let H (w : Ω) := jumpCutHistory (e n) (d w).1
    let E := {w | firstLiveJump e n (d w) ∧ FirstRetainedRawSplit x b (H w).1 (H w).2.1}
    let U (w : Ω) := originalSwitchTrees α hx D₀ (e n) (d w) (fun j u => drivingArray hξ w (u ++ [j]))
    ∀ᵐ w ∂μ.restrict E,
      let m := (switchMass x (H w)).toNNReal
      let p := (switchBirthSize α hx (H w)).toNNReal
      ∀ t : ℝ≥0, 0 < t → ∀ u v : List Bool,
        ContinuousAt (fun s => cellBinaryReadout α (m : ℝ) b
          (fun j => ((U w).1 j).1.1) (fun j => ((U w).1 j).2) s u) t ∨
        ContinuousAt (fun s => cellBinaryReadout α (p : ℝ) b
          (fun j => ((U w).2.1 j).1.1) (fun j => ((U w).2.1 j).2) s v) t := by
  intro d H E U
  have hg := ae_firstRetainedRawSplit_switchReadoutsGood (α := α) hξ D₀ hx hq hneg hb e n hM
  have hs := ae_firstRetainedRawSplit_restart_readouts_disjoint hξ D₀ hα hx hq hneg hb e n hpow
  have hd : Measurable d := (measurable_pi_apply []).comp (measurable_drivingArray hξ)
  have hH : Measurable H := (measurable_jumpCutHistory (e n)).comp hd.fst
  have hE : MeasurableSet E := (hd (measurableSet_firstLiveJump e n)).inter
    (hH (measurableSet_firstRetainedRawSplit x hb))
  filter_upwards [hg, hs, ae_restrict_mem hE, ae_restrict_of_ae hpow] with w hw hd he hp
  have hgate := switchTaggedLive_of_firstRetainedRawSplit hx hb hq.1 (e n) (d w) he.1.2 hp he.2
  exact hd (hw hgate).1.restartReadoutRegular (hw hgate).2.restartReadoutRegular

/-- The ordinary driving-array law satisfies the unit-tree conditions
used in the selected-split separation theorem. -/
theorem ae_ordinary_rawUnit_components
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving cL ξ ζ μ) :
    ∀ᵐ A ∂μ.map (drivingArray hξ),
      (∀ u, IsCadlag (cell (1 - θ) 1 (fun v => (A v).1.1) (fun v => (A v).2) u)) ∧
      ∀ r > (0 : ℝ), {u : Ulam | ∃ t, r < cellAt (1 - θ) 1 (fun v => (A v).1.1) (fun v => (A v).2) u t}.Finite := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let α := 1 - θ
  have hhalf : 1 / 2 < θ := by linarith
  obtain ⟨c', hc', had, _⟩ := P52.exists_admissible_kappaTheta_cell ⟨hhalf, hq.2.2.2.2.1.le⟩
  have ha : cL.IsAdmissible (θ + 3 / 2) := (P66.kappaThetaCell_unique hhalf hL hc').symm ▸ had
  have hcad := (ae_ordinary_restart_candidate_conditions h66 hq hθ hL hξ).mono fun _ h => h.2.1
  obtain ⟨S, hS, havoid⟩ := exists_countable_badWatchCutoffs
    (fun u t => (measurable_cell_age_eval hξ α 1 u).comp (measurable_id.prodMk measurable_const)) hcad
  obtain ⟨b, hb, hlim⟩ := exists_cutoffSequence_avoiding hS
  have hB (n : ℕ) : ∀ᵐ A ∂μ.map (drivingArray hξ), RawUnitGood α (b n) A := by
    have hm : MeasurableSet {A | RawUnitGood α (b n) A} :=
      (measurable_id.prodMk measurable_const) (measurableSet_rawUnitGood α)
    apply (ae_map_iff (measurable_drivingArray hξ).aemeasurable hm).mpr
    filter_upwards [hcad, havoid (b n) (hb n).2,
      ae_finite_labels_ever_above hξ (α := α) ha zero_le_one (hb n).1.1] with w hc hr hf
    exact ⟨fun u => ⟨hc u, (hr u).1⟩, hf.subset fun u ⟨t, ht⟩ => ⟨t, ht.le⟩⟩
  filter_upwards [ae_all_iff.mpr hB] with A hA
  refine ⟨fun u => ((hA 0).1 u).1, ?_⟩
  intro r hr
  obtain ⟨n, hn⟩ := (hlim.eventually (Iio_mem_nhds hr)).exists
  exact (hA n).2.subset fun u ⟨t, ht⟩ => ⟨t, (mem_Iio.mp hn).trans ht⟩

end GrowthFragmentationMartingales.T68R
