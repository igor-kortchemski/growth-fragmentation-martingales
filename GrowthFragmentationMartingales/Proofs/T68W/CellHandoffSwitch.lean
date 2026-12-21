/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.CellHandoffReadout
public import GrowthFragmentationMartingales.Proofs.T68W.PointedCellSelection
public import GrowthFragmentationMartingales.Proofs.T68R.CellSplitReadout
public import GrowthFragmentationMartingales.Proofs.T68R.ConditionalCellJoin
public import GrowthFragmentationMartingales.Proofs.T68W.PointedHandoffJoin

public section

open Set MeasureTheory PlanarMapsGrowthFragmentations
open BGW.Skorokhod (DLoc)
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

open T68R N5 N6 N21

/-- At the raw handoff the actual binary readout continues at the
same address using the ordinary mother and all her future rows. -/
theorem cellBinaryReadout_at_raw_handoff
    (A D₀ : DrivingArray) (i : JumpCutIndex) {α x b p : ℝ}
    (hx : 0 < x) (hb : 0 < b) (hp : 0 ≤ p) :
    let ξ (u : Ulam) := (A u).1.1
    let ζ (u : Ulam) := (A u).2
    let d := A []
    let H := jumpCutHistory i d.1
    let τ := switchAge α x H
    let g := cell α x ξ ζ []
    let C := originalSwitchTrees α hx D₀ i d (fun j u => A (u ++ [j]))
    jumpCut i d.1.1 < d.2 → jumpPowerSum g p ⊤ ≠ ⊤ →
    (∀ j : ℕ, ξ [j] 0 = 0) → (∀ j : ℕ, 0 < ζ [j]) →
    (∀ t, (retainedBirths α x b ξ ζ t).Finite) →
    FirstRawTagHandoff x b H.1 H.2.1 →
    ∀ s a, cellBinaryReadout α x b ξ ζ (τ + s) a =
      cellBinaryReadout α (switchMass x H) b (fun u => (C.1 u).1.1) (fun u => (C.1 u).2) s a := by
  classical
  intro ξ ζ d H τ g C hl hpow hzero hlife hfin hraw s a
  obtain ⟨hprefix, hno⟩ : (∀ t ≤ τ, b < g t) ∧ (∀ t ≤ τ, ¬ WatchRetainedSplit b b g t) := by
    have hl' : ((jumpCut i d.1.1).toNNReal : ℝ≥0∞) < d.2 :=
      (ENNReal.coe_toNNReal (ne_top_of_lt hl)).symm ▸ hl
    have h := firstRawTagHandoff_physical_prefix (α := α) hb hx hl' hraw
    change (∀ t ≤ eventTime α x d.1.1 (jumpCut i d.1.1).toNNReal, b < g t) ∧
      (∀ t ≤ eventTime α x d.1.1 (jumpCut i d.1.1).toNNReal, ¬ WatchRetainedSplit b b g t) at h
    simpa only [τ, H, switchAge_jumpCutHistory] using h
  let R := jumpRestart i d
  let before := (switchPrefix α hx H).1
  let after := motherPath α (switchMass x H) R
  let D (j : ℕ) (u : Ulam) := A (u ++ [j])
  have hmass : g τ = switchMass x H := motherPath_switchAge hx i d hl
  have hpos : 0 < g τ := hb.trans (hprefix τ le_rfl)
  have hR : motherRestartDriver α x τ d = R := motherRestartDriver_eq_jumpRestart hx i d
  have hafter : restartedMother α x τ d = after := by
    unfold restartedMother
    change motherPath α (g τ) (motherRestartDriver α x τ d) = _
    rw [hmass, hR]
  have hcover (k : ℕ) (hk : (τ : ℝ≥0∞) < negJumpTime g k) (hk' : negJumpTime g k ≠ ⊤) :
      ∃ j, negJumpTime after j ≠ ⊤ ∧ futureRank α x τ d j = k := by
    obtain ⟨e, he⟩ := exists_equiv_restartedMother_ranks hx hp d hpos hpow
    obtain ⟨v, hv⟩ := negJumpTime_ne_top_iff.mp hk'
    have hv' : τ < v := by simpa only [negJumpTime_of_rank hv, ENNReal.coe_lt_coe] using hk
    let j := e.symm ⟨k, v, hv', hv⟩
    have hreal : negJumpTime (restartedMother α x τ d) j.val ≠ ⊤ :=
      negJumpTime_ne_top_iff.mpr j.property
    have hjk : (e j).val = k := congrArg Subtype.val (e.apply_symm_apply _)
    have hmatch := futureRank_selected_of_realized hx hp d hpos hpow hreal
    refine ⟨j.val, hafter ▸ hreal, rank_eq_of_time_eq (f := motherPath α x d) ?_ ?_⟩
    · rw [futureRank_spec hmatch.1]
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, hreal⟩
    · rw [futureRank_spec hmatch.1, ← (he j).1, hjk]
  let Y (u : Ulam) := (C.1 u).1.1
  let L (u : Ulam) := (C.1 u).2
  have hroot : C.1 [] = R := by simp [C, originalSwitchTrees, switchTrees, R]
  have hcell : cell α (g τ) Y L [] = after := by
    simp only [cell, Y, L, hroot, hmass, after, motherPath]
  have hcut : (N5.clockScale α x * τ : ℝ≥0∞) < lampertiTotal α (ξ []) (ζ []) :=
    (cellProcess_pos_iff (A []).1.2 hx τ).mp hpos
  have hclock :
      (clockCut (-α) (N5.clockScale α x * τ) (ξ [])).toNNReal =
        LampertiPath.inverseClock (-α) (ξ []) (N5.clockScale α x * τ) := by
    rw [clockCut, ite_eq_left (inverseClock_lt_lifetime (A []).1.2 hcut), ENNReal.toNNReal_coe]
  have hY : Y [] = TailAtomless.futurePath (ξ [])
      (LampertiPath.inverseClock (-α) (ξ []) (N5.clockScale α x * τ)) := by
    change (C.1 []).1.1 = _
    rw [hroot, ← hR, motherRestartDriver]
    change TailAtomless.futurePath (ξ []) _ = _
    rw [hclock]
  have hL : L [] = ζ [] - (LampertiPath.inverseClock (-α) (ξ []) (N5.clockScale α x * τ) : ℝ≥0) := by
    change (C.1 []).2 = _
    rw [hroot, ← hR, motherRestartDriver]
    change ζ [] - ((clockCut (-α) (N5.clockScale α x * τ) (ξ [])).toNNReal : ℝ≥0∞) = _
    rw [hclock]
  have hmatch (k : ℕ) (hk : negJumpTime (cell α (g τ) Y L []) k ≠ ⊤) :
      (∀ u, Y (u ++ [k]) = ξ (u ++ [futureRank α x τ d k])) ∧
        (∀ u, L (u ++ [k]) = ζ (u ++ [futureRank α x τ d k])) ∧
        negJumpSize (cell α (g τ) Y L []) k = negJumpSize g (futureRank α x τ d k) ∧
        negJumpTime g (futureRank α x τ d k) =
          (τ : ℝ≥0∞) + negJumpTime (cell α (g τ) Y L []) k := by
    have hk' : negJumpTime (restartedMother α x τ d) k ≠ ⊤ := (hcell.trans hafter.symm) ▸ hk
    have hrow (u : Ulam) :
        C.1 (u ++ [k]) = A (u ++ [futureRank α x τ d k]) := by
      simp only [C, originalSwitchTrees, switchTrees, assembleDrivers_append]
      change (selectSwitchRows D₀ τ before after (negJumpTime g) D (.late k)) u = _
      rw [← hafter]
      exact congrFun (selectSwitchRows_late D₀ D hx hp d before hpos hpow hk') u
    obtain ⟨hsel, hsz⟩ := futureRank_selected_of_realized hx hp d hpos hpow hk'
    refine ⟨fun u => congrArg (fun z : KilledDriver => z.1.1) (hrow u),
      fun u => congrArg Prod.snd (hrow u), ?_, ?_⟩
    · rw [hcell, ← hafter]
      exact hsz.symm
    · rw [hcell, ← hafter]
      exact futureRank_spec hsel
  have hcellRead := cellBinaryReadout_at_same_address_mother (y := ξ) (ζ := ζ)
    (Y := Y) (L := L) (A []).1.2 hx hpos hprefix hY hL
    (hfin (τ + s)) hb (fun j => (A [j]).1.2) hzero hlife hno (futureRank α x τ d)
    hmatch (fun k hk hkn => by rw [hcell]; exact hcover k hk hkn) a
  have hmass' : cell α x ξ ζ [] τ = switchMass x H := hmass
  rw [← hmass']
  exact hcellRead

/-- The stopped physical prefix and surviving mass of the raw handoff. -/
@[expose] noncomputable def rawHandoffParent (θ : ℝ) (speed : ℝ≥0) {x : ℝ} (hx : 0 < x)
    (H : ℝ≥0 × DLoc) : HandoffParent :=
  ((rawSplitParent (1 - θ) speed hx H).2.1, switchMass x H,
    (rawSplitParent (1 - θ) speed hx H).2.2.2)

theorem measurable_rawHandoffParent (θ : ℝ) (speed : ℝ≥0) {x : ℝ} (hx : 0 < x) :
    Measurable (rawHandoffParent θ speed hx) :=
  ((measurable_rawSplitParent (1 - θ) speed hx).snd.fst).prodMk
    ((measurable_switchMass x).prodMk (measurable_rawSplitParent (1 - θ) speed hx).snd.snd.snd)

/-- The scaled observation of the original cell system agrees with
the measurable same-address join at every finite depth. -/
theorem cellBinaryReadout_eq_joinedHandoffPath
    (A D₀ : DrivingArray) (i : JumpCutIndex) {θ x b p : ℝ} {speed : ℝ≥0}
    (hx : 0 < x) (hb : 0 < b) (hp : 0 ≤ p) (hv : 0 < speed) (D : ℕ) :
    let α := 1 - θ
    let ξ (u : Ulam) := (A u).1.1
    let ζ (u : Ulam) := (A u).2
    let d := A []
    let H := jumpCutHistory i d.1
    let g := cell α x ξ ζ []
    let C := (originalSwitchTrees α hx D₀ i d (fun j u => A (u ++ [j]))).1
    let m := switchMass x H
    jumpCut i d.1.1 < d.2 → jumpPowerSum g p ⊤ ≠ ⊤ →
    IsCadlag g → (∀ j : ℕ, ξ [j] 0 = 0) → (∀ j : ℕ, 0 < ζ [j]) →
    (∀ t, (retainedBirths α x b ξ ζ t).Finite) →
    FirstRawTagHandoff x b H.1 H.2.1 → RawUnitGood α (b / m) C →
    ∀ t (a : cutoffAddresses D),
      cellBinaryReadout α x b ξ ζ (speed * t) a.val =
        joinedHandoffPath θ D (rawHandoffParent θ speed hx H,
          movingUnitTreePath α speed D (C, b / m)) t a := by
  intro α ξ ζ d H g C m hl hpow hg hzero hlife hfin hraw hgood t a
  let τ := switchAge α x H
  let P := rawHandoffParent θ speed hx H
  have hP : P.1 = τ / speed := rfl
  have hm : 0 < m := mul_pos hx (Real.exp_pos _)
  have hc : ∀ j : ℕ, IsCadlag (ξ [j]) := fun j => (A [j]).1.2
  obtain ⟨hprefix, hno⟩ : (∀ t ≤ τ, b < g t) ∧ (∀ t ≤ τ, ¬ WatchRetainedSplit b b g t) := by
    have hl' : ((jumpCut i d.1.1).toNNReal : ℝ≥0∞) < d.2 :=
      (ENNReal.coe_toNNReal (ne_top_of_lt hl)).symm ▸ hl
    have h := firstRawTagHandoff_physical_prefix (α := α) hb hx hl' hraw
    change (∀ t ≤ eventTime α x d.1.1 (jumpCut i d.1.1).toNNReal, b < g t) ∧
      (∀ t ≤ eventTime α x d.1.1 (jumpCut i d.1.1).toNNReal, ¬ WatchRetainedSplit b b g t) at h
    simpa only [τ, H, switchAge_jumpCutHistory] using h
  have hdate : P.1 ≤ t ↔ τ ≤ speed * t := by
    rw [hP, div_le_iff₀ hv, mul_comm t speed]
  rw [joinedHandoffPath_apply]
  by_cases ht : P.1 ≤ t
  · have hs := hdate.mp ht
    have hpz : (rawHandoffParent θ speed hx H).2.2 t = 0 := by
      change (if speed * t < τ then _ else 0) = 0
      rw [ite_eq_right hs.not_gt]
    rw [hpz, ite_self, zero_add, ite_eq_left ht]
    have htime : speed * (t - P.1) = speed * t - τ := by
      rw [hP, mul_tsub, mul_comm speed (τ / speed), div_mul_cancel₀ _ hv.ne']
    have hactual := cellBinaryReadout_at_raw_handoff A D₀ i hx hb hp hl hpow hzero hlife hfin hraw
      (speed * t - τ) a.val
    rw [add_tsub_cancel_of_le hs] at hactual
    have hfin' (s : ℝ≥0) : (retainedBirths α 1 (b / m)
        (fun v => (C v).1.1) (fun v => (C v).2) s).Finite :=
      finite_retainedBirths (hgood.2.subset fun _ ⟨v, _, hlt⟩ => ⟨v, hlt⟩)
    have hscale := cellBinaryReadout_scale α 1 b hm (fun v => (C v).1.1) (fun v => (C v).2)
      (speed * t - τ) (hfin' _) a.val
    rw [hactual]
    change cellBinaryReadout α m b (fun v => (C v).1.1) (fun v => (C v).2) (speed * t - τ) a.val =
      m * movingUnitTreePath α speed D (C, b / m) ((m ^ α).toNNReal * (t - P.1)) a
    rw [movingUnitTreePath, dite_eq_left hgood]
    change _ = m * cellBinaryReadout α 1 (b / m) (fun v => (C v).1.1) (fun v => (C v).2)
      (speed * ((m ^ α).toNNReal * (t - P.1))) a.val
    rw [mul_left_comm speed, htime]
    simpa only [mul_one] using hscale
  · have hs : speed * t < τ := lt_of_not_ge (hdate.not.mp ht)
    rw [ite_eq_right ht, add_zero]
    by_cases ha : a.val = []
    · rw [ite_eq_left ha, ha, cellBinaryReadout_root_eq_watchRetainedStop hb hp hpow hg hc hzero hlife (hfin _),
        ite_eq_left ((lt_watchRetainedStop_iff hg hb _).mpr
          ⟨fun s hst => hprefix s (hst.trans hs.le), fun s hst => hno s (hst.trans hs.le)⟩)]
      change g (speed * t) = if speed * t < τ then (switchPrefix α hx H).1 (speed * t) else 0
      rw [ite_eq_left hs, show H = jumpCutHistory i d.1 from rfl, switchPrefix_jumpCutHistory hx i d hl]
      change g (speed * t) = motherPath α x d (min (speed * t) τ)
      rw [min_eq_left hs.le]
      rfl
    · rw [ite_eq_right ha]
      exact cellBinaryReadout_eq_zero_off_root_of_no_watchRetainedSplit hb hp hpow hc hzero hlife
        (fun s hst => hno s (hst.trans hs.le)) ha

theorem unitPath_handoff_rows_congr (α : ℝ) (speed : ℝ≥0) (D : ℕ) {b : ℝ}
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

/-- On the handoff the continuing mother has the ordinary binary
readout law at the inherited cutoff ratio. The weighting acts on
the stopped history, and the discarded tagged subtree integrates out. -/
theorem lintegral_taggedRawHandoff_unitMother
    {E : Type} [MeasurableSpace E] {μ : Measure E} {ξ : E → Path} {ζ : E → ℝ≥0∞}
    {c : Characteristics} (hξ : IsDriver c ξ ζ μ) (D₀ : DrivingArray) {α q : ℝ} (x : PositiveMass)
    (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (e : ℕ → JumpCutIndex) (n D : ℕ) (speed : ℝ≥0) {b : ℝ} (hb : 0 < b)
    {F : (ℝ≥0 × DLoc) × CadlagPath (cutoffAddresses D → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    let M := Measure.infinitePi (fun _ : Ulam => μ)
    let h := isCellDriving_iidTree hξ
    let H (w : Ulam → E) := jumpCutHistory (e n) (drivingArray h w []).1
    let U := {w : Ulam → E | firstLiveJump e n (drivingArray h w [])}
    let M' := M.map (drivingArray h)
    let A := {w : ℝ≥0 × DLoc | FirstRawTagHandoff x.1 b w.1 w.2.1}
    let G := taggedRootCutData hξ α x.2 D₀ (e n)
    let Y (H : ℝ≥0 × DLoc) (R : DrivingArray) :=
      movingUnitTreePath α speed D (R, b / switchMass x.1 H)
    (∫⁻ p in taggedRootCutEvent hξ α x.1 e n ∩ (fun p => (G p).1.1) ⁻¹' A,
      F ((G p).1.1, Y (G p).1.1 (G p).1.2.1) ∂reassembledTilt hξ α x hq hneg) =
      (ENNReal.ofReal (x.1 ^ q))⁻¹ *
        ∫⁻ H in A, switchBirthWeight α q x.2 H * (∫⁻ R, F (H, Y H R) ∂M')
          ∂((M.restrict U).map H) := by
  intro M h H U M' A G Y
  let T := tiltedTreeKernel hξ α hq hneg ⟨1, one_pos⟩
  let I := Measure.infinitePi fun _ : ℕ => M'
  let : IsProbabilityMeasure μ := hξ.isProbabilityMeasure
  let : IsProbabilityMeasure M' := inferInstanceAs (IsProbabilityMeasure (M.map (drivingArray h)))
  let : IsProbabilityMeasure T :=
    (isMarkovKernel_tiltedTreeKernel hξ α hq hneg).isProbabilityMeasure ⟨1, one_pos⟩
  let test (z : ((ℝ≥0 × DLoc) × OrdinarySwitchRows) × TaggedTree E) :=
    F (z.1.1, Y z.1.1 z.1.2.1)
  have hy : Measurable (fun z : (ℝ≥0 × DLoc) × DrivingArray => Y z.1 z.2) :=
    (measurable_movingUnitTreePath α speed D).comp
      (measurable_snd.prodMk (measurable_const.div ((measurable_switchMass x.1).comp measurable_fst)))
  have ht : Measurable test :=
    hF.comp (measurable_fst.fst.prodMk (hy.comp (measurable_fst.fst.prodMk measurable_fst.snd.fst)))
  have hrows (H : ℝ≥0 × DLoc) (R : KilledDriver) (D₁ D₂ : SwitchSlot → DrivingArray)
      (he : ∀ k, switchActive (switchAge α x.1 H) (switchPrefix α x.2 H).1
        (motherPath α (switchMass x.1 H) R) k → D₁ k = D₂ k)
      (p : TaggedTree E) :
      test ((H, ((switchTrees R D₁).1, (switchTrees R D₁).2.2)), p) =
      test ((H, ((switchTrees R D₂).1, (switchTrees R D₂).2.2)), p) := by
    have hm : 0 < switchMass x.1 H := mul_pos x.2 (Real.exp_pos _)
    change F (H, movingUnitTreePath α speed D
        (assembleDrivers R (fun j => D₁ (.late j)), b / switchMass x.1 H)) =
      F (H, movingUnitTreePath α speed D
        (assembleDrivers R (fun j => D₂ (.late j)), b / switchMass x.1 H))
    rw [unitPath_handoff_rows_congr α speed D R (fun j hj =>
      he (.late j) ((motherPath_negJumpTime_ne_top_iff_unit hm R j).mpr hj))]
  have hw := lintegral_taggedRootCut_reassembledTilt_on_handoff hξ D₀ x hq hneg e n hb ht hrows
  refine hw.trans (congrArg ((ENNReal.ofReal (x.1 ^ q))⁻¹ * ·) (lintegral_congr fun t => ?_))
  apply congrArg (switchBirthWeight α q x.2 t * ·)
  let f (z : DrivingArray) := F (t, Y t z)
  have hf : Measurable f := hF.comp (measurable_const.prodMk
    (hy.comp (measurable_const.prodMk measurable_id)))
  change (∫⁻ z : OrdinarySwitchRows × TaggedTree E, f z.1.1 ∂((M'.prod I).prod T)) =
    ∫⁻ z, f z ∂M'
  calc
    _ = ∫⁻ z : OrdinarySwitchRows, f z.1 ∂M'.prod I :=
      (measurePreserving_fst (μ := M'.prod I) (ν := T)).lintegral_comp (hf.comp measurable_fst)
    _ = _ := (measurePreserving_fst (μ := M') (ν := I)).lintegral_comp hf

/-- The continuous tests of the same-address join use the ordinary
unit-mother restart kernel conditional on the raw handoff history. -/
theorem lintegral_taggedRawHandoff_joinedPath
    {E : Type} [MeasurableSpace E] {μ : Measure E} {ξ : E → Path} {ζ : E → ℝ≥0∞}
    {c : Characteristics} (hξ : IsDriver c ξ ζ μ) (D₀ : DrivingArray) {θ q : ℝ} (x : PositiveMass)
    (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (e : ℕ → JumpCutIndex) (n D : ℕ) (speed : ℝ≥0) {b : ℝ} (hb : 0 < b)
    {F : CadlagPath (cutoffAddresses D → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    let α := 1 - θ
    let M := Measure.infinitePi (fun _ : Ulam => μ)
    let h := isCellDriving_iidTree hξ
    let H (w : Ulam → E) := jumpCutHistory (e n) (drivingArray h w []).1
    let U := {w : Ulam → E | firstLiveJump e n (drivingArray h w [])}
    let M' := M.map (drivingArray h)
    let A := {w : ℝ≥0 × DLoc | FirstRawTagHandoff x.1 b w.1 w.2.1}
    let G := taggedRootCutData hξ α x.2 D₀ (e n)
    let J (H : ℝ≥0 × DLoc) (R : DrivingArray) :=
      joinedHandoffPath θ D (rawHandoffParent θ speed x.2 H,
        movingUnitTreePath α speed D (R, b / switchMass x.1 H))
    (∫⁻ p in taggedRootCutEvent hξ α x.1 e n ∩ (fun p => (G p).1.1) ⁻¹' A,
      F (J (G p).1.1 (G p).1.2.1) ∂reassembledTilt hξ α x hq hneg) =
      (ENNReal.ofReal (x.1 ^ q))⁻¹ *
        ∫⁻ H in A, switchBirthWeight α q x.2 H * (∫⁻ R, F (J H R) ∂M')
          ∂((M.restrict U).map H) := by
  let test (z : (ℝ≥0 × DLoc) × CadlagPath (cutoffAddresses D → ℝ)) :=
    F (joinedHandoffPath θ D (rawHandoffParent θ speed x.2 z.1, z.2))
  have htest : Measurable test :=
    hF.comp ((measurable_joinedHandoffPath θ D).comp
      (((measurable_rawHandoffParent θ speed x.2).comp measurable_fst).prodMk measurable_snd))
  exact lintegral_taggedRawHandoff_unitMother hξ D₀ x hq hneg e n D speed hb htest

/-- The expected test after a same-address handoff is measurable in the
stopped history and uses the ordinary unit restart law. -/
theorem measurable_lintegral_unitHandoff
    (θ : ℝ) (speed : ℝ≥0) (D : ℕ) {x : ℝ} (hx : 0 < x) (b : ℝ)
    (M : Measure DrivingArray) [IsProbabilityMeasure M]
    {F : (ℝ≥0 × DLoc) × CadlagPath (cutoffAddresses D → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    Measurable (fun H : ℝ≥0 × DLoc =>
      ∫⁻ z : CadlagPath (cutoffAddresses D → ℝ) × Unit,
        F (H, joinedHandoffPath θ D (rawHandoffParent θ speed hx H, z.1))
        ∂(unitRestartObservationLaw θ speed D M (b / switchMass x H) : Measure _)) := by
  let J (z : (ℝ≥0 × DLoc) × DrivingArray) :=
    F (z.1, joinedHandoffPath θ D (rawHandoffParent θ speed hx z.1,
      movingUnitTreePath (1 - θ) speed D (z.2, b / switchMass x z.1)))
  have hJ : Measurable J := hF.comp (measurable_fst.prodMk
    ((measurable_joinedHandoffPath θ D).comp
      (((measurable_rawHandoffParent θ speed hx).comp measurable_fst).prodMk
        ((measurable_movingUnitTreePath _ speed D).comp
          (measurable_snd.prodMk (measurable_const.div ((measurable_switchMass x).comp measurable_fst)))))))
  convert hJ.lintegral_prod_right' (ν := M) using 1
  funext H
  symm
  have hg : Measurable (fun z : CadlagPath (cutoffAddresses D → ℝ) × Unit =>
      F (H, joinedHandoffPath θ D (rawHandoffParent θ speed hx H, z.1))) :=
    hF.comp (measurable_const.prodMk
      ((measurable_joinedHandoffPath θ D).comp (measurable_const.prodMk measurable_fst)))
  exact (measurePreserving_unitRestartObservationLaw θ speed D M (b / switchMass x H)).lintegral_comp hg

/-- The actual chronological binary observation, jointly with the
selected history, has the one-mother conditional restart law on a tagged
handoff cylinder. -/
theorem lintegral_cellBinaryReadout_on_selected_raw_handoff
    {E : Type} [MeasurableSpace E] {μ : Measure E} {ξ : E → Path} {ζ : E → ℝ≥0∞}
    {c : Characteristics} (hξ : IsDriver c ξ ζ μ) (D₀ : DrivingArray) {θ q : ℝ}
    (x : PositiveMass) (hq : c.IsRoot q) (hq0 : 0 ≤ q)
    (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (e : ℕ → JumpCutIndex) (n D : ℕ) {speed : ℝ≥0} (hv : 0 < speed)
    {b : ℝ} (hb : 0 < b)
    {F : (ℝ≥0 × DLoc) × CadlagPath (cutoffAddresses D → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    let α := 1 - θ
    let M := Measure.infinitePi (fun _ : Ulam => μ)
    let h := isCellDriving_iidTree hξ
    let H (w : Ulam → E) := jumpCutHistory (e n) (drivingArray h w []).1
    let U := {w : Ulam → E | firstLiveJump e n (drivingArray h w [])}
    let M' := M.map (drivingArray h)
    letI : IsProbabilityMeasure M' := by
      let : IsProbabilityMeasure μ := hξ.isProbabilityMeasure
      infer_instance
    let A := {w : ℝ≥0 × DLoc | FirstRawTagHandoff x.1 b w.1 w.2.1}
    let G := taggedRootCutData hξ α x.2 D₀ (e n)
    let S := taggedRootCutEvent hξ α x.1 e n ∩ (fun p => (G p).1.1) ⁻¹' A
    let μT := reassembledTilt hξ α x hq hneg
    let g (p : TaggedTree E) := cell α x.1 (ξ ∘ p.1) (ζ ∘ p.1) []
    let L (H : ℝ≥0 × DLoc) := unitRestartObservationLaw θ speed D M' (b / switchMass x.1 H)
    (∀ᵐ p ∂μT.restrict S,
      jumpPowerSum (g p) q ⊤ ≠ ⊤ ∧ IsCadlag (g p) ∧ (∀ j : ℕ, 0 < ζ (p.1 [j])) ∧
        (∀ t, (retainedBirths α x.1 b (ξ ∘ p.1) (ζ ∘ p.1) t).Finite) ∧
        RawUnitGood α (b / switchMass x.1 (G p).1.1) (G p).1.2.1) →
    (∫⁻ p in S, F ((G p).1.1, CadlagPath.ofFun (fun t (a : cutoffAddresses D) =>
      cellBinaryReadout α x.1 b (ξ ∘ p.1) (ζ ∘ p.1) (speed * t) a.val)) ∂μT) =
      (ENNReal.ofReal (x.1 ^ q))⁻¹ *
        ∫⁻ H in A, switchBirthWeight α q x.2 H *
          (∫⁻ z : CadlagPath (cutoffAddresses D → ℝ) × Unit,
            F (H, joinedHandoffPath θ D (rawHandoffParent θ speed x.2 H, z.1)) ∂(L H : Measure _))
          ∂((M.restrict U).map H) := by
  intro α M h H U M' A G S μT g L hgood
  let : IsProbabilityMeasure μ := hξ.isProbabilityMeasure
  let : IsProbabilityMeasure M' := inferInstanceAs (IsProbabilityMeasure (M.map (drivingArray h)))
  let J (H : ℝ≥0 × DLoc) (z : CadlagPath (cutoffAddresses D → ℝ)) :=
    F (H, joinedHandoffPath θ D (rawHandoffParent θ speed x.2 H, z))
  have hJ : Measurable (fun p : (ℝ≥0 × DLoc) × CadlagPath (cutoffAddresses D → ℝ) => J p.1 p.2) :=
    hF.comp (measurable_fst.prodMk ((measurable_joinedHandoffPath θ D).comp
      (((measurable_rawHandoffParent θ speed x.2).comp measurable_fst).prodMk measurable_snd)))
  have hS : MeasurableSet S := (measurableSet_taggedRootCutEvent hξ α x.1 e n).inter
    (((measurable_taggedRootCutData hξ α x.2 D₀ (e n)).fst.fst)
      (measurableSet_firstRawTagHandoff x.1 hb))
  calc
    _ = ∫⁻ p in S, J (G p).1.1
        (movingUnitTreePath α speed D ((G p).1.2.1, b / switchMass x.1 (G p).1.1)) ∂μT := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hS, hgood] with p hp hg
      obtain ⟨hpow, hcad, hlife, hfin, hregular⟩ := hg
      have hpath := cellBinaryReadout_eq_joinedHandoffPath (drivingArray h p.1) D₀ (e n) x.2 hb
        hq0 hv D hp.1.1.2 hpow hcad (fun j => hξ.zero (p.1 [j])) hlife hfin hp.2 hregular
      let V := joinedHandoffPath θ D (rawHandoffParent θ speed x.2 (G p).1.1,
        movingUnitTreePath α speed D ((G p).1.2.1, b / switchMass x.1 (G p).1.1))
      have he : (fun t (a : cutoffAddresses D) =>
          cellBinaryReadout α x.1 b (ξ ∘ p.1) (ζ ∘ p.1) (speed * t) a.val) = ⇑V :=
        funext fun t => funext (hpath t)
      change F ((G p).1.1, CadlagPath.ofFun _) = F ((G p).1.1, V)
      rw [he, CadlagPath.ofFun_coe]
    _ = (ENNReal.ofReal (x.1 ^ q))⁻¹ *
        ∫⁻ H in A, switchBirthWeight α q x.2 H *
          (∫⁻ R, J H (movingUnitTreePath α speed D (R, b / switchMass x.1 H)) ∂M')
          ∂((M.restrict U).map H) :=
      lintegral_taggedRawHandoff_unitMother hξ D₀ x hq hneg e n D speed hb hJ
    _ = _ := by
      congr 1
      apply lintegral_congr
      intro H
      congr 1
      have htest : Measurable (fun z : CadlagPath (cutoffAddresses D → ℝ) × Unit => J H z.1) :=
        hJ.comp (measurable_const.prodMk measurable_fst)
      exact (measurePreserving_unitRestartObservationLaw θ speed D M' (b / switchMass x.1 H)).lintegral_comp htest

/-- The selected ordinary mother at a handoff has a cutoff ratio in
the moving range, outside any prescribed countable exceptional set. -/
theorem ae_stoppedHistory_handoff_cutoff_admissible
    {W : Type*} [MeasurableSpace W] {μ : Measure W} {c : Characteristics}
    [NullSingletonClass c.levy] {ξ : W → Path} {ζ : W → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (k : JumpCutIndex) {U : Set W} (hU : MeasurableSet U)
    (hlive : ∀ w ∈ U, jumpCut k (ξ w) < ζ w)
    {x b : ℝ} (hx : 0 < x) (hb : 0 < b) {B : Set ℝ} (hB : B.Countable) :
    let H (w : W) := jumpCutHistory k (N4.driverPath hξ w)
    ∀ᵐ h ∂((μ.restrict U).map H).restrict {v | FirstRawTagHandoff x b v.1 v.2.1},
      b / switchMass x h ∈ Ioo (0 : ℝ) 1 \ B := by
  intro H
  have ha := ae_stoppedHistory_inherited_cutoff_avoid hξ k hU hlive hx hb hB
  filter_upwards [ae_restrict_of_ae ha, ae_restrict_mem (measurableSet_firstRawTagHandoff x hb)]
    with h he hh
  have hdrop := hh.1.1
  have hneg : (stoppedHistoryMark h).2 < 0 := by
    change 0 < x * (Real.exp (Function.leftLim h.2.1 h.1) - Real.exp (h.2.1 h.1)) at hdrop
    exact sub_neg.mpr (Real.exp_lt_exp.mp (sub_pos.mp (pos_of_mul_pos_right hdrop hx.le)))
  have heq : x * Real.exp (stoppedHistoryMark h).1 * Real.exp (stoppedHistoryMark h).2 =
      switchMass x h := by
    change x * Real.exp (Function.leftLim h.2.1 h.1) *
      Real.exp (h.2.1 h.1 - Function.leftLim h.2.1 h.1) = x * Real.exp (h.2.1 h.1)
    rw [mul_assoc, ← Real.exp_add, add_sub_cancel]
  have hmass : b < switchMass x h := by
    obtain ⟨η, hη, hkeep⟩ := hh.2.1
    exact (lt_add_of_pos_right _ hη).trans_le (hkeep h.1 le_rfl)
  have hmass₀ := hb.trans hmass
  exact ⟨⟨div_pos hb hmass₀, (div_lt_one hmass₀).mpr hmass⟩, heq ▸ (he hneg).1⟩

/-- A countable exceptional set for ordinary children is avoided on
each selected tagged handoff cylinder. The ordinary child readout has
its cutoff regularity there. -/
theorem ae_taggedRawHandoff_good
    {E : Type} [MeasurableSpace E] {μ : Measure E} {ξ : E → Path} {ζ : E → ℝ≥0∞}
    {c : Characteristics} [NullSingletonClass c.levy]
    (hξ : IsDriver c ξ ζ μ) (D₀ : DrivingArray) {α q : ℝ}
    (x : PositiveMass) (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (e : ℕ → JumpCutIndex) (n : ℕ) {b : ℝ} (hb : 0 < b)
    {B : Set ℝ} (hB : B.Countable)
    (hgood : ∀ r ∈ Ioo (0 : ℝ) 1 \ B,
      ∀ᵐ A ∂(Measure.infinitePi (fun _ : Ulam => μ)).map
        (drivingArray (isCellDriving_iidTree hξ)), RawUnitGood α r A) :
    let A := {w : ℝ≥0 × DLoc | FirstRawTagHandoff x.1 b w.1 w.2.1}
    let G := taggedRootCutData hξ α x.2 D₀ (e n)
    let S := taggedRootCutEvent hξ α x.1 e n ∩ (fun p => (G p).1.1) ⁻¹' A
    ∀ᵐ p ∂(reassembledTilt hξ α x hq hneg).restrict S,
      b / switchMass x.1 (G p).1.1 ∈ Ioo (0 : ℝ) 1 \ B ∧
        RawUnitGood α (b / switchMass x.1 (G p).1.1) (G p).1.2.1 := by
  intro A G S
  let M := Measure.infinitePi (fun _ : Ulam => μ)
  let h := isCellDriving_iidTree hξ
  let d (w : Ulam → E) := drivingArray h w []
  let H (w : Ulam → E) := jumpCutHistory (e n) (d w).1
  let U := {w : Ulam → E | firstLiveJump e n (d w)}
  let M' := M.map (drivingArray h)
  let I := Measure.infinitePi fun _ : ℕ => M'
  let T := tiltedTreeKernel hξ α hq hneg ⟨1, one_pos⟩
  let μT := reassembledTilt hξ α x hq hneg
  let : IsProbabilityMeasure μ := hξ.isProbabilityMeasure
  let : IsProbabilityMeasure M' := inferInstanceAs (IsProbabilityMeasure (M.map (drivingArray h)))
  let : IsProbabilityMeasure T :=
    (isMarkovKernel_tiltedTreeKernel hξ α hq hneg).isProbabilityMeasure ⟨1, one_pos⟩
  let r (H : ℝ≥0 × DLoc) := b / switchMass x.1 H
  let K := Ioo (0 : ℝ) 1 \ B
  let F (z : ((ℝ≥0 × DLoc) × OrdinarySwitchRows) × TaggedTree E) :=
    if r z.1.1 ∈ K ∧ RawUnitGood α (r z.1.1) z.1.2.1 then (0 : ℝ≥0∞) else 1
  have hr : Measurable r := measurable_const.div (measurable_switchMass x.1)
  have hP : MeasurableSet {z : ((ℝ≥0 × DLoc) × OrdinarySwitchRows) × TaggedTree E |
      r z.1.1 ∈ K ∧ RawUnitGood α (r z.1.1) z.1.2.1} :=
    ((hr.comp measurable_fst.fst) (measurableSet_Ioo.diff hB.measurableSet)).inter
      ((measurable_fst.snd.fst.prodMk (hr.comp measurable_fst.fst)) (measurableSet_rawUnitGood α))
  have hF : Measurable F := measurable_const.ite hP measurable_const
  have hrows (H : ℝ≥0 × DLoc) (R : KilledDriver) (D D' : SwitchSlot → DrivingArray)
      (he : ∀ k, switchActive (switchAge α x.1 H) (switchPrefix α x.2 H).1
        (motherPath α (switchMass x.1 H) R) k → D k = D' k) (p : TaggedTree E) :
      F ((H, ((switchTrees R D).1, (switchTrees R D).2.2)), p) =
        F ((H, ((switchTrees R D').1, (switchTrees R D').2.2)), p) := by
    have hm : 0 < switchMass x.1 H := mul_pos x.2 (Real.exp_pos _)
    have hlate (j : ℕ) (hj : negJumpTime (motherPath α 1 R) j ≠ ⊤) : D (.late j) = D' (.late j) :=
      he (.late j) ((motherPath_negJumpTime_ne_top_iff_unit hm R j).mpr hj)
    have hEq : RawUnitGood α (r H) (switchTrees R D).1 ↔
        RawUnitGood α (r H) (switchTrees R D').1 := by
      simp only [switchTrees, RawUnitGood, cell_assembleDrivers_congr R hlate,
        cellAt_assembleDrivers_congr R hlate]
    exact if_congr (and_congr_right (fun _ => hEq)) rfl rfl
  have hf := lintegral_taggedRootCut_reassembledTilt_on_handoff hξ D₀ x hq hneg e n hb hF hrows
  have hU : MeasurableSet U := ((measurable_pi_apply []).comp (measurable_drivingArray h))
    (measurableSet_firstLiveJump e n)
  have havoid : ∀ᵐ H ∂((M.restrict U).map H).restrict A, r H ∈ K :=
    ae_stoppedHistory_handoff_cutoff_admissible (h.isDriver []) (e n) hU
      (fun w hw => hw.2) x.2 hb hB
  have hz : (∫⁻ p in S, F (G p) ∂μT) = 0 := by
    change (∫⁻ p in S, F (G p) ∂μT) = _ at hf
    rw [hf]
    apply mul_eq_zero_of_right
    calc
      _ = ∫⁻ _ : ℝ≥0 × DLoc, 0 ∂((M.restrict U).map H).restrict A := by
        apply lintegral_congr_ae
        filter_upwards [havoid] with h hh
        apply mul_eq_zero_of_right
        change (∫⁻ p : OrdinarySwitchRows × TaggedTree E, F ((h, p.1), p.2) ∂((M'.prod I).prod T)) = 0
        apply (lintegral_eq_zero_iff ((hF.comp ((measurable_const.prodMk measurable_fst).prodMk
          measurable_snd)))).2
        have hQ := ((Measure.quasiMeasurePreserving_fst (μ := M') (ν := I)).comp
          (Measure.quasiMeasurePreserving_fst (μ := M'.prod I) (ν := T))).ae (hgood (r h) hh)
        filter_upwards [hQ] with p hp
        exact ite_eq_left ⟨hh, hp⟩
      _ = 0 := lintegral_zero
  have hF' := hF.comp (measurable_taggedRootCutData hξ α x.2 D₀ (e n))
  filter_upwards [(lintegral_eq_zero_iff hF').1 hz] with p hp
  by_contra hn
  change (if _ then (0 : ℝ≥0∞) else 1) = 0 at hp
  rw [ite_eq_right hn] at hp
  exact one_ne_zero hp

/-- The selected continuous handoff code reads the activation age,
surviving ordinary mass, and erased tagged prefix of the same-address
parent. -/
theorem exists_rawHandoffParent_of_firstTaggedHandoff
    (A : DrivingArray) (e : ℕ → JumpCutIndex) (he : Function.Surjective e)
    {θ x b : ℝ} (hx : 0 < x) (hb : 0 < b) (leaf : ℕ → ℕ) {speed : ℝ≥0}
    (hv : 0 < speed) :
    let α := 1 - θ
    let y (u : Ulam) := (A u).1.1
    let ζ (u : Ulam) := (A u).2
    let f := cell α x y ζ []
    let g (t : ℝ≥0) := (taggedPath α x y ζ leaf t).1
    (∀ u, y u 0 = 0) → (∀ j : ℕ, 0 < ζ [j]) →
    (∀ k, birthTime α x y ζ (leafAncestor leaf k) ≠ ⊤) →
    IsCadlag f → IsCadlag g →
    (∀ t, 0 < negJump f t → negJump f t < f t) →
    b ∉ rationalPrefixInfima f →
    ∀ t : ℝ≥0, watchRetainedStop b b g = (t : ℝ≥0∞) →
      0 < g t → g t ≤ b → b < drop g t →
      ∃ n,
        let H := jumpCutHistory (e n) (A []).1
        let P := rawHandoffParent θ speed hx H
        firstLiveJump e n (A []) ∧ FirstRawTagHandoff x b H.1 H.2.1 ∧
          negJumpTime f (leaf 0) = (t : ℝ≥0∞) ∧
          P.1 = t / speed ∧ P.2.1 = drop g t ∧
          ∀ s, P.2.2 s = if s < t / speed then g (speed * s) else 0 := by
  intro α y ζ f g hzero hlife hfin hroot hg hstrict hreg t hstop hpos hsmall hside
  obtain ⟨n,hl,hraw,hage,hn⟩ := exists_rawCode_of_firstTaggedHandoff A e he
    hx hb leaf hzero hlife hfin hroot hg hstrict hreg t hstop hpos hsmall hside
  let H := jumpCutHistory (e n) (A []).1
  let P := rawHandoffParent θ speed hx H
  have hy (u : Ulam) : IsCadlag (y u) := (A u).1.2
  have hB := first_tagged_handoff_eq_first_switch hb hy hzero hfin hlife hroot hstrict
    t hstop hpos hsmall hside
  obtain ⟨hprefix,_,hmass,_⟩ := taggedRoot_first_switch_readout hy hzero hfin hlife hroot t hB
  refine ⟨n,hl,hraw,hn,?_,?_,?_⟩
  · change switchAge α x H / speed = t / speed
    rw [hage]
  · change switchMass x H = drop g t
    rw [hmass, ← hage]
    exact (motherPath_switchAge hx (e n) (A []) hl.2).symm
  · intro s
    have hs : s < t / speed ↔ speed * s < t := by rw [lt_div_iff₀ hv,mul_comm]
    change (if speed * s < switchAge α x H then (switchPrefix α hx H).1 (speed * s) else 0) =
      if s < t / speed then g (speed * s) else 0
    rw [hage]
    by_cases h : speed * s < t
    · rw [ite_eq_left h, ite_eq_left (hs.mpr h), show H = jumpCutHistory (e n) (A []).1 from rfl,
        switchPrefix_jumpCutHistory hx (e n) (A []) hl.2]
      change motherPath α x (A []) (min (speed * s) (switchAge α x H)) = g (speed * s)
      rw [hage, min_eq_left h.le]
      exact (hprefix _ (hB.symm ▸ ENNReal.coe_lt_coe.mpr h)).symm
    · rw [ite_eq_right h, ite_eq_right (hs.not.mpr h)]

end GrowthFragmentationMartingales.T68W
