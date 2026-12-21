/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.PointedCellTerminal
public import GrowthFragmentationMartingales.Proofs.T68W.CellHandoffSwitch
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedLateSwitch
public import GrowthFragmentationMartingales.Proofs.T68R.ConditionalCellJoin

public section

open Set MeasureTheory PlanarMapsGrowthFragmentations
open BGW.Skorokhod (DLoc)
open scoped NNReal ENNReal Classical

namespace GrowthFragmentationMartingales.T68W

open T68R N5 N6 N21

/-- Select the actual raw successor history at the first retained tagged
split. The original leaf either takes the selected daughter at that
split or stays in the mother until a later switch. -/
theorem exists_rawSplitParent_of_firstTaggedSplit
    {E : Type} [MeasurableSpace E] {μ : Measure E} {ξ : E → Path} {ζ : E → ℝ≥0∞}
    {c : Characteristics} (hξ : IsDriver c ξ ζ μ) (e : ℕ → JumpCutIndex)
    (he : Function.Surjective e) (w : TaggedTree E)
    {θ x b : ℝ} (hx : 0 < x) (hb : 0 < b) {v : ℝ≥0} (hv : 0 < v) :
    let α := 1 - θ
    let y := ξ ∘ w.1
    let l := ζ ∘ w.1
    let f := cell α x y l []
    let G (s : ℝ≥0) := (taggedPath α x y l w.2 s).1
    let d : KilledDriver := (N4.driverPath hξ (w.1 []), l [])
    (∀ j : ℕ, 0 < l [j]) →
    (∀ k, birthTime α x y l (leafAncestor w.2 k) ≠ ⊤) →
    IsCadlag f → IsCadlag G →
    (∀ s, 0 < negJump f s → negJump f s < f s) →
    RegularWatchCutoff b f →
    ∀ t : ℝ≥0, watchRetainedStop b b G = (t : ℝ≥0∞) →
      WatchRetainedSplit b b G t →
      ∃ n,
        let H := jumpCutHistory (e n) d.1
        let P := rawSplitParent α v hx H
        firstLiveJump e n d ∧ FirstRetainedRawSplit x b H.1 H.2.1 ∧
        switchAge α x H = t ∧
        (w ∈ taggedRootCutEvent hξ α x e n ∨
          taggedDriverObservation hξ w ∈ taggedLateRootEvent α x e n) ∧
        P.2.1 = t / v ∧ P.2.2.1 false = f t ∧ P.2.2.1 true = drop f t ∧
        (∀ s, P.2.2.2 s = if s < t / v then G (v*s) else 0) := by
  intro α y l f G d hlife hfin hroot hG hstrict hreg t hstop hsplit
  have hy (u : Ulam) : IsCadlag (y u) := hξ.cadlag _
  have hzero (u : Ulam) : y u 0 = 0 := hξ.zero _
  obtain ⟨hs,hfirst,hprefix,_⟩ := first_tagged_retained_split_eq_physical
    hb hy hzero hfin hlife hroot hstrict hG t hstop hsplit
  have ht₀ : 0 < t := by
    by_contra! h
    have H := hs.1
    rw [le_antisymm h bot_le,drop,leftLim_eq_of_isBot isBot_zero,sub_self] at H
    exact hb.not_gt H
  obtain ⟨n,hl,hraw,hage⟩ := exists_rawCode_of_firstRetainedSplit hξ e he (w.1 [])
    hx hb ht₀ hroot hreg hs hfirst
  let H := jumpCutHistory (e n) d.1
  have ht : switchAge α x H = t := (switchAge_jumpCutHistory α x (e n) d.1).trans hage
  have hB : birthTime α x y l (leafAncestor w.2 1) = negJumpTime f (w.2 0) := by
    change birthTime α x y l [w.2 0] = negJumpTime f (w.2 0)
    simp only [birthTime,zero_add]
    rfl
  have htag := (first_tagged_stop_le_first_switch (b := b) (ℓ := w.2)
    hy hzero hfin hlife hroot hstrict).1
  change watchRetainedStop b b G ≤ birthTime α x y l (leafAncestor w.2 1) at htag
  rw [hstop,hB] at htag
  have hwhich : w ∈ taggedRootCutEvent hξ α x e n ∨
      taggedDriverObservation hξ w ∈ taggedLateRootEvent α x e n := by
    rcases htag.lt_or_eq with h | he'
    · exact .inr ⟨hl,ht.symm ▸ h,hB ▸ hfin 1⟩
    · exact .inl ⟨hl,ht.symm ▸ he'.symm⟩
  have hdrop : negJump f t = drop f t := by
    rw [negJump,ite_eq_left ⟨hb.trans (hs.2 t le_rfl),sub_pos.mp (hb.trans hs.1)⟩]
    rfl
  refine ⟨n,hl,hraw,ht,hwhich,?_,?_,?_,?_⟩
  · change switchAge α x H / v = t / v
    rw [ht]
  · change switchMass x H = f t
    rw [← ht]
    exact (motherPath_switchAge hx (e n) d hl.2).symm
  · change switchBirthSize α hx H = drop f t
    rw [show H = jumpCutHistory (e n) d.1 from rfl, switchBirthSize_jumpCutHistory hx (e n) d hl.2]
    change negJump f (switchAge α x H) = drop f t
    rw [ht]
    exact hdrop
  · intro s
    have hsv : s < t/v ↔ v*s < t := by rw [lt_div_iff₀ hv,mul_comm]
    change (if v*s < switchAge α x H then (switchPrefix α hx H).1 (v*s) else 0) =
      if s < t/v then G (v*s) else 0
    rw [ht]
    by_cases hlt : v*s < t
    · rw [ite_eq_left hlt,ite_eq_left (hsv.mpr hlt),show H = jumpCutHistory (e n) d.1 from rfl,
        switchPrefix_jumpCutHistory hx (e n) d hl.2]
      change f (min (v*s) (switchAge α x H)) = G (v*s)
      rw [ht,min_eq_left hlt.le]
      exact (hprefix _ hlt).symm
    · rw [ite_eq_right hlt,ite_eq_right (hsv.not.mpr hlt)]

/-- At the early split the tagged continuation row selected by the raw
switch is the actual subtree under the marked daughter. -/
theorem taggedRootCutData_switchTrees_eq
    {E : Type} [MeasurableSpace E] {μ : Measure E} {ξ : E → Path} {ζ : E → ℝ≥0∞}
    {c : Characteristics} (hξ : IsDriver c ξ ζ μ) (D₀ : DrivingArray) {α x : ℝ} (hx : 0 < x)
    (e : ℕ → JumpCutIndex) (n : ℕ) {w : TaggedTree E} (hw : w ∈ taggedRootCutEvent hξ α x e n) :
    let a := drivingArray (isCellDriving_iidTree hξ) w.1
    let G := taggedRootCutData hξ α hx D₀ (e n) w
    originalSwitchTrees α hx D₀ (e n) (a []) (fun j u => a (u ++ [j])) =
      (G.1.2.1, drivingArray (isCellDriving_iidTree hξ) G.2.1, G.1.2.2) := by
  intro a G
  let d := a []
  let H := jumpCutHistory (e n) d.1
  let D (j : ℕ) (u : Ulam) := a (u ++ [j])
  let C := originalSwitchTrees α hx D₀ (e n) d D
  have hc : C.2.1 = D (w.2 0) :=
    selectSwitchRows_tagged D₀ D (motherPath α x d) (switchPrefix α hx H).1
      (motherPath α (switchMass x H) (jumpRestart (e n) d)) hw.2
  exact Prod.ext rfl (Prod.ext hc rfl)

/-- Recover the chronological successor path from the early tagged
history, ordinary mother and marked daughter observations. -/
theorem rawEarlyTaggedSplitJoinedPath_eq_cellBinaryReadout
    {E : Type} [MeasurableSpace E] {μ : Measure E} {ξ : E → Path} {ζ : E → ℝ≥0∞}
    {c : Characteristics} (hξ : IsDriver c ξ ζ μ) (D₀ : DrivingArray) {θ x b q : ℝ}
    (hx : 0 < x) (hb : 0 < b) (hq : 0 ≤ q) {v : ℝ≥0} (hv : 0 < v) (D : ℕ)
    (e : ℕ → JumpCutIndex) (n : ℕ) {w : TaggedTree E} (hw : w ∈ taggedRootCutEvent hξ (1-θ) x e n) :
    let α := 1 - θ
    let Y := ξ ∘ w.1
    let L := ζ ∘ w.1
    let f := cell α x Y L []
    let G := taggedRootCutData hξ α hx D₀ (e n) w
    let H := G.1.1
    let τ := switchAge α x H
    let M := G.1.2.1
    let A := drivingArray (isCellDriving_iidTree hξ) G.2.1
    jumpPowerSum f q ⊤ ≠ ⊤ → IsCadlag f →
    (∀ j : ℕ, 0 < L [j]) → (∀ t, (retainedBirths α x b Y L t).Finite) →
    WatchRetainedSplit b b f τ → (∀ s < τ, ¬ WatchRetainedSplit b b f s) →
    RawUnitGood α (b / switchMass x H) M →
    RawUnitGood α (b / switchBirthSize α hx H) A →
    rawSwitchJoinedPath θ v D hx b (H, M, A, G.1.2.2) =
      CadlagPath.ofFun (fun t (a : cutoffAddresses (D+1)) => cellBinaryReadout α x b Y L (v*t) a.val) := by
  intro α Y L f G H τ M A hp hcad hlife hfin hsplit hfirst hM hA
  have hC := taggedRootCutData_switchTrees_eq hξ D₀ hx e n hw
  have hchild := congrArg (fun z : DrivingArray × DrivingArray × (ℕ → DrivingArray) => z.2.1) hC
  change _ = A at hchild
  have hactual := rawSwitchJoinedPath_eq_cellBinaryReadout
    (drivingArray (isCellDriving_iidTree hξ) w.1) D₀ (e n)
    hx hb hq hv D hw.1.2 hp hcad (fun j => hξ.zero (w.1 [j]))
    hlife hfin hsplit hfirst hM (hchild.symm ▸ hA)
  change rawSwitchJoinedPath θ v D hx b (H, originalSwitchTrees α hx D₀ (e n)
    (drivingArray (isCellDriving_iidTree hξ) w.1 [])
    (fun j u => drivingArray (isCellDriving_iidTree hξ) w.1 (u ++ [j]))) = _ at hactual
  rwa [hC] at hactual

set_option maxHeartbeats 1000000 in
/-- The actual successor readout on an early retained split factors
through an ordinary continuing mother and the tilted daughter, given
the stopped history. -/
theorem lintegral_cellBinaryReadout_on_selected_raw_early_split
    {E : Type} [MeasurableSpace E] {μ : Measure E} {ξ : E → Path} {ζ : E → ℝ≥0∞}
    {c : Characteristics} (hξ : IsDriver c ξ ζ μ) (D₀ : DrivingArray) {θ q : ℝ}
    (x : PositiveMass) (hq : c.IsRoot q) (hq0 : 0 ≤ q)
    (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) (e : ℕ → JumpCutIndex) (n D : ℕ)
    {v : ℝ≥0} (hv : 0 < v) {b : ℝ} (hb : 0 < b)
    {F : CadlagPath (cutoffAddresses (D+1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    let α := 1 - θ
    let N := Measure.infinitePi (fun _ : Ulam => μ)
    let h := isCellDriving_iidTree hξ
    let H₀ (w : Ulam → E) := jumpCutHistory (e n) (drivingArray h w []).1
    let U := {w : Ulam → E | firstLiveJump e n (drivingArray h w [])}
    let M := N.map (drivingArray h)
    let T := tiltedTreeKernel hξ α hq hneg ⟨1,one_pos⟩
    let A := {w : ℝ≥0 × DLoc | FirstRetainedRawSplit x.1 b w.1 w.2.1}
    let G := taggedRootCutData hξ α x.2 D₀ (e n)
    let S := taggedRootCutEvent hξ α x.1 e n ∩ (fun w => (G w).1.1) ⁻¹' A
    let P := reassembledTilt hξ α x hq hneg
    let f (w : TaggedTree E) := cell α x.1 (ξ ∘ w.1) (ζ ∘ w.1) []
    let test (z : ((ℝ≥0 × DLoc) × OrdinarySwitchRows) × TaggedTree E) :=
      F (rawSwitchJoinedPath θ v D x.2 b (z.1.1, z.1.2.1, drivingArray h z.2.1, z.1.2.2))
    (∀ᵐ w ∂P.restrict S,
      let H := (G w).1.1
      let τ := switchAge α x.1 H
      jumpPowerSum (f w) q ⊤ ≠ ⊤ ∧ IsCadlag (f w) ∧ (∀ j : ℕ, 0 < ζ (w.1 [j])) ∧
        (∀ t, (retainedBirths α x.1 b (ξ ∘ w.1) (ζ ∘ w.1) t).Finite) ∧
        WatchRetainedSplit b b (f w) τ ∧ (∀ s < τ, ¬ WatchRetainedSplit b b (f w) s) ∧
        RawUnitGood α (b / switchMass x.1 H) (G w).1.2.1 ∧
        RawUnitGood α (b / switchBirthSize α x.2 H) (drivingArray h (G w).2.1)) →
    (∫⁻ w in S, F (CadlagPath.ofFun (fun t (a : cutoffAddresses (D+1)) =>
      cellBinaryReadout α x.1 b (ξ ∘ w.1) (ζ ∘ w.1) (v*t) a.val)) ∂P) =
      (ENNReal.ofReal (x.1 ^ q))⁻¹ *
        ∫⁻ H in A, switchBirthWeight α q x.2 H *
          (∫⁻ z : OrdinarySwitchRows × TaggedTree E, test ((H, z.1), z.2)
            ∂((M.prod (Measure.infinitePi fun _ : ℕ => M)).prod T))
          ∂((N.restrict U).map H₀) := by
  intro α N h H₀ U M T A G S P f test hgood
  have htest : Measurable test := (hF.comp (measurable_rawSwitchJoinedPath θ v D x.2 b)).comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
      (((measurable_drivingArray h).comp measurable_snd.fst).prodMk measurable_fst.snd.snd)))
  have hrows (H : ℝ≥0 × DLoc) (R : KilledDriver) (B B' : SwitchSlot → DrivingArray)
      (he : ∀ k, switchActive (switchAge α x.1 H) (switchPrefix α x.2 H).1
        (motherPath α (switchMass x.1 H) R) k → B k = B' k) (p : TaggedTree E) :
      test ((H, ((switchTrees R B).1, (switchTrees R B).2.2)), p) =
        test ((H, ((switchTrees R B').1, (switchTrees R B').2.2)), p) := by
    have hm : 0 < switchMass x.1 H := mul_pos x.2 (Real.exp_pos _)
    change F (joinedRestartPath θ D (rawSplitParent α v x.2 H,
      movingUnitTreePath α v D (assembleDrivers R (fun j => B (.late j)), b / switchMass x.1 H), _)) =
      F (joinedRestartPath θ D (rawSplitParent α v x.2 H,
        movingUnitTreePath α v D (assembleDrivers R (fun j => B' (.late j)), b / switchMass x.1 H), _))
    rw [unitPath_handoff_rows_congr α v D R (fun j hj =>
      he (.late j) ((motherPath_negJumpTime_ne_top_iff_unit hm R j).mpr hj))]
  have hS : MeasurableSet S := (measurableSet_taggedRootCutEvent hξ α x.1 e n).inter
    (((measurable_taggedRootCutData hξ α x.2 D₀ (e n)).fst.fst) (measurableSet_firstRetainedRawSplit x.1 hb))
  calc
    _ = ∫⁻ w in S, test (G w) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hgood,ae_restrict_mem hS] with w hw hs
      obtain ⟨hp,hcad,hlife,hfin,hsplit,hfirst,hM,hA⟩ := hw
      exact congrArg F (rawEarlyTaggedSplitJoinedPath_eq_cellBinaryReadout hξ D₀ x.2 hb hq0 hv D e n hs.1
        hp hcad hlife hfin hsplit hfirst hM hA).symm
    _ = _ := lintegral_taggedRootCut_reassembledTilt_first_retained_split
      hξ D₀ x hq hneg e n hb htest hrows

/-- Recover the chronological successor path when the selected leaf
continues in the mother and changes label at a later jump. -/
theorem rawLateTaggedSplitJoinedPath_eq_cellBinaryReadout
    {E : Type} [MeasurableSpace E] {μ : Measure E} {ξ : E → Path} {ζ : E → ℝ≥0∞}
    {c : Characteristics} (hξ : IsDriver c ξ ζ μ) (D₀ : DrivingArray) {θ x b q : ℝ}
    (hx : 0 < x) (hb : 0 < b) (hq : 0 ≤ q) {v : ℝ≥0} (hv : 0 < v) (D : ℕ)
    (e : ℕ → JumpCutIndex) (n : ℕ) {w : TaggedTree E}
    (hw : taggedDriverObservation hξ w ∈ taggedLateRootEvent (1-θ) x e n) :
    let α := 1 - θ
    let Y := ξ ∘ w.1
    let L := ζ ∘ w.1
    let f := cell α x Y L []
    let G := taggedLateCutData α hx D₀ (e n) (taggedDriverObservation hξ w)
    let H := G.1.1
    let τ := switchAge α x H
    let A := switchTrees G.1.2 G.2.1
    jumpPowerSum f q ⊤ ≠ ⊤ → IsCadlag f →
    (∀ j : ℕ, 0 < L [j]) → (∀ t, (retainedBirths α x b Y L t).Finite) →
    WatchRetainedSplit b b f τ → (∀ s < τ, ¬ WatchRetainedSplit b b f s) →
    RawUnitGood α (b / switchMass x H) A.1 →
    RawUnitGood α (b / switchBirthSize α hx H) A.2.1 →
    rawSwitchJoinedPath θ v D hx b (H, A) =
      CadlagPath.ofFun (fun t (a : cutoffAddresses (D+1)) => cellBinaryReadout α x b Y L (v*t) a.val) := by
  intro α Y L f G H τ A hp hcad hlife hfin hsplit hfirst hM hA
  exact rawSwitchJoinedPath_eq_cellBinaryReadout
    (drivingArray (isCellDriving_iidTree hξ) w.1) D₀ (e n)
    hx hb hq hv D hw.1.2 hp hcad (fun j => hξ.zero (w.1 [j]))
    hlife hfin hsplit hfirst hM hA

/-- On a late retained split the binary observation has the conditional
product with the selected mark in the continuing mother. The other
retained daughter has its ordinary restart law. -/
theorem lintegral_cellBinaryReadout_on_selected_raw_late_split
    {E : Type} [MeasurableSpace E] {μ : Measure E} {ξ : E → Path} {ζ : E → ℝ≥0∞}
    {c : Characteristics} (hξ : IsDriver c ξ ζ μ) (D₀ : DrivingArray) {θ q : ℝ}
    (x : PositiveMass) (hq : c.IsRoot q) (hq0 : 0 ≤ q)
    (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) (e : ℕ → JumpCutIndex) (n D : ℕ)
    {v : ℝ≥0} (hv : 0 < v) {b : ℝ} (hb : 0 < b)
    {F : CadlagPath (cutoffAddresses (D+1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    let α := 1 - θ
    let h := isCellDriving_iidTree hξ
    let M := (Measure.infinitePi (fun _ : Ulam => μ)).map (drivingArray h)
    let I := Measure.infinitePi (fun _ : ℕ => M)
    let d (w : E) : KilledDriver := (N4.driverPath hξ w, ζ w)
    let H₀ (w : E) := jumpCutHistory (e n) (d w).1
    let U := {w : E | firstLiveJump e n (d w)}
    let A := {w : ℝ≥0 × DLoc | FirstRetainedRawSplit x.1 b w.1 w.2.1}
    let G (w : TaggedTree E) := taggedLateCutData α x.2 D₀ (e n) (taggedDriverObservation hξ w)
    let S := (taggedDriverObservation hξ ⁻¹' taggedLateRootEvent α x.1 e n) ∩ (fun w => (G w).1.1) ⁻¹' A
    let P := reassembledTilt hξ α x hq hneg
    let f (w : TaggedTree E) := cell α x.1 (ξ ∘ w.1) (ζ ∘ w.1) []
    let mass (H : ℝ≥0 × DLoc) : PositiveMass := ⟨switchMass x.1 H, mul_pos x.2 (Real.exp_pos _)⟩
    let test (z : LateCutData) := if SwitchTaggedLive α x.2 z.1.1 then
      F (rawSwitchJoinedPath θ v D x.2 b (z.1.1, switchTrees z.1.2 z.2.1)) else 0
    (∀ᵐ w ∂P.restrict S,
      let H := (G w).1.1
      let τ := switchAge α x.1 H
      let C := switchTrees (G w).1.2 (G w).2.1
      jumpPowerSum (f w) q ⊤ ≠ ⊤ ∧ IsCadlag (f w) ∧ (∀ j : ℕ, 0 < ζ (w.1 [j])) ∧
        (∀ t, (retainedBirths α x.1 b (ξ ∘ w.1) (ζ ∘ w.1) t).Finite) ∧
        WatchRetainedSplit b b (f w) τ ∧ (∀ s < τ, ¬ WatchRetainedSplit b b (f w) s) ∧
        RawUnitGood α (b / switchMass x.1 H) C.1 ∧ RawUnitGood α (b / switchBirthSize α x.2 H) C.2.1) →
    (∫⁻ w in S, F (CadlagPath.ofFun (fun t (a : cutoffAddresses (D+1)) =>
      cellBinaryReadout α x.1 b (ξ ∘ w.1) (ζ ∘ w.1) (v*t) a.val)) ∂P) =
      (ENNReal.ofReal (x.1 ^ q))⁻¹ *
        ∫⁻ H in A, ENNReal.ofReal ((mass H).1 ^ q) *
          (∫⁻ w : DrivingArray × (ℕ → DrivingArray), ∫⁻ p,
            let p' := taggedDriverObservation hξ p
            test ((H, p'.1 []), joinLateSwitchRows w.1 w.2 (fun j u => p'.1 (u ++ [j])), p'.2)
            ∂reassembledTilt hξ α (mass H) hq hneg ∂(M.prod I)) ∂((μ.restrict U).map H₀) := by
  intro α h M I d H₀ U A G S P f mass test hgood
  have hG : Measurable G :=
    (measurable_taggedLateCutData α x.2 D₀ (e n)).comp (measurable_taggedDriverObservation hξ)
  have hS : MeasurableSet S := ((measurable_taggedDriverObservation hξ)
    (measurableSet_taggedLateRootEvent α x.1 e n)).inter
      (hG.fst.fst (measurableSet_firstRetainedRawSplit x.1 hb))
  have htest : Measurable test := (hF.comp ((measurable_rawSwitchJoinedPath θ v D x.2 b).comp
    (measurable_fst.fst.prodMk (measurable_switchTrees.comp (measurable_fst.snd.prodMk measurable_snd.fst))))).ite
      (measurable_fst.fst (measurableSet_switchTaggedLive α x.2)) measurable_const
  have hrows (H : ℝ≥0 × DLoc) (R : KilledDriver) (B B' : SwitchSlot → DrivingArray)
      (he : ∀ k, switchActive (switchAge α x.1 H) (switchPrefix α x.2 H).1
        (motherPath α (switchMass x.1 H) R) k → B k = B' k) (p : ℕ → ℕ) :
      test ((H,R),B,p) = test ((H,R),B',p) := by
    by_cases h : SwitchTaggedLive α x.2 H
    · simp only [test,h,ite_true]
      rw [rawSwitchJoinedPath_switchTrees_congr θ v D x.2 b H R h he]
    · simp only [test,h,ite_false]
  calc
    _ = ∫⁻ w in S, test (G w) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hgood,ae_restrict_mem hS] with w hw hs
      obtain ⟨hp,hcad,hlife,hfin,hsplit,hfirst,hM,hA⟩ := hw
      have hgate := switchTaggedLive_of_firstRetainedRawSplit (α := α) x.2 hb hq0 (e n)
        (drivingArray h w.1 []) hs.1.1.2 hp hs.2
      have hactual := rawLateTaggedSplitJoinedPath_eq_cellBinaryReadout hξ D₀ x.2 hb hq0 hv D e n hs.1
        hp hcad hlife hfin hsplit hfirst hM hA
      change SwitchTaggedLive α x.2 (G w).1.1 at hgate
      change F _ = if SwitchTaggedLive α x.2 (G w).1.1 then
        F (rawSwitchJoinedPath θ v D x.2 b ((G w).1.1, switchTrees (G w).1.2 (G w).2.1)) else 0
      rw [ite_eq_left hgate]
      exact congrArg F hactual.symm
    _ = _ := lintegral_taggedLateRootCut_reassembledTilt_first_retained_split
      hξ D₀ x hq hneg e n hb htest hrows

end GrowthFragmentationMartingales.T68W
