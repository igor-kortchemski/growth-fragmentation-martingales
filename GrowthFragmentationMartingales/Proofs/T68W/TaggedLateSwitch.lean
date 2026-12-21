/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.TaggedBinarySwitchLaw
public import GrowthFragmentationMartingales.Proofs.T68R.MotherSplitRestart

public section

open Set MeasureTheory
open BGW.Skorokhod (DLoc)
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

open N6 N21

/-- After a cut, the tagged leaf can still select a daughter of the
continuing mother. Its first rank must then be read in the new mother. -/
@[expose] noncomputable def restartedTagRank (α x : ℝ) (s : ℝ≥0)
    (d : KilledDriver) (j : ℕ) : ℕ :=
  alignedRank (negJumpTime (restartedMother α x s d)) (negJumpTime (motherPath α x d) j - s)

theorem restartedTagRank_futureRank {α x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    {s : ℝ≥0} (d : KilledDriver) (hl : 0 < motherPath α x d s)
    (hfin : jumpPowerSum (motherPath α x d) q ⊤ ≠ ⊤) {k : ℕ}
    (hk : negJumpTime (restartedMother α x s d) k ≠ ⊤) :
    restartedTagRank α x s d (futureRank α x s d k) = k := by
  obtain ⟨hsel, _⟩ := futureRank_selected_of_realized hx hq d hl hfin hk
  unfold restartedTagRank
  rw [futureRank_spec hsel, ENNReal.add_sub_cancel_left ENNReal.coe_ne_top]
  have he := alignedRank_spec (time := negJumpTime (restartedMother α x s d)) ⟨k, rfl⟩
  exact rank_eq_of_time_eq (he.trans_ne hk) he

/-- Replacing a realized daughter of the restarted mother commutes
with the live cut and the reindexing at that cut. -/
theorem selectSwitchRows_replace_late {E : Type*} (e : E) (D : ℕ → E) (p : E)
    {α x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q) {s : ℝ≥0}
    (d : KilledDriver) (before : Path) (hl : 0 < motherPath α x d s)
    (hf : jumpPowerSum (motherPath α x d) q ⊤ ≠ ⊤) {j : ℕ}
    (hj : negJumpTime (restartedMother α x s d) j ≠ ⊤) :
    let k := futureRank α x s d j
    let time := negJumpTime (motherPath α x d)
    let g := restartedMother α x s d
    selectSwitchRows e s before g time (fun r => if r = k then p else D r) =
      fun l => if l = .late j then p else selectSwitchRows e s before g time D l := by
  intro k time g
  have hsel := (futureRank_selected_of_realized hx hq d hl hf hj).1
  have htime : time k = switchTarget s before g (.late j) := futureRank_spec hsel
  have hne : switchTarget s before g (.late j) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, hj⟩
  funext l
  by_cases he : l = .late j
  · subst l
    rw [ite_eq_left rfl, selectSwitchRows_late _ _ hx hq d before hl hf hj, ite_eq_left rfl]
  · rw [ite_eq_right he]
    unfold selectSwitchRows maskSwitchRows
    by_cases h : switchSelected s before g time l
    · simp only [ite_eq_left h]
      have ht := alignedRank_spec h.2
      have hidx : alignedRank time (switchTarget s before g l) ≠ k := by
        intro he'
        have ht' := (congrArg time he').trans htime
        exact he (switchTarget_injOn s before g h.1 hne (ht.symm.trans ht'))
      rw [ite_eq_right hidx]
    · simp only [ite_eq_right h]

/-- A raw tagged driving tree keeps the leaf separately from the
independent driver samples. -/
abbrev TaggedDrivingTree := TaggedTree KilledDriver

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {ξ : E → Path} {ζ : E → ℝ≥0∞}
variable {c : Characteristics} (hξ : IsDriver c ξ ζ μ)

local notation "dₖ" => (fun w => ((N4.driverPath hξ w, ζ w) : KilledDriver))
local notation "M" => (Measure.infinitePi fun _ : Ulam => μ)
local notation "da" => (drivingArray (isCellDriving_iidTree hξ))

/-- Keep the driving tree and the selected leaf in the raw carrier. -/
@[expose] noncomputable def taggedDriverObservation (p : TaggedTree E) : TaggedDrivingTree :=
  (da p.1, p.2)

theorem measurable_taggedDriverObservation : Measurable (taggedDriverObservation hξ) :=
  ((measurable_drivingArray (isCellDriving_iidTree hξ)).comp measurable_fst).prodMk measurable_snd

private theorem taggedDriverObservation_reassemble (j : ℕ) (p : ReassemblyInput E) :
    taggedDriverObservation hξ (reassembleTaggedTree j p) =
      reassembleTaggedTree j (dₖ p.1, (fun k => da (p.2.1 k)), taggedDriverObservation hξ p.2.2) := by
  apply Prod.ext
  · funext u
    by_cases h : u = []
    · subst u
      rfl
    · rw [← List.dropLast_append_getLast h]
      change dₖ ((reassembleTaggedTree j p).1 (_ ++ [_])) = _
      simp [reassembleTaggedTree]
      split <;> rfl
  · rfl

set_option maxHeartbeats 2000000 in
/-- The canonical tilted reassembly uses raw independent root and
ordinary daughter drives, with a fresh tilted law in the selected row. -/
theorem lintegral_reassembledTilt_driving (α : ℝ) (x : PositiveMass)
    {q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    {F : TaggedDrivingTree → ℝ≥0∞} (hF : Measurable F) :
    let κ := μ.map dₖ
    let M' := (M).map da
    let T := tiltedTreeKernel hξ α hq hneg ⟨1, one_pos⟩
    let T' := T.map (taggedDriverObservation hξ)
    (∫⁻ p, F (taggedDriverObservation hξ p) ∂reassembledTilt hξ α x hq hneg) =
      (ENNReal.ofReal (x.1 ^ q))⁻¹ * ∑' j, ∫⁻ d, ∫⁻ D,
        N20.daughterBirthWeight α q x.1 d j *
          (∫⁻ p, F (reassembleTaggedTree j (d, D, p)) ∂T') ∂(Measure.infinitePi fun _ : ℕ => M') ∂κ := by
  intro κ M' T T'
  let Q := Measure.infinitePi fun _ : ℕ => M
  let Q' := Measure.infinitePi fun _ : ℕ => M'
  let : IsProbabilityMeasure μ := hξ.isProbabilityMeasure
  let : IsProbabilityMeasure T :=
    (isMarkovKernel_tiltedTreeKernel hξ α hq hneg).isProbabilityMeasure ⟨1, one_pos⟩
  let : IsProbabilityMeasure T' :=
    (Measure.isProbabilityMeasure_map_iff (measurable_taggedDriverObservation hξ).aemeasurable).2 inferInstance
  have hd : Measurable dₖ := (N4.measurable_driverPath hξ).prodMk hξ.measurable_lifetime
  have hA := measurable_drivingArray (isCellDriving_iidTree hξ)
  have hD : Measurable (fun D : ℕ → Ulam → E => fun j => da (D j)) :=
    Measurable.of_eval fun j => hA.comp (measurable_pi_apply j)
  have hqp : Q.map (fun D : ℕ → Ulam → E => fun j => da (D j)) = Q' :=
    Measure.infinitePi_map_pi (fun _ : ℕ => M) (fun _ => hA)
  have hO := measurable_taggedDriverObservation hξ
  have hG : Measurable (F ∘ taggedDriverObservation hξ) := hF.comp hO
  change (∫⁻ p, (F ∘ taggedDriverObservation hξ) p ∂reassembledTilt hξ α x hq hneg) = _
  rw [lintegral_reassembledTilt hξ α x hq hneg hG]
  congr 1
  apply tsum_congr
  intro j
  let J (d : KilledDriver) (D : ℕ → DrivingArray) (p : TaggedDrivingTree) :=
    F (reassembleTaggedTree j (d, D, p))
  have hJ : Measurable (fun p : ReassemblyInput KilledDriver => J p.1 p.2.1 p.2.2) :=
    hF.comp (measurable_reassembleTaggedTree j)
  let W (d : KilledDriver) := N20.daughterBirthWeight α q x.1 d j
  have hW : Measurable W := (N20.measurable_daughterBirthWeight α q).comp
    (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  let I := KilledDriver × (ℕ → DrivingArray)
  let swap (p : I × TaggedDrivingTree) : ReassemblyInput KilledDriver := (p.1.1, p.1.2, p.2)
  have hswap : Measurable swap := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hprod := hJ.comp hswap
  have hw : Measurable (W ∘ (Prod.fst : I → KilledDriver)) := hW.comp measurable_fst
  have hL := hw.mul (hprod.lintegral_prod_right' (ν := T'))
  let B (d : KilledDriver) := ∫⁻ D, W d * (∫⁻ v, J d D v ∂T') ∂Q'
  have hB₀ := hL.lintegral_prod_right' (ν := Q')
  have hB : Measurable B := hB₀
  change _ = ∫⁻ d, B d ∂κ
  have hmap := lintegral_map (μ := μ) hB hd
  refine Eq.trans ?_ hmap.symm
  apply lintegral_congr
  intro d
  let G (D : ℕ → DrivingArray) := W (dₖ d) * (∫⁻ v, J (dₖ d) D v ∂T')
  have hp : Measurable (fun D : ℕ → DrivingArray => (dₖ d, D)) :=
    measurable_const.prodMk measurable_id
  have hrow₀ := hL.comp hp
  have hrow : Measurable G := hrow₀
  let φ (D : ℕ → Ulam → E) := fun j => da (D j)
  have hrowmap := lintegral_map (μ := Q) hrow hD
  have he : (∫⁻ D, G (φ D) ∂Q) = ∫⁻ D, G D ∂Q' :=
    hrowmap.symm.trans (congrArg (fun m => ∫⁻ D, G D ∂m) hqp)
  change _ = ∫⁻ D, G D ∂Q'
  refine Eq.trans ?_ he
  apply lintegral_congr
  intro D
  have hp' : Measurable (fun p : TaggedDrivingTree => (dₖ d, φ D, p)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have htest := hJ.comp hp'
  have htestmap := lintegral_map (μ := T) htest hO
  have he' : (∫⁻ p, J (dₖ d) (φ D) (taggedDriverObservation hξ p) ∂T) =
      ∫⁻ p, J (dₖ d) (φ D) p ∂T' := htestmap.symm
  change _ = W (dₖ d) * (∫⁻ p, J (dₖ d) (φ D) p ∂T')
  rw [← he']
  congr 1
  apply lintegral_congr
  intro p
  exact congrArg F (taggedDriverObservation_reassemble hξ j (d, D, p))

/-- The selected leaf stays in the continuing mother at a live cut
when her chosen daughter will be born strictly after that cut. -/
@[expose] def taggedLateRootEvent (α x : ℝ) (e : ℕ → JumpCutIndex) (n : ℕ) :
    Set TaggedDrivingTree :=
  {p | let d := p.1 []
       let s := (switchAge α x (jumpCutHistory (e n) d.1) : ℝ≥0∞)
       let t := negJumpTime (motherPath α x d) (p.2 0)
       firstLiveJump e n d ∧ s < t ∧ t ≠ ⊤}

set_option maxHeartbeats 1500000 in
theorem measurableSet_taggedLateRootEvent (α x : ℝ) (e : ℕ → JumpCutIndex) (n : ℕ) :
    MeasurableSet (taggedLateRootEvent α x e n) := by
  let d (p : TaggedDrivingTree) := p.1 []
  let t (p : TaggedDrivingTree) := negJumpTime (motherPath α x (d p)) (p.2 0)
  let s (p : TaggedDrivingTree) := (switchAge α x (jumpCutHistory (e n) (d p).1) : ℝ≥0∞)
  have hd : Measurable d := (measurable_pi_apply []).comp measurable_fst
  have hs : Measurable s := measurable_coe_nnreal_ennreal.comp
    ((measurable_switchAge α x).comp ((measurable_jumpCutHistory (e n)).comp hd.fst))
  have hx₀ : Measurable (fun _ : KilledDriver => x) := measurable_const
  have hf₀ : Measurable (Prod.fst : KilledDriver → DLoc) := measurable_fst
  have hs₀ : Measurable (Prod.snd : KilledDriver → ℝ≥0∞) := measurable_snd
  have ht₀ (j : ℕ) : Measurable (fun d : KilledDriver => negJumpTime (motherPath α x d) j) :=
    (measurable_ranked_cellProcess hx₀ hf₀ hs₀ α j).1
  let L (p : KilledDriver × ℕ) := negJumpTime (motherPath α x p.1) p.2
  have hL : Measurable L := measurable_from_prod_countable_left ht₀
  have hj : Measurable (fun p : TaggedDrivingTree => p.2 0) := (measurable_pi_apply 0).comp measurable_snd
  have ht₁ := hL.comp (hd.prodMk hj)
  have ht : Measurable t := ht₁
  have hfirst : MeasurableSet {p : TaggedDrivingTree | firstLiveJump e n (d p)} :=
    hd (measurableSet_firstLiveJump e n)
  have hlt : MeasurableSet {p : TaggedDrivingTree | s p < t p} := measurableSet_lt hs ht
  have htop : MeasurableSet {p : TaggedDrivingTree | t p ≠ ⊤} :=
    (measurableSet_eq_fun ht measurable_const).compl
  exact hfirst.inter (hlt.inter htop)

/-- The stopped history, centered driver, ordered switch rows and
leaf reindexed within the continuing mother. -/
abbrev LateCutData := ((ℝ≥0 × DLoc) × KilledDriver) × ((SwitchSlot → DrivingArray) × (ℕ → ℕ))

/-- The rows at a cut before the root's tagged daughter is born. -/
@[expose] noncomputable def taggedLateCutData {x : ℝ} (α : ℝ) (hx : 0 < x)
    (D₀ : DrivingArray) (i : JumpCutIndex) (p : TaggedDrivingTree) : LateCutData :=
  let d := p.1 []
  let H := jumpCutHistory i d.1
  let R := jumpRestart i d
  let s := switchAge α x H
  let before := (switchPrefix α hx H).1
  let after := motherPath α (switchMass x H) R
  let time := negJumpTime (motherPath α x d)
  let j := alignedRank (negJumpTime after) (time (p.2 0) - s)
  ((H, R), selectSwitchRows D₀ s before after time (fun k u => p.1 (u ++ [k])),
    prependTag j (fun k => p.2 (k+1)))

set_option maxHeartbeats 1500000 in
theorem measurable_taggedLateCutData {x : ℝ} (α : ℝ) (hx : 0 < x)
    (D₀ : DrivingArray) (i : JumpCutIndex) : Measurable (taggedLateCutData α hx D₀ i) := by
  let d (p : TaggedDrivingTree) := p.1 []
  let H (p : TaggedDrivingTree) := jumpCutHistory i (d p).1
  let R (p : TaggedDrivingTree) := jumpRestart i (d p)
  let s (p : TaggedDrivingTree) := switchAge α x (H p)
  let B (p : TaggedDrivingTree) := (switchPrefix α hx (H p)).1
  let A (p : TaggedDrivingTree) := motherPath α (switchMass x (H p)) (R p)
  let t (p : TaggedDrivingTree) := negJumpTime (motherPath α x (d p))
  let D (p : TaggedDrivingTree) (k : ℕ) (u : Ulam) := p.1 (u ++ [k])
  have hd : Measurable d := (measurable_pi_apply []).comp measurable_fst
  have hH : Measurable H := (measurable_jumpCutHistory i).comp hd.fst
  have hR : Measurable R := (measurable_jumpRestart i).comp hd
  have hs : Measurable s := (measurable_switchAge α x).comp hH
  have hb (j : ℕ) : Measurable (fun p => negJumpTime (B p) j) :=
    (measurable_rankedNegJump_dloc j).1.comp ((measurable_switchPrefix α hx).comp hH)
  have hmass := (measurable_switchMass x).comp hH
  have hx₀ : Measurable (fun _ : TaggedDrivingTree => x) := measurable_const
  have ha (j : ℕ) : Measurable (fun p => negJumpTime (A p) j) :=
    (measurable_ranked_cellProcess hmass hR.fst hR.snd α j).1
  have ht (j : ℕ) : Measurable (fun p => t p j) :=
    (measurable_ranked_cellProcess hx₀ hd.fst hd.snd α j).1
  have hD : Measurable D := Measurable.of_eval fun j => Measurable.of_eval fun u =>
    (measurable_pi_apply (u ++ [j])).comp measurable_fst
  let S (p : TaggedDrivingTree) := selectSwitchRows D₀ (s p) (B p) (A p) (t p) (D p)
  let U (p : TaggedDrivingTree × (ℕ → DrivingArray)) :=
    selectSwitchRows D₀ (s p.1) (B p.1) (A p.1) (t p.1) p.2
  have hU : Measurable U := measurable_selectSwitchRows D₀ hs hb ha ht
  have hS₀ := hU.comp (measurable_id.prodMk hD)
  have hS : Measurable S := hS₀
  let W (p : TaggedDrivingTree × ℕ) := t p.1 p.2
  have hW : Measurable W := measurable_from_prod_countable_left ht
  have hj₀ : Measurable (fun p : TaggedDrivingTree => p.2 0) := (measurable_pi_apply 0).comp measurable_snd
  have hbirth := hW.comp (measurable_id.prodMk hj₀)
  let j (p : TaggedDrivingTree) := alignedRank (negJumpTime (A p)) (t p (p.2 0) - s p)
  have hj : Measurable j := measurable_alignedRank ha (hbirth.sub (measurable_coe_nnreal_ennreal.comp hs))
  have hl : Measurable (fun p : TaggedDrivingTree => fun k => p.2 (k+1)) :=
    Measurable.of_eval fun k => (measurable_pi_apply (k+1)).comp measurable_snd
  have hp := measurable_prependTag.comp (hj.prodMk hl)
  have hh := (hH.prodMk hR).prodMk (hS.prodMk hp)
  exact hh

private theorem taggedLateCutData_reassemble {x α q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    (D₀ : DrivingArray) (i : JumpCutIndex) (d : KilledDriver) (D : ℕ → DrivingArray)
    (p : TaggedDrivingTree) (hl : jumpCut i d.1.1 < d.2)
    (hf : jumpPowerSum (motherPath α x d) q ⊤ ≠ ⊤) {k : ℕ}
    (hk : negJumpTime (restartedMother α x (switchAge α x (jumpCutHistory i d.1)) d) k ≠ ⊤) :
    let H := jumpCutHistory i d.1
    let s := switchAge α x H
    let R := jumpRestart i d
    let S := selectSwitchRows D₀ s (switchPrefix α hx H).1
      (motherPath α (switchMass x H) R) (negJumpTime (motherPath α x d)) D
    taggedLateCutData α hx D₀ i (reassembleTaggedTree (futureRank α x s d k) (d, D, p)) =
      ((H, R), (fun l => if l = .late k then p.1 else S l), prependTag k p.2) := by
  intro H s R S
  have hm : motherPath α x d s = switchMass x H := motherPath_switchAge hx i d hl
  have hpos : 0 < motherPath α x d s := by rw [hm, switchMass]; exact mul_pos hx (Real.exp_pos _)
  have hafter : restartedMother α x s d = motherPath α (switchMass x H) R := by
    change motherPath α (motherPath α x d s) (motherRestartDriver α x s d) = _
    rw [hm, motherRestartDriver_eq_jumpRestart hx i d]
  let j := futureRank α x s d k
  let v := reassembleTaggedTree j (d, D, p)
  have hv : (fun r u => v.1 (u ++ [r])) = fun r => if r = j then p.1 else D r := by
    funext r u
    simp [v, reassembleTaggedTree]
  have htail : (fun i => v.2 (i+1)) = p.2 := by cases p; rfl
  have hidx : alignedRank (negJumpTime (motherPath α (switchMass x H) R))
      (negJumpTime (motherPath α x d) j - s) = k := by
    rw [← hafter]
    exact restartedTagRank_futureRank hx hq d hpos hf hk
  change ((H, R), selectSwitchRows D₀ s (switchPrefix α hx H).1
      (motherPath α (switchMass x H) R) (negJumpTime (motherPath α x d)) (fun r u => v.1 (u ++ [r])),
      prependTag (alignedRank (negJumpTime (motherPath α (switchMass x H) R))
      (negJumpTime (motherPath α x d) j - s)) (fun i => v.2 (i+1))) = _
  rw [hv, htail, hidx, ← hafter, selectSwitchRows_replace_late _ _ _ hx hq d _ hpos hf hk, hafter]

@[expose] noncomputable def lateCutKernel (α x q : ℝ) (T : Measure TaggedDrivingTree)
    (F : LateCutData → ℝ≥0∞) (p : ((ℝ≥0 × DLoc) × KilledDriver) × (SwitchSlot → DrivingArray)) : ℝ≥0∞ :=
  let m := switchMass x p.1.1
  ∑' k, N20.daughterBirthWeight α q m p.1.2 k * ∫⁻ v, F (p.1,
    (fun l => if l = .late k then v.1 else p.2 l), prependTag k v.2) ∂T

private theorem lintegral_lateCutKernel_measurable (α x q : ℝ) {T : Measure TaggedDrivingTree} [SFinite T]
    {F : LateCutData → ℝ≥0∞} (hF : Measurable F) : Measurable (lateCutKernel α x q T F) := by
  let I := ((ℝ≥0 × DLoc) × KilledDriver) × (SwitchSlot → DrivingArray)
  unfold lateCutKernel
  apply Measurable.tsum
  intro k
  have hw : Measurable (fun p : I => N20.daughterBirthWeight α q (switchMass x p.1.1) p.1.2 k) :=
    (N20.measurable_daughterBirthWeight α q).comp
      (((measurable_switchMass x).comp measurable_fst.fst).prodMk (measurable_fst.snd.prodMk measurable_const))
  have hr : Measurable (fun p : I × TaggedDrivingTree => fun l : SwitchSlot =>
      if l = .late k then p.2.1 else p.1.2 l) := by
    apply Measurable.of_eval
    intro l
    by_cases h : l = .late k
    · simpa only [ite_eq_left h] using (measurable_snd.fst : Measurable (fun p : I × TaggedDrivingTree => p.2.1))
    · rw [show (fun p : I × TaggedDrivingTree => if l = .late k then p.2.1 else p.1.2 l) =
          fun p => p.1.2 l from funext fun _ => ite_eq_right h]
      exact (measurable_pi_apply l).comp (measurable_fst.snd : Measurable (fun p : I × TaggedDrivingTree => p.1.2))
  have hg : Measurable (fun p : I × TaggedDrivingTree =>
      F (p.1.1, (fun l => if l = .late k then p.2.1 else p.1.2 l), prependTag k p.2.2)) :=
    hF.comp (measurable_fst.fst.prodMk (hr.prodMk
      (measurable_prependTag.comp (measurable_const.prodMk measurable_snd.snd))))
  exact hw.mul hg.lintegral_prod_right'

set_option maxHeartbeats 1000000 in
private theorem sum_lateCut_rows {α x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    (D₀ : DrivingArray) (e : ℕ → JumpCutIndex) (n : ℕ)
    (d : KilledDriver) (D : ℕ → DrivingArray) (T : Measure TaggedDrivingTree)
    (F : LateCutData → ℝ≥0∞) (hfin : jumpPowerSum (motherPath α x d) q ⊤ ≠ ⊤) :
    let V := taggedLateRootEvent α x e n
    let H := jumpCutHistory (e n) d.1
    let s := switchAge α x H
    let R := jumpRestart (e n) d
    let S := selectSwitchRows D₀ s (switchPrefix α hx H).1
      (motherPath α (switchMass x H) R) (negJumpTime (motherPath α x d)) D
    (∑' j, N20.daughterBirthWeight α q x d j *
      ∫⁻ p, V.indicator (F ∘ taggedLateCutData α hx D₀ (e n))
        (reassembleTaggedTree j (d, D, p)) ∂T) =
      if firstLiveJump e n d then lateCutKernel α x q T F ((H, R), S) else 0 := by
  intro V H s R S
  by_cases h : firstLiveJump e n d
  · rw [ite_eq_left h]
    have hm : motherPath α x d s = switchMass x H := motherPath_switchAge hx (e n) d h.2
    have hl : 0 < motherPath α x d s := by rw [hm, switchMass]; exact mul_pos hx (Real.exp_pos _)
    have hafter : restartedMother α x s d = motherPath α (switchMass x H) R := by
      change motherPath α (motherPath α x d s) (motherRestartDriver α x s d) = _
      rw [hm, motherRestartDriver_eq_jumpRestart hx (e n) d]
    let f := motherPath α x d
    let g := restartedMother α x s d
    let I := {j : ℕ | ∃ t, IsRankedNegJump g j t}
    let J := {j : ℕ | ∃ t > s, IsRankedNegJump f j t}
    obtain ⟨eqv, he⟩ := exists_equiv_restartedMother_ranks hx hq d hl hfin
    have hJ (j : ℕ) : j ∈ J ↔ (s : ℝ≥0∞) < negJumpTime f j ∧ negJumpTime f j ≠ ⊤ := by
      constructor
      · rintro ⟨t, ht, hj⟩
        rw [negJumpTime_of_rank hj]
        exact ⟨ENNReal.coe_lt_coe.mpr ht, ENNReal.coe_ne_top⟩
      · rintro ⟨ht, hj⟩
        obtain ⟨u, hu⟩ := negJumpTime_ne_top_iff.mp hj
        exact ⟨u, ENNReal.coe_lt_coe.mp (ht.trans_eq (negJumpTime_of_rank hu)), hu⟩
    let W (j : ℕ) := N20.daughterBirthWeight α q x d j *
      ∫⁻ p, V.indicator (F ∘ taggedLateCutData α hx D₀ (e n)) (reassembleTaggedTree j (d, D, p)) ∂T
    let K (k : ℕ) := N20.daughterBirthWeight α q (switchMass x H) R k *
      ∫⁻ p, F ((H,R), (fun l => if l = .late k then p.1 else S l), prependTag k p.2) ∂T
    have hw : (∑' j : J, W j) = ∑' j, W j := by
      rw [tsum_subtype]
      apply tsum_congr
      intro j
      by_cases hj : j ∈ J
      · exact indicator_of_mem hj _
      · rw [indicator_of_notMem hj]
        have hp (p : TaggedDrivingTree) : reassembleTaggedTree j (d, D, p) ∉ V :=
          fun hv => hj ((hJ j).mpr hv.2)
        simp only [W, fun p => indicator_of_notMem (hp p) (F ∘ taggedLateCutData α hx D₀ (e n)),
          lintegral_zero, mul_zero]
    have hk : (∑' j : I, K j) = ∑' j, K j := by
      rw [tsum_subtype]
      apply tsum_congr
      intro j
      by_cases hj : j ∈ I
      · exact indicator_of_mem hj _
      · rw [indicator_of_notMem hj]
        have ht : negJumpTime g j = ⊤ := not_ne_iff.mp (fun h => hj (negJumpTime_ne_top_iff.mp h))
        change negJumpTime (restartedMother α x s d) j = ⊤ at ht
        rw [hafter] at ht
        simp only [K, daughterBirthWeight_eq_zero_of_negJumpTime_eq_top R ht, zero_mul]
    change (∑' j, W j) = ∑' j, K j
    rw [← hw, ← hk]
    refine (eqv.tsum_eq (fun j : J => W j)).symm.trans ?_
    apply tsum_congr
    intro k
    have hkt := negJumpTime_ne_top_iff.mpr k.property
    obtain ⟨hsel, hsize⟩ := futureRank_selected_of_realized hx hq d hl hfin hkt
    have heq : (eqv k).val = futureRank α x s d k := by
      have h := (he k).1
      exact rank_eq_of_time_eq
        (h.trans_ne (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, hkt⟩))
        (h.trans (futureRank_spec hsel).symm)
    have hwk : N20.daughterBirthWeight α q x d (eqv k).val =
        N20.daughterBirthWeight α q (switchMass x H) R k := by
      change N20.birthWeight q (negJumpSize f (eqv k)) =
        N20.birthWeight q (negJumpSize (motherPath α (switchMass x H) R) k)
      exact congrArg (N20.birthWeight q) ((he k).2.trans (congrArg (fun f => negJumpSize f k.val) hafter))
    have hp (p : TaggedDrivingTree) : reassembleTaggedTree (eqv k).val (d,D,p) ∈ V :=
      ⟨h, (hJ _).mp (eqv k).property⟩
    change W (eqv k).val = K k.val
    unfold W K
    rw [hwk]
    apply congrArg (N20.daughterBirthWeight α q (switchMass x H) R k.val * ·)
    apply lintegral_congr
    intro p
    rw [indicator_of_mem (hp p), Function.comp_apply, heq,
      taggedLateCutData_reassemble hx hq D₀ (e n) d D p h.2 hfin hkt]
  · have he (j : ℕ) (p : TaggedDrivingTree) : reassembleTaggedTree j (d,D,p) ∉ V := fun hv => h hv.1
    simp only [h, ite_false, fun j p => indicator_of_notMem (he j p)
      (F ∘ taggedLateCutData α hx D₀ (e n)), lintegral_zero, mul_zero, tsum_zero]

set_option maxHeartbeats 1500000 in
/-- If the tagged leaf stays in the mother through the cut, her fresh
ordinary arrays are weighted by the ranked births of the restarted
mother. The sibling born at the cut retains its ordinary row law. -/
theorem lintegral_taggedLateRootCut_reassembledTilt
    (D₀ : DrivingArray) {α q : ℝ} (x : PositiveMass)
    (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (e : ℕ → JumpCutIndex) (n : ℕ) {F : LateCutData → ℝ≥0∞} (hF : Measurable F)
    (hrows : ∀ (H : ℝ≥0 × DLoc) (R : KilledDriver) (D D' : SwitchSlot → DrivingArray),
      (∀ k, switchActive (switchAge α x.1 H) (switchPrefix α x.2 H).1
        (motherPath α (switchMass x.1 H) R) k → D k = D' k) →
      ∀ p, F ((H, R), D, p) = F ((H, R), D', p)) :
    let V := taggedDriverObservation hξ ⁻¹' taggedLateRootEvent α x.1 e n
    let H (d : E) := jumpCutHistory (e n) (dₖ d).1
    let U := {d : E | firstLiveJump e n (dₖ d)}
    let κ := μ.map dₖ
    let M' := (M).map da
    let T := tiltedTreeKernel hξ α hq hneg ⟨1, one_pos⟩
    let T' := T.map (taggedDriverObservation hξ)
    (∫⁻ p in V, F (taggedLateCutData α x.2 D₀ (e n) (taggedDriverObservation hξ p))
      ∂reassembledTilt hξ α x hq hneg) =
      (ENNReal.ofReal (x.1 ^ q))⁻¹ *
        ∫⁻ p, lateCutKernel α x.1 q T' F p
          ∂((((μ.restrict U).map H).prod κ).prod (Measure.infinitePi fun _ : SwitchSlot => M')) := by
  intro V H U κ M' T T'
  let : IsProbabilityMeasure μ := hξ.isProbabilityMeasure
  let : IsProbabilityMeasure T :=
    (isMarkovKernel_tiltedTreeKernel hξ α hq hneg).isProbabilityMeasure ⟨1, one_pos⟩
  let : IsProbabilityMeasure T' :=
    (Measure.isProbabilityMeasure_map_iff (measurable_taggedDriverObservation hξ).aemeasurable).2 inferInstance
  let : IsProbabilityMeasure M' := inferInstanceAs (IsProbabilityMeasure ((M).map da))
  let : IsProbabilityMeasure κ := inferInstanceAs (IsProbabilityMeasure (μ.map dₖ))
  let Q := Measure.infinitePi fun _ : ℕ => M'
  let V₁ := taggedLateRootEvent α x.1 e n
  let A := {d : KilledDriver | firstLiveJump e n d}
  let test := V₁.indicator (F ∘ taggedLateCutData α x.2 D₀ (e n))
  let K := lateCutKernel α x.1 q T' F
  have hd : Measurable dₖ := (N4.measurable_driverPath hξ).prodMk hξ.measurable_lifetime
  have hA : MeasurableSet A := measurableSet_firstLiveJump e n
  have hV₁ : MeasurableSet V₁ := measurableSet_taggedLateRootEvent α x.1 e n
  have htest : Measurable test := (hF.comp (measurable_taggedLateCutData α x.2 D₀ (e n))).indicator hV₁
  have hK : Measurable K := lintegral_lateCutKernel_measurable α x.1 q hF
  have hKr (H : ℝ≥0 × DLoc) (R : KilledDriver) (D D' : SwitchSlot → DrivingArray)
      (h : ∀ k, switchActive (switchAge α x.1 H) (switchPrefix α x.2 H).1
        (motherPath α (switchMass x.1 H) R) k → D k = D' k) : K ((H,R),D) = K ((H,R),D') := by
    unfold K lateCutKernel
    apply tsum_congr
    intro k
    by_cases hk : negJumpTime (motherPath α (switchMass x.1 H) R) k = ⊤
    · simp only [daughterBirthWeight_eq_zero_of_negJumpTime_eq_top R hk, zero_mul]
    · apply congrArg (N20.daughterBirthWeight α q (switchMass x.1 H) R k * ·)
      apply lintegral_congr
      intro p
      apply hrows H R _ _ _ (prependTag k p.2)
      intro l hl
      by_cases he : l = .late k
      · simp only [ite_eq_left he]
      · simp only [ite_eq_right he, h l hl]
  rw [← lintegral_indicator ((measurable_taggedDriverObservation hξ) hV₁)]
  change (∫⁻ p, test (taggedDriverObservation hξ p) ∂reassembledTilt hξ α x hq hneg) = _
  rw [lintegral_reassembledTilt_driving hξ α x hq hneg htest]
  congr 1
  let g (j : ℕ) (p : KilledDriver × (ℕ → DrivingArray)) :=
    N20.daughterBirthWeight α q x.1 p.1 j * ∫⁻ v, test (reassembleTaggedTree j (p.1, p.2, v)) ∂T'
  have hg (j : ℕ) : Measurable (g j) := by
    have hw : Measurable (fun p : KilledDriver × (ℕ → DrivingArray) =>
        N20.daughterBirthWeight α q x.1 p.1 j) :=
      (N20.measurable_daughterBirthWeight α q).comp
        (measurable_const.prodMk (measurable_fst.prodMk measurable_const))
    have ht : Measurable (fun p : (KilledDriver × (ℕ → DrivingArray)) × TaggedDrivingTree =>
        test (reassembleTaggedTree j (p.1.1, p.1.2, p.2))) :=
      (htest.comp (measurable_reassembleTaggedTree j)).comp
        (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    exact hw.mul ht.lintegral_prod_right'
  have hgprod (j : ℕ) : (∫⁻ d, ∫⁻ D, g j (d, D) ∂Q ∂κ) = ∫⁻ u, g j u ∂(κ.prod Q) :=
    (lintegral_prod _ (hg j).aemeasurable).symm
  change (∑' j, ∫⁻ d, ∫⁻ D, g j (d,D) ∂Q ∂κ) = _
  simp_rw [hgprod]
  rw [← lintegral_tsum fun j => (hg j).aemeasurable]
  let Z (p : KilledDriver × (ℕ → DrivingArray)) :=
    taggedLateCutData α x.2 D₀ (e n) (assembleDrivers p.1 p.2, fun _ => 0)
  let G (p : KilledDriver × (ℕ → DrivingArray)) := K ((Z p).1, (Z p).2.1)
  have hZ : Measurable Z := (measurable_taggedLateCutData α x.2 D₀ (e n)).comp
    (measurable_assembleDrivers.prodMk measurable_const)
  have hG : Measurable G := hK.comp (hZ.fst.prodMk hZ.snd.fst)
  have hfin : ∀ᵐ d ∂κ, jumpPowerSum (motherPath α x.1 d) q ⊤ ≠ ⊤ := by
    have hm : Measurable (fun d : KilledDriver => jumpPowerSum (motherPath α x.1 d) q ⊤) :=
      N28.measurable_jumpPowerSum_of_cell_history (α := α) (X := fun d : KilledDriver => motherPath α x.1 d)
        (fun t => measurable_cellProcess_eval measurable_const measurable_fst measurable_snd measurable_const α)
        (fun d => ⟨x.1,d.1.1,d.2,d.1.2,rfl⟩) q
    let B : Set KilledDriver := {d | jumpPowerSum (motherPath α x.1 d) q ⊤ ≠ ⊤}
    have hB : MeasurableSet B := hm (measurableSet_singleton ⊤).compl
    exact (ae_map_iff hd.aemeasurable hB).mpr (ae_driver_motherJumpPowerSum_ne_top (α := α) hξ x.2 hq hneg)
  have ht : ∀ᵐ p ∂κ.prod Q, (∑' j, g j p) = (A ×ˢ (univ : Set (ℕ → DrivingArray))).indicator G p := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hfin] with p hf
    rcases p with ⟨d,D⟩
    have he := sum_lateCut_rows x.2 hq.1 D₀ e n d D T' F hf
    have hG' : G (d,D) = lateCutKernel α x.1 q T' F
        ((jumpCutHistory (e n) d.1, jumpRestart (e n) d),
          selectSwitchRows D₀ (switchAge α x.1 (jumpCutHistory (e n) d.1))
            (switchPrefix α x.2 (jumpCutHistory (e n) d.1)).1
            (motherPath α (switchMass x.1 (jumpCutHistory (e n) d.1)) (jumpRestart (e n) d))
            (negJumpTime (motherPath α x.1 d)) D) := by
      have hh : (fun k u => assembleDrivers d D (u ++ [k])) = D :=
        funext fun _ => funext fun _ => assembleDrivers_append d D _ _
      simp only [G, Z, K, taggedLateCutData, assembleDrivers_nil, hh]
    classical
    by_cases hd' : d ∈ A
    · rw [indicator_of_mem (show (d,D) ∈ A ×ˢ (univ : Set (ℕ → DrivingArray)) from ⟨hd', mem_univ _⟩), hG']
      exact he.trans (ite_eq_left hd')
    · rw [indicator_of_notMem (show (d,D) ∉ A ×ˢ (univ : Set (ℕ → DrivingArray)) from fun hh => hd' hh.1)]
      exact he.trans (ite_eq_right hd')
  rw [lintegral_congr_ae ht, lintegral_indicator (hA.prod MeasurableSet.univ),
    ← Measure.restrict_prod_eq_prod_univ]
  have hpush : ((μ.restrict U).prod Q).map (Prod.map dₖ id) = (κ.restrict A).prod Q := by
    have hr := Measure.restrict_map (μ := μ) hd hA
    change ((μ.restrict U).prod Q).map (Prod.map dₖ id) = (κ.restrict A).prod Q
    rw [← Measure.map_prod_map _ _ hd measurable_id, Measure.map_id]
    exact congrArg (fun m => m.prod Q) hr.symm
  rw [← hpush, lintegral_map hG (hd.prodMap measurable_id)]
  have he (d : E) (D : ℕ → DrivingArray) :
      G (dₖ d, D) = K ((H d, jumpRestart (e n) (dₖ d)),
        selectSwitchRows D₀ (switchAge α x.1 (H d)) (switchPrefix α x.2 (H d)).1
          (motherPath α (switchMass x.1 (H d)) (jumpRestart (e n) (dₖ d)))
          (negJumpTime (motherPath α x.1 (dₖ d))) D) := by
    have hh : (fun k u => assembleDrivers (dₖ d) D (u ++ [k])) = D :=
      funext fun _ => funext fun _ => assembleDrivers_append (dₖ d) D _ _
    simp only [G, Z, H, taggedLateCutData, assembleDrivers_nil, hh]
  let J (p : E × (ℕ → DrivingArray)) := K ((H p.1, jumpRestart (e n) (dₖ p.1)),
    selectSwitchRows D₀ (switchAge α x.1 (H p.1)) (switchPrefix α x.2 (H p.1)).1
      (motherPath α (switchMass x.1 (H p.1)) (jumpRestart (e n) (dₖ p.1)))
      (negJumpTime (motherPath α x.1 (dₖ p.1))) p.2)
  change (∫⁻ p, G (Prod.map dₖ id p) ∂(μ.restrict U).prod Q) = _
  rw [lintegral_congr (fun p => show G (Prod.map dₖ id p) = J p from he p.1 p.2)]
  exact lintegral_liveSwitchFactorization hξ M' D₀ x.2 hq hneg e n hK hKr

/-- The daughter born at the cut and all earlier rows remain fixed
while the continuing mother is given her own daughter array. -/
@[expose] def joinLateSwitchRows (A : DrivingArray) (B D : ℕ → DrivingArray) :
    SwitchSlot → DrivingArray
  | .tagged => A
  | .early k => B k
  | .late k => D k

private theorem measurable_joinLateSwitchRows (A : DrivingArray) (B : ℕ → DrivingArray) :
    Measurable (joinLateSwitchRows A B) := by
  apply Measurable.of_eval
  rintro (_ | k | k)
  · exact measurable_const
  · exact measurable_const
  · exact measurable_pi_apply k

set_option maxHeartbeats 600000 in
/-- Given the stopped history and the ordinary side rows, the weighted
late kernel is the tilted mother restarted at the mass in that history.
The normalization factor is the power of the mother's restart mass. -/
theorem lintegral_lateCutKernel_reassembled_mother
    {α x q : ℝ} (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (H : ℝ≥0 × DLoc) (A : DrivingArray) (B : ℕ → DrivingArray)
    {F : LateCutData → ℝ≥0∞} (hF : Measurable F) :
    let m : PositiveMass := ⟨switchMass x H, mul_pos hx (Real.exp_pos _)⟩
    let κ := μ.map dₖ
    let M' := (M).map da
    let T := tiltedTreeKernel hξ α hq hneg ⟨1, one_pos⟩
    let T' := T.map (taggedDriverObservation hξ)
    (∫⁻ R, ∫⁻ D, lateCutKernel α x q T' F ((H, R), joinLateSwitchRows A B D)
      ∂(Measure.infinitePi fun _ : ℕ => M') ∂κ) =
      ENNReal.ofReal (m.1 ^ q) * ∫⁻ p,
        let p' := taggedDriverObservation hξ p
        F ((H, p'.1 []), joinLateSwitchRows A B (fun j u => p'.1 (u ++ [j])), p'.2)
        ∂reassembledTilt hξ α m hq hneg := by
  intro m κ M' T T'
  let Q := Measure.infinitePi fun _ : ℕ => M'
  let : IsProbabilityMeasure μ := hξ.isProbabilityMeasure
  let : IsProbabilityMeasure T :=
    (isMarkovKernel_tiltedTreeKernel hξ α hq hneg).isProbabilityMeasure ⟨1, one_pos⟩
  let : IsProbabilityMeasure T' :=
    (Measure.isProbabilityMeasure_map_iff (measurable_taggedDriverObservation hξ).aemeasurable).2 inferInstance
  let : IsProbabilityMeasure M' := inferInstanceAs (IsProbabilityMeasure ((M).map da))
  let G (p : TaggedDrivingTree) :=
    F ((H, p.1 []), joinLateSwitchRows A B (fun j u => p.1 (u ++ [j])), p.2)
  have hr : Measurable (fun p : TaggedDrivingTree => fun j u => p.1 (u ++ [j])) :=
    Measurable.of_eval fun j => Measurable.of_eval fun u => (measurable_pi_apply (u ++ [j])).comp measurable_fst
  have hh : Measurable (fun p : TaggedDrivingTree => (H, p.1 [])) :=
    measurable_const.prodMk ((measurable_pi_apply []).comp measurable_fst)
  have hG := hF.comp (hh.prodMk (((measurable_joinLateSwitchRows A B).comp hr).prodMk measurable_snd))
  have hlaw := lintegral_reassembledTilt_driving hξ α m hq hneg (F := G) hG
  change _ = ENNReal.ofReal (m.1 ^ q) *
    (∫⁻ p, G (taggedDriverObservation hξ p) ∂reassembledTilt hξ α m hq hneg)
  rw [hlaw, ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos m.2 q)).ne'
    ENNReal.ofReal_ne_top, one_mul]
  let J (k : ℕ) (u : KilledDriver × (ℕ → DrivingArray)) :=
    N20.daughterBirthWeight α q m.1 u.1 k *
      ∫⁻ p, G (reassembleTaggedTree k (u.1, u.2, p)) ∂T'
  have hJ (k : ℕ) : Measurable (J k) := by
    let I := KilledDriver × (ℕ → DrivingArray)
    have hw : Measurable (fun u : I => N20.daughterBirthWeight α q m.1 u.1 k) :=
      (N20.measurable_daughterBirthWeight α q).comp
        (measurable_const.prodMk (measurable_fst.prodMk measurable_const))
    let P (p : I × TaggedDrivingTree) : ReassemblyInput KilledDriver := (p.1.1, p.1.2, p.2)
    have hP : Measurable P := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
    have ht := (hG.comp (measurable_reassembleTaggedTree k)).comp hP
    have H := hw.mul (ht.lintegral_prod_right' (ν := T'))
    exact H
  have he (k : ℕ) (R : KilledDriver) (D : ℕ → DrivingArray) (p : TaggedDrivingTree) :
      G (reassembleTaggedTree k (R,D,p)) =
        F ((H,R), (fun l => if l = .late k then p.1 else joinLateSwitchRows A B D l), prependTag k p.2) := by
    have hslots : joinLateSwitchRows A B (fun j => if j = k then p.1 else D j) =
        (fun l => if l = .late k then p.1 else joinLateSwitchRows A B D l) := by
      funext l
      cases l <;> simp [joinLateSwitchRows]
    simp only [G, reassembleTaggedTree, assembleTreeSamples_nil, assembleTreeSamples_append, hslots]
  have hK (R : KilledDriver) (D : ℕ → DrivingArray) :
      lateCutKernel α x q T' F ((H, R), joinLateSwitchRows A B D) = ∑' k, J k (R,D) := by
    unfold lateCutKernel
    apply tsum_congr
    intro k
    unfold J
    apply congrArg (N20.daughterBirthWeight α q m.1 R k * ·)
    exact lintegral_congr fun p => (he k R D p).symm
  simp_rw [hK]
  have hJright (k : ℕ) (R : KilledDriver) : Measurable (fun D : ℕ → DrivingArray => J k (R,D)) :=
    (hJ k).comp (measurable_const.prodMk measurable_id)
  have hJleft (k : ℕ) : Measurable (fun R : KilledDriver => ∫⁻ D, J k (R,D) ∂Q) :=
    (hJ k).lintegral_prod_right'
  simp_rw [lintegral_tsum fun k => (hJright k _).aemeasurable]
  rw [lintegral_tsum fun k => (hJleft k).aemeasurable]

set_option maxHeartbeats 1000000 in
/-- The restarted mother has the tilted law at her new mass,
independent of the ordinary daughter at the cut and all earlier rows.
The stopped prefix is weighted by the ratio of the two birth powers. -/
theorem lintegral_taggedLateRootCut_reassembledTilt_product
    (D₀ : DrivingArray) {α q : ℝ} (x : PositiveMass)
    (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (e : ℕ → JumpCutIndex) (n : ℕ) {F : LateCutData → ℝ≥0∞} (hF : Measurable F)
    (hrows : ∀ (H : ℝ≥0 × DLoc) (R : KilledDriver) (D D' : SwitchSlot → DrivingArray),
      (∀ k, switchActive (switchAge α x.1 H) (switchPrefix α x.2 H).1
        (motherPath α (switchMass x.1 H) R) k → D k = D' k) →
      ∀ p, F ((H, R), D, p) = F ((H, R), D', p)) :
    let V := taggedDriverObservation hξ ⁻¹' taggedLateRootEvent α x.1 e n
    let H (d : E) := jumpCutHistory (e n) (dₖ d).1
    let U := {d : E | firstLiveJump e n (dₖ d)}
    let M' := (M).map da
    let Q := Measure.infinitePi fun _ : ℕ => M'
    let mass (H : ℝ≥0 × DLoc) : PositiveMass := ⟨switchMass x.1 H, mul_pos x.2 (Real.exp_pos _)⟩
    (∫⁻ p in V, F (taggedLateCutData α x.2 D₀ (e n) (taggedDriverObservation hξ p))
      ∂reassembledTilt hξ α x hq hneg) =
      (ENNReal.ofReal (x.1 ^ q))⁻¹ *
        ∫⁻ H, ENNReal.ofReal ((mass H).1 ^ q) *
          (∫⁻ (w : DrivingArray × (ℕ → DrivingArray)), ∫⁻ p,
            let p' := taggedDriverObservation hξ p
            F ((H, p'.1 []), joinLateSwitchRows w.1 w.2 (fun j u => p'.1 (u ++ [j])), p'.2)
            ∂reassembledTilt hξ α (mass H) hq hneg ∂(M'.prod Q)) ∂((μ.restrict U).map H) := by
  intro V H U M' Q mass
  let : IsProbabilityMeasure μ := hξ.isProbabilityMeasure
  let κ := μ.map dₖ
  let T := tiltedTreeKernel hξ α hq hneg ⟨1, one_pos⟩
  let T' := T.map (taggedDriverObservation hξ)
  let : IsProbabilityMeasure T :=
    (isMarkovKernel_tiltedTreeKernel hξ α hq hneg).isProbabilityMeasure ⟨1, one_pos⟩
  let : IsProbabilityMeasure T' :=
    (Measure.isProbabilityMeasure_map_iff (measurable_taggedDriverObservation hξ).aemeasurable).2 inferInstance
  let : IsProbabilityMeasure κ := inferInstanceAs (IsProbabilityMeasure (μ.map dₖ))
  let : IsProbabilityMeasure M' := inferInstanceAs (IsProbabilityMeasure ((M).map da))
  let S := Measure.infinitePi fun _ : SwitchSlot => M'
  let I := DrivingArray × (ℕ → DrivingArray)
  let C := M'.prod Q
  let K := lateCutKernel α x.1 q T' F
  have hK : Measurable K := lintegral_lateCutKernel_measurable α x.1 q hF
  rw [lintegral_taggedLateRootCut_reassembledTilt hξ D₀ x hq hneg e n hF hrows]
  congr 1
  let L := (μ.restrict U).map H
  let P (p : (ℝ≥0 × DLoc) × (KilledDriver × (SwitchSlot → DrivingArray))) := ((p.1, p.2.1), p.2.2)
  have hP : Measurable P := (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  let E₁ : (((ℝ≥0 × DLoc) × KilledDriver) × (SwitchSlot → DrivingArray)) ≃ᵐ
      ((ℝ≥0 × DLoc) × (KilledDriver × (SwitchSlot → DrivingArray))) := MeasurableEquiv.prodAssoc
  have hAssoc : ((L.prod κ).prod S).map E₁ = L.prod (κ.prod S) := Measure.prodAssoc_prod
  change (∫⁻ p, K p ∂(L.prod κ).prod S) = _
  calc
    _ = ∫⁻ p, K (P p) ∂L.prod (κ.prod S) := by
      rw [← hAssoc]
      have hPe (p : ((ℝ≥0 × DLoc) × KilledDriver) × (SwitchSlot → DrivingArray)) : P (E₁ p) = p := by
        cases p with
        | mk p D => cases p; rfl
      have hh := lintegral_map (μ := (L.prod κ).prod S) (hK.comp hP) E₁.measurable
      simpa only [Function.comp_apply, hPe] using hh.symm
    _ = _ := by
      change (∫⁻ p, (K ∘ P) p ∂L.prod (κ.prod S)) = _
      rw [lintegral_prod _ (hK.comp hP).aemeasurable]
      apply lintegral_congr
      intro h
      let join (w : I × (ℕ → DrivingArray)) := joinLateSwitchRows w.1.1 w.1.2 w.2
      have hj : Measurable join := by
        apply Measurable.of_eval
        rintro (_ | k | k)
        · exact measurable_fst.fst
        · exact (measurable_pi_apply k).comp measurable_fst.snd
        · exact (measurable_pi_apply k).comp measurable_snd
      let split (D : SwitchSlot → DrivingArray) : I × (ℕ → DrivingArray) :=
        ((D .tagged, fun j => D (.early j)), fun j => D (.late j))
      have hsplit : Measurable split :=
        ((measurable_pi_apply SwitchSlot.tagged).prodMk
          (Measurable.of_eval fun j => measurable_pi_apply (SwitchSlot.early j))).prodMk
          (Measurable.of_eval fun j => measurable_pi_apply (SwitchSlot.late j))
      have hjs (D : SwitchSlot → DrivingArray) : join (split D) = D := by
        funext k
        cases k <;> rfl
      have hmap : S.map split = C.prod Q := map_freshSwitchRows M'
      let J (p : KilledDriver × (I × (ℕ → DrivingArray))) := K ((h, p.1), join p.2)
      have hJ : Measurable J := hK.comp ((measurable_const.prodMk measurable_fst).prodMk (hj.comp measurable_snd))
      have he : (∫⁻ p : KilledDriver × (SwitchSlot → DrivingArray), K ((h,p.1),p.2) ∂κ.prod S) =
          ∫⁻ p : KilledDriver × (I × (ℕ → DrivingArray)), J p ∂κ.prod (C.prod Q) := by
        rw [← hmap]
        have hprod : (κ.prod S).map (Prod.map id split) = κ.prod (S.map split) := by
          rw [← Measure.map_prod_map _ _ measurable_id hsplit, Measure.map_id]
        rw [← hprod, lintegral_map hJ (measurable_id.prodMap hsplit)]
        apply lintegral_congr
        intro p
        change K ((h,p.1),p.2) = K ((h,p.1),join (split p.2))
        rw [hjs]
      change (∫⁻ p : KilledDriver × (SwitchSlot → DrivingArray), K ((h,p.1),p.2) ∂κ.prod S) = _
      rw [he, lintegral_prod _ hJ.aemeasurable]
      have hinner (R : KilledDriver) :
          (∫⁻ p, J (R,p) ∂C.prod Q) = ∫⁻ w, ∫⁻ D, J (R,(w,D)) ∂Q ∂C :=
        lintegral_prod _ (hJ.comp (measurable_const.prodMk measurable_id)).aemeasurable
      have hsum : (∫⁻ R, ∫⁻ p, J (R,p) ∂C.prod Q ∂κ) =
          ∫⁻ R, ∫⁻ w, ∫⁻ D, J (R,(w,D)) ∂Q ∂C ∂κ := lintegral_congr hinner
      change (∫⁻ R, ∫⁻ p, J (R,p) ∂C.prod Q ∂κ) = _
      rw [hsum]
      let swap (p : (KilledDriver × I) × (ℕ → DrivingArray)) := (p.1.1, p.1.2, p.2)
      have hswap : Measurable swap := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
      have hswapJ := hJ.comp hswap
      rw [lintegral_lintegral_swap (μ := κ) (ν := C)
        (f := fun R w => ∫⁻ D, J (R,(w,D)) ∂Q) (hswapJ.lintegral_prod_right' (ν := Q)).aemeasurable]
      let G (w : I) := ∫⁻ p, (fun p' : TaggedDrivingTree =>
        F ((h,p'.1 []), joinLateSwitchRows w.1 w.2 (fun j u => p'.1 (u ++ [j])), p'.2))
          (taggedDriverObservation hξ p) ∂reassembledTilt hξ α (mass h) hq hneg
      have hGpart : Measurable (fun p : I × TaggedTree E =>
          F ((h, (taggedDriverObservation hξ p.2).1 []),
            joinLateSwitchRows p.1.1 p.1.2 (fun j u => (taggedDriverObservation hξ p.2).1 (u ++ [j])),
            (taggedDriverObservation hξ p.2).2)) := by
        have hO := (measurable_taggedDriverObservation hξ).comp (measurable_snd :
          Measurable (fun p : I × TaggedTree E => p.2))
        have hr : Measurable (fun p : I × TaggedTree E => fun j u => (taggedDriverObservation hξ p.2).1 (u ++ [j])) :=
          Measurable.of_eval fun j => Measurable.of_eval fun u => (measurable_pi_apply (u ++ [j])).comp hO.fst
        have hjoin : Measurable (fun p : I × TaggedTree E =>
            joinLateSwitchRows p.1.1 p.1.2 (fun j u => (taggedDriverObservation hξ p.2).1 (u ++ [j]))) := by
          apply Measurable.of_eval
          rintro (_ | k | k)
          · exact measurable_fst.fst
          · exact (measurable_pi_apply k).comp measurable_fst.snd
          · exact hr.eval (a := k)
        exact hF.comp ((measurable_const.prodMk ((measurable_pi_apply []).comp hO.fst)).prodMk
          (hjoin.prodMk hO.snd))
      have hG : Measurable G := by
        let := isProbabilityMeasure_of_isTiltedLaw (isCellDriving_iidTree hξ) (mass h).2 hq hneg
          (isTiltedLaw_reassembledTilt hξ α (mass h) hq hneg)
        exact hGpart.lintegral_prod_right'
      have hpoint (w : I) : (∫⁻ R, ∫⁻ D, J (R,(w,D)) ∂Q ∂κ) =
          ENNReal.ofReal ((mass h).1 ^ q) * G w :=
        lintegral_lateCutKernel_reassembled_mother hξ x.2 hq hneg h w.1 w.2 hF
      exact (lintegral_congr hpoint).trans (lintegral_const_mul _ hG)

/-- At the first retained split with the mark in the mother,
the ordinary daughter is independent of the tilted continuation
conditional on the stopped mother history. -/
theorem lintegral_taggedLateRootCut_reassembledTilt_first_retained_split
    (D₀ : DrivingArray) {α q : ℝ} (x : PositiveMass)
    (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (e : ℕ → JumpCutIndex) (n : ℕ) {b : ℝ} (hb : 0 < b) {F : LateCutData → ℝ≥0∞} (hF : Measurable F)
    (hrows : ∀ (H : ℝ≥0 × DLoc) (R : KilledDriver) (D D' : SwitchSlot → DrivingArray),
      (∀ k, switchActive (switchAge α x.1 H) (switchPrefix α x.2 H).1
        (motherPath α (switchMass x.1 H) R) k → D k = D' k) →
      ∀ p, F ((H, R), D, p) = F ((H, R), D', p)) :
    let V := taggedDriverObservation hξ ⁻¹' taggedLateRootEvent α x.1 e n
    let H (d : E) := jumpCutHistory (e n) (dₖ d).1
    let U := {d : E | firstLiveJump e n (dₖ d)}
    let M' := (M).map da
    let Q := Measure.infinitePi fun _ : ℕ => M'
    let mass (H : ℝ≥0 × DLoc) : PositiveMass := ⟨switchMass x.1 H, mul_pos x.2 (Real.exp_pos _)⟩
    let G := fun p => taggedLateCutData α x.2 D₀ (e n) (taggedDriverObservation hξ p)
    let A := {w : ℝ≥0 × DLoc | T68R.FirstRetainedRawSplit x.1 b w.1 w.2.1}
    (∫⁻ p in V ∩ (fun p => (G p).1.1) ⁻¹' A, F (taggedLateCutData α x.2 D₀ (e n) (taggedDriverObservation hξ p))
      ∂reassembledTilt hξ α x hq hneg) =
      (ENNReal.ofReal (x.1 ^ q))⁻¹ *
        ∫⁻ H in A, ENNReal.ofReal ((mass H).1 ^ q) *
          (∫⁻ (w : DrivingArray × (ℕ → DrivingArray)), ∫⁻ p,
            let p' := taggedDriverObservation hξ p
            F ((H, p'.1 []), joinLateSwitchRows w.1 w.2 (fun j u => p'.1 (u ++ [j])), p'.2)
            ∂reassembledTilt hξ α (mass H) hq hneg ∂(M'.prod Q)) ∂((μ.restrict U).map H) := by
  intro V H U M' Q mass G A
  let J := (fun z : LateCutData => z.1.1) ⁻¹' A
  have hA : MeasurableSet A := T68R.measurableSet_firstRetainedRawSplit x.1 hb
  have hJ : MeasurableSet J := measurable_fst.fst hA
  have hrows' : ∀ (H : ℝ≥0 × DLoc) (R : KilledDriver) (D D' : SwitchSlot → DrivingArray),
      (∀ k, switchActive (switchAge α x.1 H) (switchPrefix α x.2 H).1
        (motherPath α (switchMass x.1 H) R) k → D k = D' k) →
      ∀ p, J.indicator F ((H, R), D, p) = J.indicator F ((H, R), D', p) := by
    intro H R D D' he p
    change (if H ∈ A then F ((H, R), D, p) else 0) =
      (if H ∈ A then F ((H, R), D', p) else 0)
    by_cases h : H ∈ A
    · rw [ite_eq_left h, ite_eq_left h, hrows H R D D' he p]
    · rw [ite_eq_right h, ite_eq_right h]
  have hw := lintegral_taggedLateRootCut_reassembledTilt_product hξ D₀ x hq hneg e n
    (hF.indicator hJ) hrows'
  change (∫⁻ p in V, J.indicator F (G p) ∂reassembledTilt hξ α x hq hneg) = _ at hw
  have hleft : (fun p => J.indicator F (G p)) =
      ((fun p => (G p).1.1) ⁻¹' A).indicator (fun p => F (G p)) := rfl
  have hG : Measurable G :=
    (measurable_taggedLateCutData α x.2 D₀ (e n)).comp (measurable_taggedDriverObservation hξ)
  rw [hleft, lintegral_indicator (hG.fst.fst hA), Measure.restrict_restrict (hG.fst.fst hA), inter_comm] at hw
  rw [← lintegral_indicator hA]
  refine hw.trans (congrArg ((ENNReal.ofReal (x.1 ^ q))⁻¹ * ·) (lintegral_congr fun t => ?_))
  by_cases ht : t ∈ A
  · rw [Set.indicator_of_mem ht]
    apply congrArg (ENNReal.ofReal ((mass t).1 ^ q) * ·)
    exact lintegral_congr fun w => lintegral_congr fun p => Set.indicator_of_mem
      (show ((t, (taggedDriverObservation hξ p).1 []),
        joinLateSwitchRows w.1 w.2 (fun j u => (taggedDriverObservation hξ p).1 (u ++ [j])),
        (taggedDriverObservation hξ p).2) ∈ J from ht) _
  · rw [Set.indicator_of_notMem ht]
    have he (R : KilledDriver) (D : SwitchSlot → DrivingArray) (p : ℕ → ℕ) :
        J.indicator F ((t, R), D, p) = 0 :=
      Set.indicator_of_notMem (show ((t, R), D, p) ∉ J from ht) _
    simp only [he, lintegral_zero, mul_zero]

end GrowthFragmentationMartingales.T68W
