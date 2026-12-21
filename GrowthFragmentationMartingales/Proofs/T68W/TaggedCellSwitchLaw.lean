/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.TaggedRows
public import GrowthFragmentationMartingales.Proofs.T42.ReassembledReadback

public section

open Set MeasureTheory
open BGW.Skorokhod (DLoc)
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

open N6 N21

/-- The restarted mother and her earlier daughters. -/
abbrev OrdinarySwitchRows := DrivingArray × (ℕ → DrivingArray)

/-- The two ordinary parts of the switch as read in the original array. -/
@[expose] noncomputable def ordinarySwitchRows {x : ℝ} (α : ℝ) (hx : 0 < x)
    (D₀ : DrivingArray) (i : JumpCutIndex) (d : KilledDriver) (D : ℕ → DrivingArray) :
    OrdinarySwitchRows :=
  ((originalSwitchTrees α hx D₀ i d D).1, (originalSwitchTrees α hx D₀ i d D).2.2)

theorem measurable_ordinarySwitchRows {x : ℝ} (α : ℝ) (hx : 0 < x)
    (D₀ : DrivingArray) (i : JumpCutIndex) :
    Measurable (fun p : KilledDriver × (ℕ → DrivingArray) =>
      ordinarySwitchRows α hx D₀ i p.1 p.2) :=
  (measurable_originalSwitchTrees α hx D₀ i).fst.prodMk
    (measurable_originalSwitchTrees α hx D₀ i).snd.snd

/-- Replacing the row at the tagged birth leaves the ordinary rows
of that switch intact. Distinct live switch slots select distinct
birth times, including when some of the rows are dormant. -/
theorem ordinarySwitchRows_congr_off_tag {α x : ℝ} (hx : 0 < x)
    (D₀ : DrivingArray) (i : JumpCutIndex) (d : KilledDriver)
    {D D' : ℕ → DrivingArray} {j : ℕ}
    (hj : negJumpTime (motherPath α x d) j = (switchAge α x (jumpCutHistory i d.1) : ℝ≥0∞))
    (hD : ∀ k, k ≠ j → D k = D' k) :
    ordinarySwitchRows α hx D₀ i d D = ordinarySwitchRows α hx D₀ i d D' := by
  let H := jumpCutHistory i d.1
  let R := jumpRestart i d
  let s := switchAge α x H
  let before := (switchPrefix α hx H).1
  let after := motherPath α (switchMass x H) R
  let time := negJumpTime (motherPath α x d)
  let select (D : ℕ → DrivingArray) := selectSwitchRows D₀ s before after time D
  have H (k : SwitchSlot) (hk : k ≠ .tagged) : select D k = select D' k := by
    change maskSwitchRows D₀ s before after time (fun k => D (alignedRank time (switchTarget s before after k))) k =
      maskSwitchRows D₀ s before after time (fun k => D' (alignedRank time (switchTarget s before after k))) k
    unfold maskSwitchRows
    split_ifs with h
    · apply hD
      intro he
      have ha := alignedRank_spec h.2
      have ht : switchTarget s before after k = switchTarget s before after .tagged :=
        ha.symm.trans ((congrArg time he).trans hj)
      exact hk (switchTarget_injOn s before after h.1 ENNReal.coe_ne_top ht)
    · rfl
  change (assembleDrivers R (fun j => select D (.late j)), fun j => select D (.early j)) =
    (assembleDrivers R (fun j => select D' (.late j)), fun j => select D' (.early j))
  exact Prod.ext (congrArg (assembleDrivers R) (funext fun j => H (.late j) (by simp)))
    (funext fun j => H (.early j) (by simp))

/-- The stopped history may be reweighted by the selected birth while
the restarted mother and the earlier daughters retain their ordinary
array laws. An independent continuation can have any probability law. -/
theorem lintegral_weighted_ordinarySwitchRows
    {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    {μ : Measure Ω} {ν : Measure V} [IsProbabilityMeasure ν]
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (D₀ : DrivingArray)
    {α x q : ℝ} (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (e : ℕ → JumpCutIndex) (n : ℕ)
    {F : ((ℝ≥0 × DLoc) × OrdinarySwitchRows) × V → ℝ≥0∞} (hF : Measurable F)
    (hrows : ∀ (H : ℝ≥0 × DLoc) (R : KilledDriver) (D D' : SwitchSlot → DrivingArray),
      (∀ k, switchActive (switchAge α x H) (switchPrefix α hx H).1
        (motherPath α (switchMass x H) R) k → D k = D' k) →
      ∀ v, F ((H, ((switchTrees R D).1, (switchTrees R D).2.2)), v) =
        F ((H, ((switchTrees R D').1, (switchTrees R D').2.2)), v)) :
    let d (w : Ω) : KilledDriver := drivingArray hξ w []
    let H (w : Ω) := jumpCutHistory (e n) (d w).1
    let D (w : Ω) (j : ℕ) (u : Ulam) := drivingArray hξ w (u ++ [j])
    let U := {w | firstLiveJump e n (d w)}
    let M := μ.map (drivingArray hξ)
    (∫⁻ w in U, switchBirthWeight α q hx (H w) *
        (∫⁻ v, F ((H w, ordinarySwitchRows α hx D₀ (e n) (d w) (D w)), v) ∂ν) ∂μ) =
      ∫⁻ H, switchBirthWeight α q hx H *
        (∫⁻ p, F ((H, p.1), p.2) ∂((M.prod (Measure.infinitePi fun _ : ℕ => M)).prod ν))
        ∂((μ.restrict U).map H) := by
  intro d H D U M
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (μ.map (drivingArray hξ)))
  let I : Measure (ℕ → DrivingArray) := Measure.infinitePi fun _ => M
  let G (p : (ℝ≥0 × DLoc) × (DrivingArray × DrivingArray × (ℕ → DrivingArray))) :=
    switchBirthWeight α q hx p.1 * ∫⁻ v, F ((p.1, (p.2.1, p.2.2.2)), v) ∂ν
  have hm : Measurable (fun p : ((ℝ≥0 × DLoc) × (DrivingArray × DrivingArray × (ℕ → DrivingArray))) × V =>
      F ((p.1.1, (p.1.2.1, p.1.2.2.2)), p.2)) :=
    hF.comp ((measurable_fst.fst.prodMk
      (measurable_fst.snd.fst.prodMk measurable_fst.snd.snd.snd)).prodMk measurable_snd)
  have hG : Measurable G :=
    ((measurable_switchBirthWeight α q hx).comp measurable_fst).mul hm.lintegral_prod_right'
  refine (lintegral_original_switch_readouts hξ D₀ hx hq hneg e n hG ?_).trans ?_
  · intro H R D D' h
    exact congrArg (switchBirthWeight α q hx H * ·) (lintegral_congr (hrows H R D D' h))
  change (∫⁻ p, G p ∂(((μ.restrict U).map H).prod (M.prod (M.prod I)))) = _
  rw [lintegral_prod _ hG.aemeasurable]
  apply lintegral_congr
  intro H
  let g (p : OrdinarySwitchRows) := ∫⁻ v, F ((H, p), v) ∂ν
  have hg' : Measurable (fun p : OrdinarySwitchRows × V => F ((H, p.1), p.2)) :=
    hF.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hg : Measurable g := hg'.lintegral_prod_right'
  have hg₂ : Measurable (fun p : DrivingArray × (DrivingArray × (ℕ → DrivingArray)) =>
      g (p.1, p.2.2)) := hg.comp (measurable_fst.prodMk measurable_snd.snd)
  simp_rw [G]
  rw [lintegral_const_mul _ hg₂, lintegral_prod _ hg₂.aemeasurable,
    lintegral_prod _ hg'.aemeasurable, lintegral_prod _ hg.aemeasurable]
  congr 1
  apply lintegral_congr
  intro a
  change (∫⁻ p : DrivingArray × (ℕ → DrivingArray), g (a, p.2) ∂(M.prod I)) = _
  have hga : Measurable (fun y : ℕ → DrivingArray => g (a, y)) :=
    hg.comp (measurable_const.prodMk measurable_id)
  exact (measurePreserving_snd (μ := M) (ν := I)).lintegral_comp hga


section

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {ξ : E → Path} {ζ : E → ℝ≥0∞}
variable {c : Characteristics} (hξ : IsDriver c ξ ζ μ)

local notation "driver" => (fun w : E => ((N4.driverPath hξ w, ζ w) : KilledDriver))
local notation "rows" => (fun W : Ulam → E => fun j u => driver (W (u ++ [j])))

/-- The selected leaf makes its first switch at this first representative
of a live root jump. -/
@[expose] def taggedRootCutEvent (α x : ℝ) (e : ℕ → JumpCutIndex) (n : ℕ) :
    Set (TaggedTree E) :=
  {p | firstLiveJump e n (driver (p.1 [])) ∧
    negJumpTime (motherPath α x (driver (p.1 []))) (p.2 0) =
      (switchAge α x (jumpCutHistory (e n) (driver (p.1 [])).1) : ℝ≥0∞)}

theorem measurableSet_taggedRootCutEvent (α x : ℝ) (e : ℕ → JumpCutIndex) (n : ℕ) :
    MeasurableSet (taggedRootCutEvent hξ α x e n) := by
  let d (p : TaggedTree E) := driver (p.1 [])
  have hd : Measurable d := ((N4.measurable_driverPath hξ).prodMk hξ.measurable_lifetime).comp
    ((measurable_pi_apply []).comp measurable_fst)
  have he (j : ℕ) : Measurable (fun v : KilledDriver => negJumpTime (motherPath α x v) j) :=
    (measurable_ranked_cellProcess (x := fun _ => x) measurable_const measurable_fst measurable_snd α j).1
  have ht := (measurable_from_prod_countable_left (f := fun p : KilledDriver × ℕ =>
    negJumpTime (motherPath α x p.1) p.2) he).comp
    (hd.prodMk ((measurable_pi_apply 0).comp measurable_snd))
  have hs := measurable_coe_nnreal_ennreal.comp
    ((measurable_switchAge α x).comp ((measurable_jumpCutHistory (e n)).comp hd.fst))
  exact (hd (measurableSet_firstLiveJump e n)).inter (measurableSet_eq_fun ht hs)

/-- Observe the stopped history, the ordinary restart rows, and the
tagged subtree with its own leaf. -/
@[expose] noncomputable def taggedRootCutData {x : ℝ} (α : ℝ) (hx : 0 < x)
    (D₀ : DrivingArray) (i : JumpCutIndex) (p : TaggedTree E) :
    ((ℝ≥0 × DLoc) × OrdinarySwitchRows) × TaggedTree E :=
  let d := driver (p.1 [])
  ((jumpCutHistory i d.1, ordinarySwitchRows α hx D₀ i d (rows p.1)),
    (fun u => p.1 (u ++ [p.2 0]), fun k => p.2 (k+1)))

theorem measurable_taggedRootCutData {x : ℝ} (α : ℝ) (hx : 0 < x)
    (D₀ : DrivingArray) (i : JumpCutIndex) :
    Measurable (taggedRootCutData hξ α hx D₀ i) := by
  have hb : Measurable driver := (N4.measurable_driverPath hξ).prodMk hξ.measurable_lifetime
  have hd := hb.comp ((measurable_pi_apply []).comp (measurable_fst : Measurable (Prod.fst : TaggedTree E → _)))
  have hr : Measurable (fun p : TaggedTree E => rows p.1) :=
    Measurable.of_eval fun j => Measurable.of_eval fun u =>
      hb.comp ((measurable_pi_apply (u ++ [j])).comp measurable_fst)
  have htail : Measurable (fun p : TaggedTree E => fun u => p.1 (u ++ [p.2 0])) := by
    apply Measurable.of_eval
    intro u
    exact (measurable_from_prod_countable_left (f := fun p : (Ulam → E) × ℕ => p.1 (u ++ [p.2]))
      (fun j => measurable_pi_apply (u ++ [j]))).comp
      (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
  exact (((measurable_jumpCutHistory i).comp hd.fst).prodMk
    ((measurable_ordinarySwitchRows α hx D₀ i).comp (hd.prodMk hr))).prodMk
      (htail.prodMk (Measurable.of_eval fun k => (measurable_pi_apply (k+1)).comp measurable_snd))

private theorem taggedRootCutData_reassembled {x : ℝ} (α : ℝ) (hx : 0 < x)
    (D₀ : DrivingArray) (i : JumpCutIndex) (j : ℕ) (d : E) (D : ℕ → Ulam → E) (p : TaggedTree E)
    (hj : negJumpTime (motherPath α x (driver d)) j = (switchAge α x (jumpCutHistory i (driver d).1) : ℝ≥0∞)) :
    taggedRootCutData hξ α hx D₀ i (reassembleTaggedTree j (d, D, p)) =
      ((jumpCutHistory i (driver d).1, ordinarySwitchRows α hx D₀ i (driver d)
        (fun j u => driver (D j u))), p) := by
  change ((_ , ordinarySwitchRows α hx D₀ i (driver d) (rows
    (reassembleTaggedTree j (d, D, p)).1)), _) = _
  apply Prod.ext
  · refine Prod.ext ?_ ?_
    · rfl
    · apply ordinarySwitchRows_congr_off_tag hx D₀ i (driver d) hj
      intro k hk
      funext u
      simp [reassembleTaggedTree, hk]
  · apply Prod.ext
    · funext u
      simp [reassembleTaggedTree, prependTag]
    · cases p
      rfl

/-- On one live root cut in the reassembled tilted law, the birth
weight belongs to the stopped history. The continuing mother and
early daughters are independent ordinary arrays, and the selected
daughter carries the full tilted tree and leaf. -/
theorem lintegral_taggedRootCut_reassembledTilt
    (D₀ : DrivingArray) {α q : ℝ} (x : PositiveMass)
    (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (e : ℕ → JumpCutIndex) (n : ℕ)
    {F : ((ℝ≥0 × DLoc) × OrdinarySwitchRows) × TaggedTree E → ℝ≥0∞} (hF : Measurable F)
    (hrows : ∀ (H : ℝ≥0 × DLoc) (R : KilledDriver) (D D' : SwitchSlot → DrivingArray),
      (∀ k, switchActive (switchAge α x.1 H) (switchPrefix α x.2 H).1
        (motherPath α (switchMass x.1 H) R) k → D k = D' k) →
      ∀ p, F ((H, ((switchTrees R D).1, (switchTrees R D).2.2)), p) =
        F ((H, ((switchTrees R D').1, (switchTrees R D').2.2)), p)) :
    let M := Measure.infinitePi (fun _ : Ulam => μ)
    let T := tiltedTreeKernel hξ α hq hneg ⟨1, one_pos⟩
    let h := isCellDriving_iidTree hξ
    let H (w : Ulam → E) := jumpCutHistory (e n) (drivingArray h w []).1
    let U := {w : Ulam → E | firstLiveJump e n (drivingArray h w [])}
    let M' := M.map (drivingArray h)
    (∫⁻ p in taggedRootCutEvent hξ α x.1 e n, F (taggedRootCutData hξ α x.2 D₀ (e n) p)
      ∂reassembledTilt hξ α x hq hneg) =
      (ENNReal.ofReal (x.1 ^ q))⁻¹ *
      ∫⁻ H, switchBirthWeight α q x.2 H *
        (∫⁻ p, F ((H, p.1), p.2) ∂((M'.prod (Measure.infinitePi fun _ : ℕ => M')).prod T))
        ∂((M.restrict U).map H) := by
  intro M T h H U M'
  let : IsProbabilityMeasure μ := hξ.isProbabilityMeasure
  let : IsProbabilityMeasure T :=
    (isMarkovKernel_tiltedTreeKernel hξ α hq hneg).isProbabilityMeasure ⟨1, one_pos⟩
  let Q : Measure (ℕ → Ulam → E) := Measure.infinitePi fun _ => M
  let V := taggedRootCutEvent hξ α x.1 e n
  let test := V.indicator (F ∘ taggedRootCutData hξ α x.2 D₀ (e n))
  have htest : Measurable test :=
    (hF.comp (measurable_taggedRootCutData hξ α x.2 D₀ (e n))).indicator
      (measurableSet_taggedRootCutEvent hξ α x.1 e n)
  rw [← lintegral_indicator (measurableSet_taggedRootCutEvent hξ α x.1 e n)]
  change (∫⁻ p, test p ∂reassembledTilt hξ α x hq hneg) = _
  rw [lintegral_reassembledTilt hξ α x hq hneg htest]
  congr 1
  let W (d : E) (j : ℕ) := N20.daughterBirthWeight α q x.1 (driver d) j
  let g (j : ℕ) (u : E × (ℕ → Ulam → E)) :=
    W u.1 j * ∫⁻ p, test (reassembleTaggedTree j (u.1, u.2, p)) ∂T
  have hd : Measurable driver := (N4.measurable_driverPath hξ).prodMk hξ.measurable_lifetime
  have hg (j : ℕ) : Measurable (g j) := by
    have H₁ : Measurable fun u : E × (ℕ → Ulam → E) => W u.1 j :=
      (N20.measurable_daughterBirthWeight α q).comp
        (measurable_const.prodMk ((hd.comp measurable_fst).prodMk measurable_const))
    have H₂ : Measurable (fun p : (E × (ℕ → Ulam → E)) × TaggedTree E =>
        test (reassembleTaggedTree j (p.1.1, p.1.2, p.2))) :=
      (htest.comp (measurable_reassembleTaggedTree j)).comp
        (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    exact H₁.mul H₂.lintegral_prod_right'
  have hgprod (j : ℕ) : (∫⁻ d, ∫⁻ D, W d j *
       (∫⁻ p, test (reassembleTaggedTree j (d, D, p)) ∂T) ∂Q ∂μ) =
      ∫⁻ u, g j u ∂(μ.prod Q) := (lintegral_prod _ (hg j).aemeasurable).symm
  change (∑' j, ∫⁻ d, ∫⁻ D, W d j *
    (∫⁻ p, test (reassembleTaggedTree j (d, D, p)) ∂T) ∂Q ∂μ) = _
  simp_rw [hgprod]
  rw [← lintegral_tsum fun j => (hg j).aemeasurable]
  let K (w : Ulam → E) :=
    switchBirthWeight α q x.2 (H w) * ∫⁻ p, F ((H w,
      ordinarySwitchRows α x.2 D₀ (e n) (driver (w [])) (rows w)), p) ∂T
  have hroot : Measurable (fun w : Ulam → E => driver (w [])) := hd.comp (measurable_pi_apply [])
  have hH : Measurable H := (measurable_jumpCutHistory (e n)).comp hroot.fst
  have hU : MeasurableSet U := hroot (measurableSet_firstLiveJump e n)
  have hr : Measurable (rows : (Ulam → E) → ℕ → DrivingArray) :=
    Measurable.of_eval fun j => Measurable.of_eval fun u => hd.comp (measurable_pi_apply (u ++ [j]))
  have hG : Measurable K :=
    ((measurable_switchBirthWeight α q x.2).comp hH).mul
      (hF.comp (((hH.prodMk ((measurable_ordinarySwitchRows α x.2 D₀ (e n)).comp
        (hroot.prodMk hr))).comp measurable_fst).prodMk measurable_snd)).lintegral_prod_right'
  have hfin : ∀ᵐ w ∂μ, jumpPowerSum (motherPath α x.1 (driver w)) q ⊤ ≠ ⊤ :=
    ae_driver_motherJumpPowerSum_ne_top (α := α) hξ x.2 hq hneg
  have heq : ∀ᵐ u ∂μ.prod Q, (∑' j, g j u) = (U.indicator K) (assembleTreeSamples u.1 u.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hfin] with u hu
    rcases u with ⟨d, D⟩
    let w := assembleTreeSamples d D
    let H' := jumpCutHistory (e n) (driver d).1
    let s := (switchAge α x.1 H' : ℝ≥0∞)
    let weights := switchBirthWeight α q x.2 H'
    let avg := ∫⁻ p, F ((H', ordinarySwitchRows α x.2 D₀ (e n) (driver d)
      (fun j u => driver (D j u))), p) ∂T
    have hf (j : ℕ) :
        g j (d, D) = if firstLiveJump e n (driver d) ∧ negJumpTime (motherPath α x.1 (driver d)) j = s
          then weights * avg else 0 := by
      by_cases hj : firstLiveJump e n (driver d) ∧ negJumpTime (motherPath α x.1 (driver d)) j = s
      · rw [ite_eq_left hj]
        have hw : weights = W d j := switchBirthWeight_eq_daughterBirthWeight x.2 (e n) _ hj.1.2 hj.2
        rw [hw]
        apply congrArg (W d j * ·)
        apply lintegral_congr
        intro p
        have hp : reassembleTaggedTree j (d, D, p) ∈ V := hj
        dsimp only [test]
        rw [indicator_of_mem hp, Function.comp_apply,
          taggedRootCutData_reassembled hξ α x.2 D₀ (e n) j d D p hj.2]
      · rw [ite_eq_right hj]
        have hz : (fun p => test (reassembleTaggedTree j (d, D, p))) = 0 := by
          funext p
          exact indicator_of_notMem (show reassembleTaggedTree j (d, D, p) ∉ V from hj) _
        change W d j * (∫⁻ p, test (reassembleTaggedTree j (d, D, p)) ∂T) = 0
        rw [hz]
        simp only [Pi.zero_def, lintegral_zero, mul_zero]
    have hK : K w = weights * avg := by
      simp only [K, weights, avg, H, w, assembleTreeSamples_nil, assembleTreeSamples_append]
      rfl
    simp_rw [hf]
    by_cases hL : firstLiveJump e n (driver d)
    · rw [indicator_of_mem (show w ∈ U from hL), hK]
      by_cases hpos : 0 < switchBirthSize α x.2 H'
      · let j := switchOriginalRank α x.1 (e n) (driver d)
        have hage : negJumpTime (motherPath α x.1 (driver d)) j = s :=
          negJumpTime_switchOriginalRank x.2 hq.1 (e n) _ hL.2 hu hpos
        rw [tsum_eq_single j]
        · exact ite_eq_left ⟨hL, hage⟩
        · intro k hk
          refine ite_eq_right fun h => hk ?_
          exact rank_eq_of_time_eq (h.2.trans_ne ENNReal.coe_ne_top) (h.2.trans hage.symm)
      · have hz : weights = 0 := by simp [weights, switchBirthWeight, N20.birthWeight, hpos]
        simp [hz]
    · rw [indicator_of_notMem (show w ∉ U from hL)]
      simp [hL]
  rw [lintegral_congr_ae heq]
  have hAs : Measurable (fun p : E × (ℕ → Ulam → E) => assembleTreeSamples p.1 p.2) :=
    measurable_assembleTreeSamples
  rw [← lintegral_map (hG.indicator hU) hAs, map_assembleTreeSamples μ, lintegral_indicator hU]
  exact lintegral_weighted_ordinarySwitchRows h D₀ x.2 hq hneg e n hF hrows

end

end GrowthFragmentationMartingales.T68W
