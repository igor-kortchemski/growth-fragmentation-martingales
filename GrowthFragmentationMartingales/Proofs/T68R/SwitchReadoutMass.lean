/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.SelectedSplitDates
public import GrowthFragmentationMartingales.Proofs.T42.SwitchWeight
public import GrowthFragmentationMartingales.Proofs.T42.SwitchAlignment

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.Xi
open BGW.Skorokhod (DLoc)
open scoped NNReal ENNReal

namespace GrowthFragmentationMartingales.T68R

open N6 N21

/-- The selected daughter's physical birth mass is the loss of mass
at the corresponding raw jump time. -/
theorem switchBirthSize_eq_rawMassDrop_of_firstRetainedRawSplit
    {α x b : ℝ} (hx : 0 < x) (hb : 0 < b) (H : ℝ≥0 × DLoc)
    (h : FirstRetainedRawSplit x b H.1 H.2.1) :
    switchBirthSize α hx H = rawMassDrop x H.2.1 H.1 := by
  let f := H.2.1
  let s := H.1
  let t := switchAge α x H
  have hdrop : 0 < rawMassDrop x f s := hb.trans h.1
  have hs : 0 < s := by
    by_contra! hnon
    have H₀ : s = 0 := le_antisymm hnon zero_le
    simp only [H₀, rawMassDrop, leftLim_eq_of_isBot isBot_zero, sub_self, mul_zero] at hdrop
    exact (lt_irrefl _ hdrop)
  have he : Real.exp (f s) < Real.exp (Function.leftLim f s) :=
    sub_pos.mp (pos_of_mul_pos_right hdrop hx.le)
  change negJump (fun r => cellProcess α x f ⊤ (min r t)) t = _
  rw [negJump_stop (switchPrefix α hx H).2, ite_eq_left le_rfl]
  have hv : cellProcess α x f ⊤ t = x * Real.exp (f s) :=
    N5.cellProcess_eventTime H.2.2 hx ENNReal.coe_lt_top
  have hl : Function.leftLim (cellProcess α x f ⊤) t = x * Real.exp (Function.leftLim f s) :=
    N5.leftLim_cellProcess_eventTime H.2.2 hx hs ENNReal.coe_lt_top
  rw [negJump, hv, hl, ite_eq_left ⟨mul_pos hx (Real.exp_pos _), mul_lt_mul_of_pos_left he hx⟩,
    rawMassDrop, mul_sub]

/-- On a retained split the two complementary raw masses are the
physical mother and daughter restart masses. -/
theorem firstRetainedRawSplit_switchMasses
    {α x b : ℝ} (hx : 0 < x) (hb : 0 < b) (H : ℝ≥0 × DLoc)
    (h : FirstRetainedRawSplit x b H.1 H.2.1) :
    let a := stoppedHistoryMark H
    let P := (x * Real.exp a.1).toNNReal
    let m := ((P : ℝ) * Real.exp a.2).toNNReal
    a.2 < 0 ∧ switchMass x H = (m : ℝ) ∧ switchBirthSize α hx H = ((P - m : ℝ≥0) : ℝ) := by
  intro a P m
  let f := H.2.1
  let s := H.1
  have hdrop : 0 < rawMassDrop x f s := hb.trans h.1
  have hs : 0 < s := by
    by_contra! hnon
    have H₀ : s = 0 := le_antisymm hnon zero_le
    simp only [H₀, rawMassDrop, leftLim_eq_of_isBot isBot_zero, sub_self, mul_zero] at hdrop
    exact (lt_irrefl _ hdrop)
  have he : Real.exp (f s) < Real.exp (Function.leftLim f s) :=
    sub_pos.mp (pos_of_mul_pos_right hdrop hx.le)
  have hj : f s < Function.leftLim f s := Real.exp_lt_exp.mp he
  have hmark : a.2 < 0 := sub_neg.mpr hj
  let t := switchAge α x H
  have hm : switchMass x H = x * Real.exp (f s) := rfl
  have hP : (P : ℝ) = x * Real.exp (Function.leftLim f s) :=
    Real.coe_toNNReal _ (mul_pos hx (Real.exp_pos _)).le
  have hm' : (m : ℝ) = x * Real.exp (f s) := by
    have hpos : 0 < (P : ℝ) := by rw [hP]; exact mul_pos hx (Real.exp_pos _)
    change (((P : ℝ) * Real.exp (f s - Function.leftLim f s)).toNNReal : ℝ) = _
    rw [Real.coe_toNNReal _ (mul_pos hpos (Real.exp_pos _)).le, hP, mul_assoc,
      ← Real.exp_add]
    congr 2
    ring
  have hmp : m ≤ P := NNReal.coe_le_coe.mp (by rw [hm', hP]; exact (mul_lt_mul_of_pos_left he hx).le)
  have hd := switchBirthSize_eq_rawMassDrop_of_firstRetainedRawSplit (α := α) hx hb H h
  exact ⟨hmark, hm.trans hm'.symm, by rw [hd, NNReal.coe_sub hmp, hP, hm', rawMassDrop, mul_sub]⟩

/-- Both child masses exceed the inherited cutoff at a retained split. -/
theorem firstRetainedRawSplit_lt_switchMasses
    {α x b : ℝ} (hx : 0 < x) (hb : 0 < b) (H : ℝ≥0 × DLoc)
    (h : FirstRetainedRawSplit x b H.1 H.2.1) :
    b < switchMass x H ∧ b < switchBirthSize α hx H := by
  obtain ⟨η, hη, hm⟩ := h.2.1
  exact ⟨(lt_add_of_pos_right _ hη).trans_le (hm _ le_rfl),
    (switchBirthSize_eq_rawMassDrop_of_firstRetainedRawSplit hx hb H h).symm ▸ h.1⟩

/-- At almost every retained split the two inherited fractions are
admissible for the moving-cutoff induction at the next lower depth. -/
theorem ae_stoppedHistory_switch_cutoffs_admissible
    {W : Type*} [MeasurableSpace W] {μ : Measure W} {c : Characteristics}
    [NullSingletonClass c.levy] {ξ : W → Path} {ζ : W → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (k : JumpCutIndex) {E : Set W} (hE : MeasurableSet E)
    (hlive : ∀ w ∈ E, jumpCut k (ξ w) < ζ w)
    {α x b : ℝ} (hx : 0 < x) (hb : 0 < b) {B : Set ℝ} (hB : B.Countable)
    (hraw : ∀ w ∈ E, let H := jumpCutHistory k (N4.driverPath hξ w)
      FirstRetainedRawSplit x b H.1 H.2.1) :
    let H (w : W) := jumpCutHistory k (N4.driverPath hξ w)
    ∀ᵐ h ∂(μ.restrict E).map H,
      b / switchMass x h ∈ Ioo (0 : ℝ) 1 \ B ∧
        b / switchBirthSize α hx h ∈ Ioo (0 : ℝ) 1 \ B := by
  intro H
  have hH : Measurable H := (measurable_jumpCutHistory k).comp (N4.measurable_driverPath hξ)
  have hR : ∀ᵐ h ∂(μ.restrict E).map H, FirstRetainedRawSplit x b h.1 h.2.1 :=
    (ae_map_iff hH.aemeasurable (measurableSet_firstRetainedRawSplit x hb)).mpr
      ((ae_restrict_mem hE).mono hraw)
  filter_upwards [hR, ae_stoppedHistory_inherited_cutoff_avoid hξ k hE hlive hx hb hB] with h hr ha
  obtain ⟨hneg, hM, hD⟩ := firstRetainedRawSplit_switchMasses (α := α) hx hb h hr
  obtain ⟨hm, hd⟩ := firstRetainedRawSplit_lt_switchMasses (α := α) hx hb h hr
  let a := stoppedHistoryMark h
  let P := (x * Real.exp a.1).toNNReal
  let m := ((P : ℝ) * Real.exp a.2).toNNReal
  have hP : (P : ℝ) = x * Real.exp a.1 :=
    Real.coe_toNNReal _ (mul_pos hx (Real.exp_pos _)).le
  have hmpos : 0 < (P : ℝ) * Real.exp a.2 := by rw [hP]; positivity
  have hmass : (m : ℝ) = (P : ℝ) * Real.exp a.2 := Real.coe_toNNReal _ hmpos.le
  have hle : m ≤ P := by
    apply NNReal.coe_le_coe.mp
    rw [hmass]
    exact mul_le_of_le_one_right P.2 (Real.exp_le_one_iff.mpr hneg.le)
  change switchMass x h = (m : ℝ) at hM
  change switchBirthSize α hx h = ((P - m : ℝ≥0) : ℝ) at hD
  have H := ha hneg
  refine ⟨⟨⟨div_pos hb (hb.trans hm), (div_lt_one (hb.trans hm)).mpr hm⟩, ?_⟩,
    ⟨⟨div_pos hb (hb.trans hd), (div_lt_one (hb.trans hd)).mpr hd⟩, ?_⟩⟩
  · rw [hM, hmass, hP]
    exact H.1
  · rw [hD, NNReal.coe_sub hle, hmass, hP]
    exact H.2

/-- The selected daughter slot is determined by the stopped physical mother. -/
@[expose] def SwitchTaggedLive (α : ℝ) {x : ℝ} (hx : 0 < x) (H : ℝ≥0 × DLoc) : Prop :=
  ∃ j, negJumpTime (switchPrefix α hx H).1 j = (switchAge α x H : ℝ≥0∞)

theorem measurableSet_switchTaggedLive (α : ℝ) {x : ℝ} (hx : 0 < x) :
    MeasurableSet {H | SwitchTaggedLive α hx H} := by
  rw [show {H | SwitchTaggedLive α hx H} =
    ⋃ j : ℕ, {H | negJumpTime (switchPrefix α hx H).1 j = (switchAge α x H : ℝ≥0∞)} from by
    ext H
    simp only [mem_ofPred_eq, mem_iUnion, SwitchTaggedLive]]
  exact MeasurableSet.iUnion fun j => measurableSet_eq_fun
    ((measurable_rankedNegJump_dloc j).1.comp (measurable_switchPrefix α hx))
    (measurable_coe_nnreal_ennreal.comp (measurable_switchAge α x))

/-- The gate is true for the original selected rows at a live,
retained split with summable mother jump powers. -/
theorem switchTaggedLive_of_firstRetainedRawSplit
    {α x b q : ℝ} (hx : 0 < x) (hb : 0 < b) (hq : 0 ≤ q)
    (k : JumpCutIndex) (d : KilledDriver)
    (hlive : jumpCut k d.1.1 < d.2)
    (hpow : jumpPowerSum (motherPath α x d) q ⊤ ≠ ⊤)
    (hs : FirstRetainedRawSplit x b (jumpCutHistory k d.1).1 (jumpCutHistory k d.1).2.1) :
    SwitchTaggedLive α hx (jumpCutHistory k d.1) := by
  let H := jumpCutHistory k d.1
  obtain ⟨_, _, hD⟩ := firstRetainedRawSplit_switchMasses (α := α) hx hb H hs
  have hd : 0 < switchBirthSize α hx H := by
    have H' := hs.1
    let a := stoppedHistoryMark H
    let P := (x * Real.exp a.1).toNNReal
    let m := ((P : ℝ) * Real.exp a.2).toNNReal
    have hP : (P : ℝ) = x * Real.exp a.1 := Real.coe_toNNReal _ (mul_pos hx (Real.exp_pos _)).le
    have hM : (m : ℝ) = x * Real.exp (H.2.1 H.1) := by
      rw [← firstRetainedRawSplit_switchMasses (α := α) hx hb H hs |>.2.1]
      rfl
    have hmP : m < P := NNReal.coe_lt_coe.mp (by
      rw [hM, hP]
      apply sub_pos.mp
      change 0 < x * Real.exp (Function.leftLim H.2.1 H.1) - x * Real.exp (H.2.1 H.1)
      rw [← mul_sub]
      exact hb.trans H')
    rw [hD]
    exact tsub_pos_of_lt hmP
  rw [switchBirthSize_jumpCutHistory hx k d hlive] at hd
  obtain ⟨j, hj⟩ := exists_rank_of_jumpPowerSum_ne_top hq hpow hd
  have hjtime := negJumpTime_of_rank hj
  obtain ⟨e, he⟩ := exists_equiv_switchPrefix hx hq k d hlive hpow
  have hmem : negJumpTime (motherPath α x d) j ≤ (switchAge α x H : ℝ≥0∞) := hjtime.le
  let i := e.symm ⟨j, hmem⟩
  refine ⟨i.val, ?_⟩
  exact (he i).1.symm.trans (congrArg (fun l : {j : ℕ // negJumpTime (motherPath α x d) j ≤
    (switchAge α x H : ℝ≥0∞)} => negJumpTime (motherPath α x d) l.val)
    (e.apply_symm_apply ⟨j, hmem⟩) |>.trans hjtime)

end GrowthFragmentationMartingales.T68R
