/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.PrefixPopulation

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N21

open N6

/-- Regard the mother and the early daughter rows as a single family of rows. -/
@[expose] def sideRows (D : DrivingArray × (ℕ → DrivingArray)) : ℕ → DrivingArray
  | 0 => D.1
  | j + 1 => D.2 j

theorem measurable_sideRows : Measurable sideRows := by
  apply measurable_pi_iff.mpr
  intro j
  cases j with
  | zero => exact measurable_fst
  | succ j => exact (measurable_pi_apply j).comp measurable_snd

theorem switchPrefix_apply_switchAge {α x : ℝ} (hx : 0 < x) (H : ℝ≥0 × DLoc) :
    (switchPrefix α hx H).1 (switchAge α x H) = switchMass x H := by
  change cellProcess α x H.2.1 ⊤ (min (switchAge α x H) (switchAge α x H)) = _
  rw [min_self, switchAge, N5.cellProcess_eventTime H.2.2 hx ENNReal.coe_lt_top, switchMass]

theorem negJumpTime_switchPrefix_le {α x : ℝ} (hx : 0 < x) (H : ℝ≥0 × DLoc) {j : ℕ}
    (hj : negJumpTime (switchPrefix α hx H).1 j ≠ ⊤) :
    negJumpTime (switchPrefix α hx H).1 j ≤ (switchAge α x H : ℝ≥0∞) := by
  obtain ⟨t, ht⟩ := negJumpTime_ne_top_iff.mp hj
  rw [negJumpTime_of_rank ht, ENNReal.coe_le_coe]
  have h := ht.1
  change 0 < negJump (fun r => cellProcess α x H.2.1 ⊤ (min r (switchAge α x H))) t at h
  rw [negJump_stop (switchPrefix α hx H).2] at h
  by_contra ht'
  rw [ite_eq_right ht'] at h
  exact (lt_irrefl _ h)

theorem prefixSidePopulation_switchTrees_congr {α x : ℝ} (hx : 0 < x) (H : ℝ≥0 × DLoc)
    (R : KilledDriver) {D D' : SwitchSlot → DrivingArray} (r : ℕ)
    (h : ∀ k, switchActive (switchAge α x H) (switchPrefix α hx H).1
      (motherPath α (switchMass x H) R) k → D k = D' k) :
    let s := switchAge α x H
    let f := (switchPrefix α hx H).1
    let U := switchTrees R D
    let U' := switchTrees R D'
    prefixSidePopulation α s f r (sideRows (U.1, U.2.2)) =
      prefixSidePopulation α s f r (sideRows (U'.1, U'.2.2)) := by
  classical
  let s := switchAge α x H
  let f := (switchPrefix α hx H).1
  dsimp only
  by_cases hr : prefixSideIndex s f r = 0
  · have hh : prefixSideIndex (switchAge α x H) (switchPrefix α hx H).1 r = 0 := hr
    simp only [prefixSidePopulation, hh, ite_true]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hr
    have hk' := prefixSideIndex_eq_succ_iff.mp hk
    change prefixSidePopulation α s f r (sideRows ((switchTrees R D).1, (switchTrees R D).2.2)) =
      prefixSidePopulation α s f r (sideRows ((switchTrees R D').1, (switchTrees R D').2.2))
    rw [prefixSidePopulation, prefixSidePopulation, ite_eq_right hr, ite_eq_right hr,
      prefixLabelJumpSize, prefixSideRow, hk]
    by_cases hcut : negJumpTime f k = (s : ℝ≥0∞)
    · simp only [hcut, ite_true, prefixSideSize, sideRows, switchTrees]
      have hmass : f s = switchMass x H := switchPrefix_apply_switchAge hx H
      rw [hmass]
      exact arrayPop_assembleDrivers_congr R (fun j hj => h (.late j) hj)
    · simp only [hcut, ite_false, prefixSideSize, sideRows, switchTrees]
      have hlt : negJumpTime f k < (s : ℝ≥0∞) :=
        lt_of_le_of_ne (negJumpTime_switchPrefix_le hx H hk'.1) hcut
      rw [h (.early k) hlt]

/-- Joint test at one switch using P7 label indices in the current generation. -/
@[expose] noncomputable def labelSwitchTest {x : ℝ} (α : ℝ) (hx : 0 < x) (S : Finset ℕ)
    (T : (ℝ≥0 × DLoc) × DrivingArray → ℝ≥0∞)
    (B : ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞)
    (p : (ℝ≥0 × DLoc) × (DrivingArray × DrivingArray × (ℕ → DrivingArray))) : ℝ≥0∞ :=
  let f := (switchPrefix α hx p.1).1
  let s := switchAge α x p.1
  open Classical in
  if ∃ k, negJumpTime f k = (s : ℝ≥0∞) then
    T (p.1, p.2.2.1) * ∏ j ∈ S, B j (prefixSidePopulation α s f j (sideRows (p.2.1, p.2.2.2)))
  else 0

theorem measurable_labelSwitchTest {x : ℝ} (α : ℝ) (hx : 0 < x) (S : Finset ℕ)
    {T : (ℝ≥0 × DLoc) × DrivingArray → ℝ≥0∞} (hT : Measurable T)
    {B : ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞} (hB : ∀ j, Measurable (B j)) :
    Measurable (labelSwitchTest α hx S T B) := by
  let P := (ℝ≥0 × DLoc) × (DrivingArray × DrivingArray × (ℕ → DrivingArray))
  let pH (p : P) := p.1
  let pT (p : P) := (p.1, p.2.2.1)
  let pD (p : P) := sideRows (p.2.1, p.2.2.2)
  have hH : Measurable pH := measurable_fst
  have ht0 : Measurable pT := measurable_fst.prodMk measurable_snd.snd.fst
  have hd : Measurable pD :=
    measurable_sideRows.comp (measurable_snd.fst.prodMk measurable_snd.snd.snd)
  let s (p : P) := switchAge α x (pH p)
  let f (p : P) := (switchPrefix α hx (pH p)).1
  have hs : Measurable (fun p : P => (s p : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp ((measurable_switchAge α x).comp hH)
  have ht (j : ℕ) : Measurable (fun p : P => negJumpTime (f p) j) :=
    (measurable_rankedNegJump_dloc j).1.comp ((measurable_switchPrefix α hx).comp hH)
  have htag : MeasurableSet {p : P | ∃ k, negJumpTime (f p) k = (s p : ℝ≥0∞)} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun j => measurableSet_eq_fun (ht j) hs
  have hp (j : ℕ) : Measurable (fun p : P => B j
      (prefixSidePopulation α (s p) (f p) j (pD p))) := by
    let F (p : P) := prefixSidePopulation α (s p) (f p) j (pD p)
    have hF : Measurable F := measurable_prefixSidePopulation_comp (α := α) hx j hH hd
    change Measurable (B j ∘ F)
    exact (hB j).comp hF
  have htest : Measurable (fun p : P => T (pT p) *
      ∏ j ∈ S, B j (prefixSidePopulation α (s p) (f p) j (pD p))) :=
    (hT.comp ht0).mul (S.measurable_prod fun j _ => hp j)
  exact htest.ite htag measurable_const

theorem labelSwitchTest_congr {x : ℝ} (α : ℝ) (hx : 0 < x) (S : Finset ℕ)
    (T : (ℝ≥0 × DLoc) × DrivingArray → ℝ≥0∞)
    (B : ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞)
    (H : ℝ≥0 × DLoc) (R : KilledDriver) {D D' : SwitchSlot → DrivingArray}
    (h : ∀ k, switchActive (switchAge α x H) (switchPrefix α hx H).1
        (motherPath α (switchMass x H) R) k → D k = D' k) :
    labelSwitchTest α hx S T B (H, switchTrees R D) =
      labelSwitchTest α hx S T B (H, switchTrees R D') := by
  classical
  by_cases hh : ∃ k, negJumpTime (switchPrefix α hx H).1 k = (switchAge α x H : ℝ≥0∞)
  · simp only [labelSwitchTest, hh, ite_true]
    have ht : (switchTrees R D).2.1 = (switchTrees R D').2.1 := h .tagged hh
    rw [ht]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [prefixSidePopulation_switchTrees_congr hx H R j h]
  · simp [labelSwitchTest, hh]

/-- Reassemble the independent head and tail as all side rows. -/
theorem lintegral_sideRows (M : Measure DrivingArray) [IsProbabilityMeasure M]
    {F : (ℕ → DrivingArray) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ D, F (sideRows D) ∂(M.prod (Measure.infinitePi fun _ : ℕ => M))) =
      ∫⁻ D, F D ∂(Measure.infinitePi fun _ : ℕ => M) := by
  let Q : Measure (ℕ → DrivingArray) := Measure.infinitePi fun _ => M
  let split (D : ℕ → DrivingArray) := (D 0, fun j => D (j + 1))
  have hs : Measurable split :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun j => measurable_pi_apply (j + 1))
  have hm : Q.map split = M.prod Q := map_iid_headTail M
  change (∫⁻ D, (F ∘ sideRows) D ∂(M.prod Q)) = _
  rw [← hm, lintegral_map (hF.comp measurable_sideRows) hs]
  apply lintegral_congr
  intro D
  apply congrArg F
  funext j
  cases j <;> rfl

set_option maxHeartbeats 450000 in
/-- At fixed history the label-indexed side observations factor, including
labels absent in the prefix, and the tagged-subtree test remains independent. -/
theorem lintegral_labelSwitchTest {x : ℝ} (α : ℝ) (hx : 0 < x)
    (M : Measure DrivingArray) [IsProbabilityMeasure M] (S : Finset ℕ)
    {T : (ℝ≥0 × DLoc) × DrivingArray → ℝ≥0∞} (hT : Measurable T)
    {B : ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞} (hB : ∀ j, Measurable (B j))
    (H : ℝ≥0 × DLoc) :
    let f := (switchPrefix α hx H).1
    let s := switchAge α x H
    (∫⁻ D, labelSwitchTest α hx S T B (H, D)
       ∂(M.prod (M.prod (Measure.infinitePi fun _ : ℕ => M)))) =
      (open Classical in
      if ∃ k, negJumpTime f k = (s : ℝ≥0∞) then
        (∫⁻ D, T (H, D) ∂M) *
          ∏ j ∈ S, if prefixSideIndex s f j = 0 then B j 0 else
            arrayPopMean α M (B j) (prefixLabelJumpSize s f j)
      else 0) := by
  classical
  let f := (switchPrefix α hx H).1
  let s := switchAge α x H
  let Q : Measure (ℕ → DrivingArray) := Measure.infinitePi fun _ => M
  let C (D : DrivingArray) := T (H, D)
  let F (D : ℕ → DrivingArray) := ∏ j ∈ S, B j (prefixSidePopulation α s f j D)
  have hC : Measurable C := hT.comp (measurable_const.prodMk measurable_id)
  have hF : Measurable F := by
    apply S.measurable_prod
    intro j _
    let G (D : ℕ → DrivingArray) := prefixSidePopulation α s f j D
    have hg : Measurable G :=
      measurable_prefixSidePopulation_comp (α := α) hx j measurable_const measurable_id
    change Measurable (B j ∘ G)
    exact (hB j).comp hg
  have hV : Measurable (fun p : DrivingArray × (ℕ → DrivingArray) => F (sideRows p)) :=
    hF.comp measurable_sideRows
  dsimp only
  by_cases hh : ∃ k, negJumpTime (switchPrefix α hx H).1 k = (switchAge α x H : ℝ≥0∞)
  · simp only [labelSwitchTest, hh, ite_true]
    change (∫⁻ D, C D.2.1 * F (sideRows (D.1, D.2.2)) ∂(M.prod (M.prod Q))) = _
    have hm : Measurable (fun D : DrivingArray × DrivingArray × (ℕ → DrivingArray) =>
        C D.2.1 * F (sideRows (D.1, D.2.2))) :=
      (hC.comp measurable_snd.fst).mul (hV.comp (measurable_fst.prodMk measurable_snd.snd))
    have hi (d : DrivingArray) : (∫⁻ p : DrivingArray × (ℕ → DrivingArray),
        C p.1 * F (sideRows (d, p.2)) ∂(M.prod Q)) =
        (∫⁻ p, C p ∂M) * ∫⁻ p, F (sideRows (d, p)) ∂Q :=
      lintegral_prod_mul hC.aemeasurable
        (hV.comp (measurable_const.prodMk measurable_id)).aemeasurable
    rw [lintegral_prod _ hm.aemeasurable]
    simp_rw [hi]
    rw [lintegral_const_mul _ hV.lintegral_prod_right', ← lintegral_prod _ hV.aemeasurable,
      lintegral_sideRows M hF]
    exact congrArg ((∫⁻ D, C D ∂M) * ·) (lintegral_prefixSidePopulationProduct M α s f S hB)
  · simp [labelSwitchTest, hh]

end GrowthFragmentationMartingales.N21
