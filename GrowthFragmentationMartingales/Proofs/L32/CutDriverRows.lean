/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.RootBranching

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)
open PlanarMapsGrowthFragmentations.LampertiPath
open PlanarMapsGrowthFragmentations.TailAtomless (matchingRank matchingRank_spec measurable_matchingRank)

namespace GrowthFragmentationMartingales.N6

open N5

/-- At the cut, the centered driver and its remaining lifetime. -/
@[expose] noncomputable def motherRestartDriver (α x : ℝ) (t : ℝ≥0) (d : KilledDriver) : KilledDriver :=
  let a := (clockCut (-α) (clockScale α x * t) d.1.1).toNNReal
  (DLoc.shift a d.1, d.2 - (a : ℝ≥0∞))

private theorem measurable_clockCut_dloc (γ : ℝ) (u : ℝ≥0) :
    Measurable (fun f : DLoc => clockCut γ u f.1) := by
  have hm : Measurable (fun f : DLoc => PlanarMapsGrowthFragmentations.lifetime γ f.1) :=
    PlanarMapsGrowthFragmentations.CellMeasurable.measurable_lifetime
      (fun f : DLoc => f.2) DLoc.measurable_eval γ
  have he (f : DLoc) :
      clockCut γ u f.1 = if (u : ℝ≥0∞) < PlanarMapsGrowthFragmentations.lifetime γ f.1 then
        (inverseClock γ f.1 u : ℝ≥0∞) else ⊤ := by
    rw [clockCut]
  simp_rw [he]
  exact (measurable_coe_nnreal_ennreal.comp (measurable_dloc_inverseClock γ u)).ite
    (measurableSet_lt measurable_const hm) measurable_const

theorem measurable_motherRestartDriver (α x : ℝ) (t : ℝ≥0) :
    Measurable (motherRestartDriver α x t) := by
  have ha : Measurable (fun d : KilledDriver => (clockCut (-α) (clockScale α x * t) d.1.1).toNNReal) :=
    ((measurable_clockCut_dloc _ _).comp measurable_fst).ennreal_toNNReal
  exact (DLoc.measurable_shift.comp (ha.prodMk measurable_fst)).prodMk
    (measurable_snd.sub (measurable_coe_nnreal_ennreal.comp ha))

/-- The restarted mother path from the observed size at the cut. -/
@[expose] noncomputable def restartedMother (α x : ℝ) (t : ℝ≥0) (d : KilledDriver) : Path :=
  motherPath α (motherPath α x d t) (motherRestartDriver α x t d)

theorem measurable_restartedMother_ranks (α x : ℝ) (t : ℝ≥0) (j : ℕ) :
    Measurable (fun d => negJumpTime (restartedMother α x t d) j) ∧
      Measurable (fun d => negJumpSize (restartedMother α x t d) j) :=
  measurable_ranked_cellProcess (measurable_motherEval α x t)
    (measurable_motherRestartDriver α x t).fst (measurable_motherRestartDriver α x t).snd α j

noncomputable def futureRank (α x : ℝ) (t : ℝ≥0) (d : KilledDriver) (j : ℕ) : ℕ :=
  matchingRank (fun k => birthCode (negJumpTime (motherPath α x d) k))
    (birthCode ((t : ℝ≥0∞) + negJumpTime (restartedMother α x t d) j))

private theorem measurable_futureRank (α x : ℝ) (t : ℝ≥0) (j : ℕ) :
    Measurable (fun d => futureRank α x t d j) :=
  measurable_matchingRank (fun k => measurable_birthCode.comp
    (measurable_ranked_cellProcess (x := fun _ => x) measurable_const measurable_fst measurable_snd α k).1)
    (measurable_birthCode.comp (measurable_const.add (measurable_restartedMother_ranks α x t j).1))

def futureRankSelected (α x : ℝ) (t : ℝ≥0) (d : KilledDriver) (j : ℕ) : Prop :=
  negJumpTime (restartedMother α x t d) j ≠ ⊤ ∧
    ∃ k, negJumpTime (motherPath α x d) k = (t : ℝ≥0∞) + negJumpTime (restartedMother α x t d) j

private theorem measurableSet_futureRankSelected (α x : ℝ) (t : ℝ≥0) (j : ℕ) :
    MeasurableSet {d | futureRankSelected α x t d j} := by
  have hm := (measurable_restartedMother_ranks α x t j).1
  have hmatch (k : ℕ) : MeasurableSet {d | negJumpTime (motherPath α x d) k =
      (t : ℝ≥0∞) + negJumpTime (restartedMother α x t d) j} :=
    measurableSet_eq_fun
      (measurable_ranked_cellProcess (x := fun _ => x) measurable_const measurable_fst measurable_snd α k).1
      (measurable_const.add hm)
  have he : MeasurableSet {d | ∃ k, negJumpTime (motherPath α x d) k =
      (t : ℝ≥0∞) + negJumpTime (restartedMother α x t d) j} := by
    simpa only [Set.ofPred_exists] using MeasurableSet.iUnion hmatch
  exact (measurableSet_eq_fun hm measurable_const).compl.inter he

theorem futureRank_spec {α x : ℝ} {t : ℝ≥0} {d : KilledDriver} {j : ℕ}
    (hj : futureRankSelected α x t d j) :
    negJumpTime (motherPath α x d) (futureRank α x t d j) =
      (t : ℝ≥0∞) + negJumpTime (restartedMother α x t d) j :=
  birthCode_injective (matchingRank_spec (by obtain ⟨k, hk⟩ := hj.2; exact ⟨k, congrArg birthCode hk⟩))

private theorem futureRank_injOn (α x : ℝ) (t : ℝ≥0) (d : KilledDriver) :
    InjOn (futureRank α x t d) {j | futureRankSelected α x t d j} := by
  intro i hi j hj he
  apply rank_eq_of_time_eq hi.1
  have hh := (futureRank_spec hi).symm.trans (he ▸ futureRank_spec hj)
  exact (ENNReal.add_right_inj ENNReal.coe_ne_top).mp hh

theorem pastRank_le_cut {α x : ℝ} {hx : 0 < x} {t : ℝ≥0} {d : KilledDriver} {j : ℕ}
    (hj : pastRankSelected (α := α) hx t d j) :
    negJumpTime (motherPath α x d) (pastRank (α := α) hx t d j) ≤ (t : ℝ≥0∞) := by
  rw [pastRank_spec hj]
  obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp hj.1
  rw [negJumpTime_of_rank hs, ENNReal.coe_le_coe]
  by_contra! hst
  have hv := hs.1
  have hcad := (stoppedMother (α := α) hx t d).2
  by_cases hlive : 0 < motherPath α x d t
  · have hf : (stoppedMother (α := α) hx t d).1 = fun r => motherPath α x d (min r t) := by
      funext r
      rw [stoppedMother_val, ite_eq_left hlive]
    rw [hf] at hcad hv
    rw [negJump_stop hcad, ite_eq_right hst.not_ge] at hv
    exact (lt_irrefl _ hv)
  · have hf : (stoppedMother (α := α) hx t d).1 = 0 := by
      funext r
      rw [stoppedMother_val, ite_eq_right hlive]
      rfl
    simp [hf, negJump] at hv

theorem futureRank_gt_cut {α x : ℝ} {t : ℝ≥0} {d : KilledDriver} {j : ℕ}
    (hj : futureRankSelected α x t d j) :
    (t : ℝ≥0∞) < negJumpTime (motherPath α x d) (futureRank α x t d j) := by
  rw [futureRank_spec hj]
  obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp hj.1
  have hs0 : 0 < s := by
    apply pos_of_ne_zero
    rintro rfl
    have hh := hs.1
    rw [negJump_zero] at hh
    exact (lt_irrefl _) hh
  rw [negJumpTime_of_rank hs, ← ENNReal.coe_add, ENNReal.coe_lt_coe]
  exact lt_add_of_pos_right _ hs0

/-- The restarted mother has the same post-cut marks as the original mother,
with birth ages translated by the cut time. -/
theorem exists_equiv_restartedMother_ranks {α x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    {t : ℝ≥0} (d : KilledDriver) (h : 0 < motherPath α x d t)
    (hf : jumpPowerSum (motherPath α x d) q ⊤ ≠ ⊤) :
    let f := motherPath α x d
    let g := restartedMother α x t d
    ∃ e : {j : ℕ // ∃ s, IsRankedNegJump g j s} ≃
        {j : ℕ // ∃ s > t, IsRankedNegJump f j s},
      ∀ j, negJumpTime f (e j) = (t : ℝ≥0∞) + negJumpTime g j ∧
        negJumpSize f (e j) = negJumpSize g j := by
  let u := clockScale α x * t
  have hc : (u : ℝ≥0∞) < lampertiTotal α d.1.1 d.2 :=
    (cellProcess_pos_iff d.1.2 hx t).mp h
  have ha : (clockCut (-α) u d.1.1).toNNReal = inverseClock (-α) d.1.1 u := by
    rw [clockCut, ite_eq_left (inverseClock_lt_lifetime d.1.2 hc), ENNReal.toNNReal_coe]
  let Match (g : Path) := ∃ e : {j : ℕ // ∃ s, IsRankedNegJump g j s} ≃
      {j : ℕ // ∃ s > t, IsRankedNegJump (motherPath α x d) j s},
    ∀ j, negJumpTime (motherPath α x d) (e j) = (t : ℝ≥0∞) + negJumpTime g j ∧
      negJumpSize (motherPath α x d) (e j) = negJumpSize g j
  have he : restartedMother α x t d =
      cellProcess α (motherPath α x d t)
        (PlanarMapsGrowthFragmentations.TailAtomless.futurePath d.1.1 (inverseClock (-α) d.1.1 u))
        (d.2 - (inverseClock (-α) d.1.1 u : ℝ≥0)) := by
    unfold restartedMother motherRestartDriver motherPath
    dsimp only
    rw [ha]
    rfl
  change Match (restartedMother α x t d)
  exact Eq.mpr (congrArg Match he) (exists_equiv_restart_ranks d.1.2 hx hq h hf)

/-- Every realized restart rank selects the matching original daughter and
preserves the size of the birth mark. -/
theorem futureRank_selected_of_realized {α x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    {t : ℝ≥0} (d : KilledDriver) (h : 0 < motherPath α x d t)
    (hf : jumpPowerSum (motherPath α x d) q ⊤ ≠ ⊤) {j : ℕ}
    (hj : negJumpTime (restartedMother α x t d) j ≠ ⊤) :
    futureRankSelected α x t d j ∧
      negJumpSize (motherPath α x d) (futureRank α x t d j) =
        negJumpSize (restartedMother α x t d) j := by
  obtain ⟨e, he⟩ := exists_equiv_restartedMother_ranks hx hq d h hf
  let i : {k : ℕ // ∃ s, IsRankedNegJump (restartedMother α x t d) k s} :=
    ⟨j, negJumpTime_ne_top_iff.mp hj⟩
  have hsel : futureRankSelected α x t d j := ⟨hj, e i, (he i).1⟩
  have ht := futureRank_spec hsel
  have hf' : negJumpTime (motherPath α x d) (e i) ≠ ⊤ := by
    obtain ⟨s, _, hs⟩ := (e i).2
    exact negJumpTime_ne_top_iff.mpr ⟨s, hs⟩
  have hidx := rank_eq_of_time_eq hf' ((he i).1.trans ht.symm)
  exact ⟨hsel, hidx ▸ (he i).2⟩

/-- Indices for the two daughter arrays at the cut: left for the observed
prefix, right for the restarted mother's daughters. -/
abbrev CutDaughter := ℕ ⊕ ℕ

@[expose] noncomputable def cutDaughterRank {α x : ℝ} (hx : 0 < x) (t : ℝ≥0) (d : KilledDriver) :
    CutDaughter → ℕ :=
  Sum.elim (pastRank (α := α) hx t d) (futureRank α x t d)

@[expose] def cutDaughterSelected {α x : ℝ} (hx : 0 < x) (t : ℝ≥0) (d : KilledDriver) :
    CutDaughter → Prop :=
  Sum.elim (pastRankSelected (α := α) hx t d) (futureRankSelected α x t d)

theorem cutDaughterRank_injOn {α x : ℝ} (hx : 0 < x) (t : ℝ≥0) (d : KilledDriver) :
    InjOn (cutDaughterRank (α := α) hx t d) {j | cutDaughterSelected (α := α) hx t d j} := by
  intro i hi j hj h
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (pastRank_injOn hx t d hi hj h)
    | inr j =>
      change pastRank (α := α) hx t d i = futureRank α x t d j at h
      have hh := futureRank_gt_cut hj
      exact (hh.not_ge (h ▸ pastRank_le_cut hi)).elim
  | inr i =>
    cases j with
    | inl j =>
      change futureRank α x t d i = pastRank (α := α) hx t d j at h
      have hh := futureRank_gt_cut hi
      exact (hh.not_ge (h.symm ▸ pastRank_le_cut hj)).elim
    | inr j => exact congrArg Sum.inr (futureRank_injOn α x t d hi hj h)

/-- Given the mother driver, the two arrays of selected daughter subtrees have
the law obtained by using independent seed arrays for the prefix and restart
ranks, with unused positions filled by a fixed default. -/
theorem map_cutDaughterRows {α x : ℝ} (hx : 0 < x) (t : ℝ≥0)
    (P : Measure KilledDriver) (ν : Measure DrivingArray)
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν] (D₀ : DrivingArray) :
    (P.prod (Measure.infinitePi fun _ : ℕ => ν)).map
      (fun p => (p.1, fun j => open Classical in
        if cutDaughterSelected (α := α) hx t p.1 j then p.2 (cutDaughterRank (α := α) hx t p.1 j) else D₀)) =
      (P.prod (Measure.infinitePi fun _ : CutDaughter => ν)).map
        (fun p => (p.1, fun j => open Classical in
          if cutDaughterSelected (α := α) hx t p.1 j then p.2 j else D₀)) := by
  let _ : MeasurableSingletonClass CutDaughter := ⟨fun j => by
    cases j with
    | inl i => rw [← Set.image_singleton]; exact (measurableSet_singleton i).inl_image
    | inr i => rw [← Set.image_singleton]; exact (measurableSet_singleton i).inr_image⟩
  apply map_prod_select_masked P ν _ _ _ _ (cutDaughterRank_injOn hx t) D₀
  · intro j
    cases j with
    | inl i => exact measurable_pastRank hx t i
    | inr i => exact measurable_futureRank α x t i
  · intro j
    cases j with
    | inl i => exact measurableSet_pastRankSelected hx t i
    | inr i => exact measurableSet_futureRankSelected α x t i

end GrowthFragmentationMartingales.N6
