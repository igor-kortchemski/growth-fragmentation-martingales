/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.CutDriverRows

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N6

private theorem late_birth_iff {f : Path} {j : ℕ} {t : ℝ≥0} :
    (∃ s > t, IsRankedNegJump f j s) ↔
      (t : ℝ≥0∞) < negJumpTime f j ∧ negJumpTime f j ≠ ⊤ := by
  constructor
  · rintro ⟨s, hs, hj⟩
    rw [negJumpTime_of_rank hj]
    exact ⟨ENNReal.coe_lt_coe.mpr hs, ENNReal.coe_ne_top⟩
  · rintro ⟨h, hf⟩
    obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp hf
    rw [negJumpTime_of_rank hs, ENNReal.coe_lt_coe] at h
    exact ⟨s, h, hs⟩

private theorem daughterContribution_time_add (α : ℝ) (t s : ℝ≥0) (b : ℝ≥0∞)
    (hb : b ≠ ⊤) (z : ℝ) (D : DrivingArray) :
    daughterContribution α ((t : ℝ≥0∞) + b) z D (t + s) = daughterContribution α b z D s := by
  classical
  have he : (t : ℝ≥0∞) + b ≤ ((t + s : ℝ≥0) : ℝ≥0∞) ↔ b ≤ (s : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.add_le_add_iff_left ENNReal.coe_ne_top]
  rw [daughterContribution, daughterContribution]
  by_cases hs : b ≤ (s : ℝ≥0∞)
  · rw [ite_eq_left (he.mpr hs), ite_eq_left hs, ENNReal.toNNReal_add ENNReal.coe_ne_top hb,
      ENNReal.toNNReal_coe, add_tsub_add_eq_tsub_left]
  · rw [ite_eq_right (mt he.mp hs), ite_eq_right hs]

/-- At a living mother's cut, the future population consists of the population
from her restarted trajectory and the continuations below daughters born by
the cut. The restarted trajectory uses precisely the later-born daughter
subtrees, with their original driver arrays reindexed by the new ranks. -/
theorem assemblePopulation_after_cut {α x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    {t : ℝ≥0} (d : KilledDriver) (h : 0 < motherPath α x d t)
    (hf : jumpPowerSum (motherPath α x d) q ⊤ ≠ ⊤) (D : ℕ → DrivingArray) (s : ℝ≥0) :
    let f := motherPath α x d
    let g := restartedMother α x t d
    assemblePopulation α (negJumpTime f) (negJumpSize f) D (f (t + s)) (t + s) =
      assemblePopulation α (negJumpTime g) (negJumpSize g) (fun j => D (futureRank α x t d j)) (g s) s +
        Measure.sum fun j : ℕ =>
          open Classical in
          if negJumpTime f j ≤ (t : ℝ≥0∞) then
            daughterContribution α (negJumpTime f j) (negJumpSize f j) (D j) (t + s)
          else 0 := by
  classical
  let f := motherPath α x d
  let g := restartedMother α x t d
  let P (j : ℕ) := daughterContribution α (negJumpTime f j) (negJumpSize f j) (D j) (t + s)
  let H (j : ℕ) := daughterContribution α (negJumpTime g j) (negJumpSize g j)
    (D (futureRank α x t d j)) s
  let L : Set ℕ := {j | ∃ v > t, IsRankedNegJump f j v}
  have hg : f (t + s) = g s := cellProcess_restart_clockCut d.1.2 hx h s
  have hP : Measure.sum P = (Measure.sum fun j : L => P j) +
      Measure.sum (fun j : ℕ => if negJumpTime f j ≤ (t : ℝ≥0∞) then P j else 0) := by
    ext B hB
    simp only [Measure.add_apply, Measure.sum_apply _ hB]
    rw [tsum_subtype L (fun j => P j B), ← ENNReal.tsum_add]
    apply tsum_congr
    intro j
    by_cases hj : negJumpTime f j ≤ (t : ℝ≥0∞)
    · have hnot : j ∉ L := fun hl =>
        (late_birth_iff.mp hl).1.not_ge hj
      rw [indicator_of_notMem hnot, ite_eq_left hj, zero_add]
    · have ht : (t : ℝ≥0∞) < negJumpTime f j := lt_of_not_ge hj
      by_cases hfin : negJumpTime f j = ⊤
      · have hnot : j ∉ L := fun hl => (late_birth_iff.mp hl).2 hfin
        have hzero : P j = 0 := by
          simp [P, daughterContribution, hfin, ENNReal.coe_ne_top]
        rw [indicator_of_notMem hnot, ite_eq_right hj, hzero, zero_add]
      · have hl : j ∈ L := late_birth_iff.mpr ⟨ht, hfin⟩
        rw [indicator_of_mem hl, ite_eq_right hj, Measure.coe_zero, Pi.zero_apply, add_zero]
  have hPH : (Measure.sum fun j : L => P j) = Measure.sum H := by
    obtain ⟨e, he⟩ := exists_equiv_restartedMother_ranks hx hq d h hf
    ext B hB
    simp only [Measure.sum_apply _ hB]
    have hsum : (∑' (j : {j // ∃ v, IsRankedNegJump g j v}), H j B) = ∑' j, H j B := by
      change (∑' (j : ↑{j : ℕ | ∃ v, IsRankedNegJump g j v}), H j B) = _
      rw [tsum_subtype {j : ℕ | ∃ v, IsRankedNegJump g j v} (fun j => H j B)]
      apply tsum_congr
      intro j
      by_cases hj : ∃ v, IsRankedNegJump g j v
      · rw [indicator_of_mem (show j ∈ {j : ℕ | ∃ v, IsRankedNegJump g j v} from hj)]
      · have hz : negJumpTime g j = ⊤ := not_ne_iff.mp (mt negJumpTime_ne_top_iff.mp hj)
        rw [indicator_of_notMem (show j ∉ {j : ℕ | ∃ v, IsRankedNegJump g j v} from hj)]
        simp [H, daughterContribution, hz, ENNReal.coe_ne_top]
    rw [← hsum]
    change (∑' j : {j // ∃ v > t, IsRankedNegJump f j v}, P j B) = _
    rw [← e.tsum_eq (fun j => P j B)]
    apply tsum_congr
    intro j
    have hj : negJumpTime g j ≠ ⊤ := negJumpTime_ne_top_iff.mpr j.2
    have hs := (futureRank_selected_of_realized hx hq d h hf hj).1
    have htime := (he j).1.trans (futureRank_spec hs).symm
    have hidx := rank_eq_of_time_eq (late_birth_iff.mp (e j).2).2 htime
    change daughterContribution α (negJumpTime f (e j)) (negJumpSize f (e j)) (D (e j)) (t + s) B =
      daughterContribution α (negJumpTime g j) (negJumpSize g j) (D (futureRank α x t d j)) s B
    rw [(he j).1, (he j).2, hidx, daughterContribution_time_add α t s _ hj]
  dsimp only
  change rootAtom (f (t + s)) + Measure.sum P =
    rootAtom (g s) + Measure.sum H + Measure.sum _
  rw [hg, hP, hPH, add_assoc]

/-- If the mother is absorbed by the cut, every realized daughter rank was
born by the cut. In that case the mother contributes no continuation. -/
theorem assemblePopulation_after_cut_of_dead {α x : ℝ} (hx : 0 < x)
    {t : ℝ≥0} (d : KilledDriver) (h : ¬ 0 < motherPath α x d t)
    (D : ℕ → DrivingArray) (s : ℝ≥0) :
    let f := motherPath α x d
    assemblePopulation α (negJumpTime f) (negJumpSize f) D (f (t + s)) (t + s) =
      Measure.sum fun j : ℕ =>
        open Classical in
        if negJumpTime f j ≤ (t : ℝ≥0∞) then
          daughterContribution α (negJumpTime f j) (negJumpSize f j) (D j) (t + s)
        else 0 := by
  classical
  let f := motherPath α x d
  have hz : f (t + s) = 0 := cellProcess_eq_zero_of_not_pos d.1.2 hx le_self_add h
  change assemblePopulation α (negJumpTime f) (negJumpSize f) D (f (t + s)) (t + s) = _
  rw [hz, assemblePopulation, rootAtom, ite_eq_right (lt_irrefl _), zero_add]
  apply Measure.sum_congr
  intro j
  by_cases hj : negJumpTime f j ≤ (t : ℝ≥0∞)
  · rw [ite_eq_left hj]
  · have htop : negJumpTime f j = ⊤ := by
      by_contra ht
      obtain ⟨v, hv, hr⟩ := late_birth_iff.mpr ⟨lt_of_not_ge hj, ht⟩
      have hvz : f v = 0 := cellProcess_eq_zero_of_not_pos d.1.2 hx hv.le h
      have hp := hr.1
      simp [negJump, hvz] at hp
    change daughterContribution α (negJumpTime f j) (negJumpSize f j) (D j) (t + s) =
      if negJumpTime f j ≤ (t : ℝ≥0∞) then
        daughterContribution α (negJumpTime f j) (negJumpSize f j) (D j) (t + s) else 0
    simp [daughterContribution, htop, ENNReal.coe_ne_top]

end GrowthFragmentationMartingales.N6
