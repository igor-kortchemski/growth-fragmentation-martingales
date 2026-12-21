/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.AreaRoot
public import GrowthFragmentationMartingales.Proofs.T68R.ConditionalCellJoin
public import GrowthFragmentationMartingales.Proofs.L23.Scaling

/-!
Partition the root's intrinsic area at a retained split into the earlier daughters,
the daughter born at the split, and the daughters of the restarted mother.
Use this partition in the switch-tree product law before integrating the early rows.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open BGW.Skorokhod (DLoc)
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68P

open N5 N6 N19 N21 T68R

/-- The area contributed by the daughter rows, in the starting mass units
of the parent. -/
@[expose] noncomputable def daughterRowsArea (α q x : ℝ) (d : KilledDriver)
    (D : ℕ → DrivingArray) : ℝ≥0∞ :=
  ∑' j, N20.daughterBirthWeight α q x d j * arrayBirthLimit α q (D j)

theorem measurable_daughterRowsArea (α q : ℝ) :
    Measurable (fun z : ℝ × (KilledDriver × (ℕ → DrivingArray)) =>
      daughterRowsArea α q z.1 z.2.1 z.2.2) := by
  apply Measurable.tsum
  intro j
  exact ((N20.measurable_daughterBirthWeight α q).comp
    (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_const))).mul
    ((measurable_arrayBirthLimit α q).comp ((measurable_pi_apply j).comp measurable_snd.snd))

/-- The total area is exhausted by the daughters' weighted areas. -/
theorem ae_genLimit_eq_daughterRowsArea
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) {q p : ℝ} (hm : c.IsLowerRoot q p)
    (had : c.IsAdmissible p) (α : ℝ) :
    (fun w => genLimit α 1 (ξ w) (ζ w) q) =ᵐ[μ]
      fun w => daughterRowsArea α q 1 (drivingArray h w [])
        (fun j u => drivingArray h w (u ++ [j])) := by
  filter_upwards [ae_genLimit_eq_weighted_subtree_limits h hm had α,
    ae_all_iff.mpr (fun j => ae_arrayBirthLimit_eq_genLimit (isCellDriving_subtree h [j]) α q)]
    with w hw hsub
  rw [hw]
  exact tsum_congr fun j => congrArg (birthWeight (ξ := ξ) (ζ := ζ) α 1 q w [j] * ·) (hsub j).symm

/-- Scaling a positive parent mass multiplies every contribution by its
lower-root power. -/
theorem daughterRowsArea_scale {α q x : ℝ} (hx : 0 < x)
    (d : KilledDriver) (D : ℕ → DrivingArray) :
    daughterRowsArea α q x d D =
      N20.birthWeight q x * daughterRowsArea α q 1 d D := by
  rw [daughterRowsArea, daughterRowsArea, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro j
  rw [← mul_assoc]
  apply congrArg (· * arrayBirthLimit α q (D j))
  unfold N20.daughterBirthWeight
  rw [negJumpSize_cellProcess_eq_unit_mul d.1.2 hx.le]
  let z := negJumpSize (cellProcess α 1 d.1.1 d.2) j
  change N20.birthWeight q (x * z) = N20.birthWeight q x * N20.birthWeight q z
  by_cases hz : 0 < z
  · rw [N20.birthWeight, ite_eq_left (mul_pos hx hz), Real.mul_rpow hx.le hz.le,
      ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _)]
    simp only [N20.birthWeight, hx, hz, ite_true]
  · have h : ¬ 0 < x * z := not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hx.le (le_of_not_gt hz))
    simp [N20.birthWeight, hz, h]

private theorem tsum_eq_subtype_of_zero {ι : Type*} (S : Set ι) (f : ι → ℝ≥0∞)
    (hf : ∀ i ∉ S, f i = 0) : (∑' i, f i) = ∑' i : S, f i := by
  rw [tsum_subtype]
  exact tsum_congr (fun i => (Set.indicator_apply_eq_self.mpr fun h => hf i h).symm)

/-- The strictly post-cut part of the original area is the contribution of
the restarted mother. Each original daughter is counted at her restart rank. -/
theorem sum_lateDaughterArea_eq_restartedMother
    {α x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q) {s : ℝ≥0} (d : KilledDriver)
    (hl : 0 < motherPath α x d s) (hfin : jumpPowerSum (motherPath α x d) q ⊤ ≠ ⊤)
    (D : ℕ → DrivingArray) :
    (∑' j, if (s : ℝ≥0∞) < negJumpTime (motherPath α x d) j then
      N20.daughterBirthWeight α q x d j * arrayBirthLimit α q (D j) else 0) =
      daughterRowsArea α q (motherPath α x d s) (motherRestartDriver α x s d)
        (fun j => D (futureRank α x s d j)) := by
  let f := motherPath α x d
  let g := restartedMother α x s d
  let I := {j : ℕ | ∃ t, IsRankedNegJump g j t}
  let J := {j : ℕ | ∃ t > s, IsRankedNegJump f j t}
  obtain ⟨eqv, he⟩ := exists_equiv_restartedMother_ranks hx hq d hl hfin
  let L (j : ℕ) := if (s : ℝ≥0∞) < negJumpTime f j then
    N20.daughterBirthWeight α q x d j * arrayBirthLimit α q (D j) else 0
  let R (j : ℕ) := N20.daughterBirthWeight α q (f s) (motherRestartDriver α x s d) j *
    arrayBirthLimit α q (D (futureRank α x s d j))
  change (∑' j, L j) = ∑' j, R j
  have hL (j : ℕ) (hj : j ∉ J) : L j = 0 := by
    by_cases h : (s : ℝ≥0∞) < negJumpTime f j
    · have htop : negJumpTime f j = ⊤ := by
        by_contra ht
        obtain ⟨t, ht⟩ := negJumpTime_ne_top_iff.mp ht
        rw [negJumpTime_of_rank ht, ENNReal.coe_lt_coe] at h
        exact hj ⟨t, h, ht⟩
      simp only [L, h, ite_true, daughterBirthWeight_eq_zero_of_negJumpTime_eq_top d htop, zero_mul]
    · simp [L, h]
  have hR (j : ℕ) (hj : j ∉ I) : R j = 0 := by
    have ht : negJumpTime g j = ⊤ := not_ne_iff.mp (fun h => hj (negJumpTime_ne_top_iff.mp h))
    have hr : N20.daughterBirthWeight α q (f s) (motherRestartDriver α x s d) j = 0 :=
      daughterBirthWeight_eq_zero_of_negJumpTime_eq_top (motherRestartDriver α x s d) ht
    simp only [R, hr, zero_mul]
  rw [tsum_eq_subtype_of_zero J L hL, tsum_eq_subtype_of_zero I R hR]
  refine (eqv.tsum_eq (fun j : J => L j)).symm.trans ?_
  apply tsum_congr
  intro j
  obtain ⟨t, ht, hJ⟩ := (eqv j).property
  have hgt : (s : ℝ≥0∞) < negJumpTime f (eqv j) :=
    (negJumpTime_of_rank hJ).symm ▸ ENNReal.coe_lt_coe.mpr ht
  have hlive := negJumpTime_ne_top_iff.mpr j.property
  have hs := (futureRank_selected_of_realized hx hq d hl hfin hlive).1
  have hj : (eqv j).val = futureRank α x s d j :=
    rank_eq_of_time_eq ((negJumpTime_of_rank hJ).trans_ne ENNReal.coe_ne_top)
      ((he j).1.trans (futureRank_spec hs).symm)
  change L (eqv j) = R j
  dsimp only [L, R]
  rw [ite_eq_left hgt, ← hj]
  exact congrArg (fun z => N20.birthWeight q z * arrayBirthLimit α q (D (eqv j))) (he j).2

/-- The area of the early rows uses the ranks in the stopped prefix. -/
@[expose] noncomputable def earlyRowsArea {x : ℝ} (α q : ℝ) (hx : 0 < x)
    (H : ℝ≥0 × DLoc) (D : ℕ → DrivingArray) : ℝ≥0∞ :=
  ∑' k, if negJumpTime (switchPrefix α hx H).1 k < (switchAge α x H : ℝ≥0∞) then
    N20.birthWeight q (negJumpSize (switchPrefix α hx H).1 k) * arrayBirthLimit α q (D k) else 0

/-- At a live cut, the exact area identity on the original rows. The
post-cut summand uses the restarted mother's own daughter ranks. -/
theorem daughterRowsArea_eq_originalSwitchTrees
    {α x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q) (D₀ : DrivingArray) (i : JumpCutIndex)
    (d : KilledDriver) (D : ℕ → DrivingArray) (h : jumpCut i d.1.1 < d.2)
    (hfin : jumpPowerSum (motherPath α x d) q ⊤ ≠ ⊤)
    (htag : ∃ j, negJumpTime (motherPath α x d) j =
      (switchAge α x (jumpCutHistory i d.1) : ℝ≥0∞)) :
    let H := jumpCutHistory i d.1
    let C := originalSwitchTrees α hx D₀ i d D
    let R := jumpRestart i d
    daughterRowsArea α q x d D =
      earlyRowsArea α q hx H C.2.2 +
      switchBirthWeight α q hx H * arrayBirthLimit α q C.2.1 +
      N20.birthWeight q (switchMass x H) *
        daughterRowsArea α q 1 R (fun j u => C.1 (u ++ [j])) := by
  intro H C R
  let s := switchAge α x H
  let f := motherPath α x d
  let before := (switchPrefix α hx H).1
  let after := motherPath α (switchMass x H) R
  have hm : f s = switchMass x H := motherPath_switchAge hx i d h
  have hmpos : 0 < switchMass x H := mul_pos hx (Real.exp_pos _)
  have hl : 0 < f s := hm ▸ hmpos
  have hR : motherRestartDriver α x s d = R := motherRestartDriver_eq_jumpRestart hx i d
  have hafter : restartedMother α x s d = after := by
    change motherPath α (f s) (motherRestartDriver α x s d) = _
    rw [hm, hR]
  let W (j : ℕ) := N20.daughterBirthWeight α q x d j * arrayBirthLimit α q (D j)
  let L (j : ℕ) := if negJumpTime f j < (s : ℝ≥0∞) then W j else 0
  let T (j : ℕ) := if negJumpTime f j = (s : ℝ≥0∞) then W j else 0
  let U (j : ℕ) := if (s : ℝ≥0∞) < negJumpTime f j then W j else 0
  have hsplit : (∑' j, W j) = (∑' j, L j) + (∑' j, T j) + ∑' j, U j := by
    rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
    apply tsum_congr
    intro j
    rcases lt_trichotomy (negJumpTime f j) (s : ℝ≥0∞) with hj | hj | hj
    · simp [L, T, U, hj, hj.ne, hj.not_gt]
    · simp [L, T, U, hj]
    · simp [L, T, U, hj, hj.ne', hj.not_gt]
  obtain ⟨eqv, he⟩ := exists_equiv_switchPrefix hx hq i d h hfin
  have dearly (j : ℕ) : C.2.2 j =
      selectSwitchRows D₀ s before after (negJumpTime f) D (.early j) := rfl
  have dtag : C.2.1 = selectSwitchRows D₀ s before after (negJumpTime f) D .tagged := rfl
  have dlate (j : ℕ) : (fun u => C.1 (u ++ [j])) =
      selectSwitchRows D₀ s before after (negJumpTime f) D (.late j) := by
    funext u
    simp only [C, originalSwitchTrees, switchTrees, assembleDrivers_append]
    rfl
  have hL : (∑' j, L j) = earlyRowsArea α q hx H C.2.2 := by
    let E (j : ℕ) := if negJumpTime before j < (s : ℝ≥0∞) then
      N20.birthWeight q (negJumpSize before j) * arrayBirthLimit α q (C.2.2 j) else 0
    change (∑' j, L j) = ∑' j, E j
    rw [tsum_eq_subtype_of_zero {j | negJumpTime f j ≤ (s : ℝ≥0∞)} L
      (fun j hj => ite_eq_right (fun h => hj h.le)),
      tsum_eq_subtype_of_zero {j | negJumpTime before j ≠ ⊤} E
        (fun j hj => ite_eq_right (fun h => hj (ne_top_of_lt h)))]
    refine (eqv.tsum_eq (fun j => L j.val)).symm.trans ?_
    apply tsum_congr
    intro j
    change L (eqv j) = E j
    by_cases hj : negJumpTime before j < (s : ℝ≥0∞)
    · dsimp only [L, E]
      rw [(he j).1, ite_eq_left hj, ite_eq_left hj,
        dearly, selectSwitchRows_early D₀ D f before after hj (he j).1]
      unfold W N20.daughterBirthWeight
      exact congrArg (fun z => N20.birthWeight q z * arrayBirthLimit α q (D (eqv j))) (he j).2
    · dsimp only [L, E]
      rw [(he j).1, ite_eq_right hj, ite_eq_right hj]
  have hT : (∑' j, T j) = switchBirthWeight α q hx H * arrayBirthLimit α q C.2.1 := by
    obtain ⟨j, hj⟩ := htag
    rw [tsum_eq_single j (fun k hk => ite_eq_right (fun hh =>
      hk (rank_eq_of_time_eq (hh.trans_ne ENNReal.coe_ne_top) (hh.trans hj.symm))))]
    change (if negJumpTime f j = (s : ℝ≥0∞) then W j else 0) = _
    rw [ite_eq_left hj, dtag, selectSwitchRows_tagged D₀ D f before after hj,
      switchBirthWeight_eq_daughterBirthWeight hx i d h hj]
  have hU : (∑' j, U j) = N20.birthWeight q (switchMass x H) *
      daughterRowsArea α q 1 R (fun j u => C.1 (u ++ [j])) := by
    calc
      _ = daughterRowsArea α q (f s) (motherRestartDriver α x s d)
            (fun j => D (futureRank α x s d j)) :=
        sum_lateDaughterArea_eq_restartedMother hx hq d hl hfin D
      _ = N20.birthWeight q (switchMass x H) *
          daughterRowsArea α q 1 R (fun j u => C.1 (u ++ [j])) := by
        rw [hm, hR, daughterRowsArea_scale hmpos]
        congr 1
        unfold daughterRowsArea
        apply tsum_congr
        intro j
        dsimp only
        by_cases hj : negJumpTime after j ≠ ⊤
        · rw [dlate, ← hafter, selectSwitchRows_late D₀ D hx hq d before hl hfin (hafter.symm ▸ hj)]
        · have hz : negJumpTime (motherPath α 1 R) j = ⊤ :=
            not_ne_iff.mp (fun h => hj ((motherPath_negJumpTime_ne_top_iff_unit hmpos R j).mpr h))
          simp only [daughterBirthWeight_eq_zero_of_negJumpTime_eq_top R hz, zero_mul]
  exact hsplit.trans (by rw [hL, hT, hU])

end GrowthFragmentationMartingales.T68P
