/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.RankFiniteness
public import GrowthFragmentationMartingales.Proofs.L32.JumpTransport
public import GrowthFragmentationMartingales.Proofs.L32.PastRanks

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod
open PlanarMapsGrowthFragmentations.Xi (jumpTimes signedJump)

namespace GrowthFragmentationMartingales.N13

open N5 N6 N2Shift

/-- A sum over realized daughter ranks is the corresponding sum over live negative driver jumps.
The test records the daughter's physical birth time and size. -/
theorem tsum_daughters_eq_driver {α x w : ℝ} {y : Path} {l : ℝ≥0∞}
    (hy : IsCadlag y) (hx : 0 < x) (hw : 0 ≤ w)
    (hfin : jumpPowerSum (cellProcess α x y l) w ⊤ ≠ ⊤)
    (F : ℝ≥0 → ℝ → ℝ≥0∞) :
    (∑' j : ℕ, if negJumpTime (cellProcess α x y l) j ≠ ⊤ then
      F (negJumpTime (cellProcess α x y l) j).toNNReal (negJumpSize (cellProcess α x y l) j)
      else 0) =
    ∑' s : jumpTimes y, if (s.1 : ℝ≥0∞) < l ∧ signedJump y s.1 < 0 then
      F (eventTime α x y s.1) (x * Real.exp (Function.leftLim y s.1) *
        (1 - Real.exp (signedJump y s.1))) else 0 := by
  classical
  let f := cellProcess α x y l
  let A := {j : ℕ | negJumpTime f j ≠ ⊤}
  let B := {s : jumpTimes y | (s.1 : ℝ≥0∞) < l ∧ signedJump y s.1 < 0}
  have hr (s : B) : ∃ j, IsRankedNegJump f j (eventTime α x y s.1.1) :=
    exists_rank_of_jumpPowerSum_ne_top hw hfin
      ((negJump_eventTime_pos_iff hy hx s.1.2.1 s.2.1).mpr s.2.2)
  let e (s : B) : A := ⟨(hr s).choose,
    by
      change negJumpTime f (hr s).choose ≠ ⊤
      rw [negJumpTime_of_rank (hr s).choose_spec]
      exact ENNReal.coe_ne_top⟩
  have he (s : B) : negJumpTime f (e s).1 = (eventTime α x y s.1.1 : ℝ≥0∞) :=
    negJumpTime_of_rank (hr s).choose_spec
  have hb : Function.Bijective e := by
    constructor
    · intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      apply (eventTime_strictMono hy hx).injective
      apply ENNReal.coe_injective
      rw [← he a, ← he b, hab]
    · intro j
      obtain ⟨t, ht⟩ := (negJumpTime_ne_top_iff.mp j.2)
      have ht0 : 0 < t := by
        by_contra! h
        have hbad := ht.1
        rw [le_antisymm h zero_le, negJump_zero] at hbad
        exact (lt_irrefl 0) hbad
      obtain ⟨s, hs0, hs, hj, htime⟩ := exists_eventTime_of_negJump_pos hy hx ht0 ht.1
      let p : B := ⟨⟨s, hs0, hj.ne⟩, hs, hj⟩
      have hpr : IsRankedNegJump f (e p).1 t := htime ▸ (hr p).choose_spec
      apply Exists.intro p
      apply Subtype.ext
      exact Nat.cast_inj.mp (hpr.2.symm.trans ht.2)
  change (∑' j : ℕ, if j ∈ A then F (negJumpTime f j).toNNReal (negJumpSize f j) else 0) =
    ∑' s : jumpTimes y, if s ∈ B then F (eventTime α x y s.1)
      (x * Real.exp (Function.leftLim y s.1) * (1 - Real.exp (signedJump y s.1))) else 0
  let FA (j : ℕ) := F (negJumpTime f j).toNNReal (negJumpSize f j)
  let FB (s : jumpTimes y) := F (eventTime α x y s.1)
    (x * Real.exp (Function.leftLim y s.1) * (1 - Real.exp (signedJump y s.1)))
  have hA : (∑' j, if j ∈ A then FA j else 0) = ∑' j : A, FA j := by
    rw [tsum_subtype]
    exact tsum_congr fun j => by by_cases hj : j ∈ A <;> simp [hj]
  have hB : (∑' s, if s ∈ B then FB s else 0) = ∑' s : B, FB s := by
    rw [tsum_subtype]
    exact tsum_congr fun s => by by_cases hs : s ∈ B <;> simp [hs]
  change (∑' j, if j ∈ A then FA j else 0) = ∑' s, if s ∈ B then FB s else 0
  rw [hA, hB, ← (Equiv.ofBijective e hb).tsum_eq]
  apply tsum_congr
  intro s
  change F (negJumpTime f (e s).1).toNNReal (negJumpSize f (e s).1) = _
  rw [he s, ENNReal.toNNReal_coe, negJumpSize_of_rank (hr s).choose_spec,
    negJump_eventTime hy hx s.1.2.1 s.2.1, ite_eq_left s.2.2]

end GrowthFragmentationMartingales.N13
