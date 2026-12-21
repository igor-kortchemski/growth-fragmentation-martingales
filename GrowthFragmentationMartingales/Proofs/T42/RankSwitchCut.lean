/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.SwitchAlignment
public import GrowthFragmentationMartingales.Proofs.P22.CellJumps

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open PlanarMapsGrowthFragmentations.Xi (signedJump)

namespace GrowthFragmentationMartingales.N21

open N5 N6

/-- Each realized daughter rank has a unique first representative in a
surjective enumeration of the jump cuts. -/
theorem existsUnique_firstLiveJump_of_rank {α x : ℝ} (hx : 0 < x)
    (e : ℕ → JumpCutIndex) (he : Function.Surjective e)
    (d : KilledDriver) {j : ℕ} (hj : negJumpTime (motherPath α x d) j ≠ ⊤) :
    ∃! n : ℕ, firstLiveJump e n d ∧
      (switchAge α x (jumpCutHistory (e n) d.1) : ℝ≥0∞) = negJumpTime (motherPath α x d) j := by
  classical
  obtain ⟨t, ht⟩ := negJumpTime_ne_top_iff.mp hj
  have ht0 : 0 < t := by
    apply pos_of_ne_zero
    rintro rfl
    have hh := ht.1
    rw [negJump_zero] at hh
    exact (lt_irrefl _ hh)
  obtain ⟨a, ha0, ha, haj, hat⟩ := exists_eventTime_of_negJump_pos d.1.2 hx ht0 ht.1
  have haj' : d.1.1 a ≠ Function.leftLim d.1.1 a := fun h =>
    (lt_irrefl (0 : ℝ)) (by simpa only [signedJump, h, sub_self] using haj)
  obtain ⟨i, hi⟩ := exists_jumpCut_eq d.1.2 ha0 haj'
  obtain ⟨k, rfl⟩ := he i
  have hsome : ∃ k, jumpCut (e k) d.1.1 = (a : ℝ≥0∞) := ⟨k, hi⟩
  let n := Nat.find hsome
  have hn : jumpCut (e n) d.1.1 = (a : ℝ≥0∞) := Nat.find_spec hsome
  have hfirst : firstLiveJump e n d := by
    refine ⟨fun k hk => ?_, hn ▸ ha⟩
    exact Nat.not_lt_of_ge (Nat.find_min' hsome (hk.trans hn)) k.isLt
  have hage : switchAge α x (jumpCutHistory (e n) d.1) = t := by
    rw [switchAge_jumpCutHistory, hn, ENNReal.toNNReal_coe, hat]
  refine ⟨n, ⟨hfirst, ?_⟩, ?_⟩
  · rw [hage, negJumpTime_of_rank ht]
  · intro m hm
    have htm : switchAge α x (jumpCutHistory (e m) d.1) = t :=
      ENNReal.coe_inj.mp (hm.2.trans (negJumpTime_of_rank ht))
    have hclock : eventTime α x d.1.1 (jumpCut (e m) d.1.1).toNNReal = eventTime α x d.1.1 a :=
      (switchAge_jumpCutHistory α x (e m) d.1).symm.trans (htm.trans hat.symm)
    have hfin : jumpCut (e m) d.1.1 ≠ ⊤ := ne_top_of_lt hm.1.2
    have hem : jumpCut (e m) d.1.1 = (a : ℝ≥0∞) :=
      (ENNReal.coe_toNNReal hfin).symm.trans
        (congrArg (fun s : ℝ≥0 => (s : ℝ≥0∞)) ((eventTime_strictMono d.1.2 hx).injective hclock))
    apply le_antisymm _ (Nat.find_min' hsome hem)
    by_contra! hnm
    exact hm.1.1 ⟨n, hnm⟩ (hn.trans hem.symm)

end GrowthFragmentationMartingales.N21
