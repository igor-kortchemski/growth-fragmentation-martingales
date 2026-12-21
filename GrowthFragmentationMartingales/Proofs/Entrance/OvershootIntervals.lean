/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.FirstPassage
public import BGW.Skorokhod.JumpDetection

public section

open Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (jumpSize finite_setOf_jump_gt_cadlag)

namespace GrowthFragmentationMartingales.N17

private theorem leftLim_le_of_before {y : Path} (hy : IsCadlag y) {t : ℝ≥0}
    (ht : 0 < t) {r : ℝ} (h : ∀ s < t, y s ≤ r) : Function.leftLim y t ≤ r := by
  let _ : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  apply le_of_tendsto (hy.tendsto_nhdsLT_leftLim t)
  have hm : ∀ᶠ s in 𝓝[<] t, s ∈ Iio t := self_mem_nhdsWithin
  exact hm.mono fun s hs => h s hs

/-- At a positive excess, the crossing in a finite cycle belongs to one of the
finitely many jumps larger than the excess threshold. Each jump contributes one
half-open interval of levels. -/
theorem overshootLevels_eq_iUnion_intervals {y : Path} (hy : IsCadlag y) (hy0 : y 0 = 0)
    {a z : ℝ} (hz : 0 < z) (hfin : upperPassage a y < ⊤) :
    let T := (upperPassage a y).toNNReal
    let J := {t : ℝ≥0 | t ≤ T ∧ z < jumpSize y t}
    J.Finite ∧
      {r : ℝ | 0 ≤ r ∧ r < y T ∧ z < y (upperPassage r y).toNNReal - r} =
        ⋃ t : J, Ico (max 0 (sSup (y '' Iio t.val))) (min (y T) (y t.val - z)) := by
  dsimp only
  let T := (upperPassage a y).toNNReal
  let J := {t : ℝ≥0 | t ≤ T ∧ z < jumpSize y t}
  refine ⟨finite_setOf_jump_gt_cadlag hy hz T, ?_⟩
  have hb (t : ℝ≥0) : BddAbove (y '' Iio t) :=
    (isBounded_image_of_isCadlag_of_isCompact hy (show IsCompact (Iic t) by
      rw [← Icc_bot]; exact isCompact_Icc)).bddAbove.mono (image_mono Iio_subset_Iic_self)
  ext r
  constructor
  · rintro ⟨hr, hrT, hex⟩
    let t := (upperPassage r y).toNNReal
    have hτ := upperPassage_le_cycle_end hfin hrT
    have htf : upperPassage r y ≠ ⊤ := ne_top_of_lt (hτ.trans_lt hfin)
    have htT : t ≤ T := ENNReal.toNNReal_mono hfin.ne hτ
    have ht0 : 0 < t := by
      by_contra! h
      have ht : t = 0 := le_antisymm h bot_le
      change z < y t - r at hex
      rw [ht, hy0] at hex
      linarith
    have hbefore (s : ℝ≥0) (hst : s < t) : y s ≤ r :=
      le_level_before_upperPassage (by
        have hst' := ENNReal.coe_lt_coe.mpr hst
        exact (ENNReal.coe_toNNReal htf) ▸ hst')
    have hj : z < jumpSize y t := by
      unfold jumpSize
      have hl := leftLim_le_of_before hy ht0 hbefore
      have hh : z < y t - Function.leftLim y t := hex.trans_le (sub_le_sub_left hl _)
      exact hh.trans_le (le_abs_self _)
    refine mem_iUnion.mpr ⟨⟨t, htT, hj⟩, max_le hr ?_, lt_min hrT (by linarith [hex])⟩
    exact csSup_le ⟨y 0, mem_image_of_mem y ht0⟩ (by rintro _ ⟨s, hs, rfl⟩; exact hbefore s hs)
  · intro hm
    obtain ⟨t, ht⟩ := mem_iUnion.mp hm
    have hleft : sSup (y '' Iio t.val) ≤ r := (le_max_right _ _).trans ht.1
    have hright : r < y t.val - z := ht.2.trans_le (min_le_right _ _)
    have hτ : upperPassage r y = (t.val : ℝ≥0∞) := by
      apply le_antisymm
      · exact upperPassage_le_of_lt (show r < y t.val by linarith)
      · by_contra! hh
        obtain ⟨s, hst, hs⟩ := upperPassage_lt_iff.mp hh
        exact hs.not_ge ((le_csSup (hb _) (mem_image_of_mem y hst)).trans hleft)
    refine ⟨(le_max_left _ _).trans ht.1, ht.2.trans_le (min_le_left _ _), ?_⟩
    rw [hτ, ENNReal.toNNReal_coe]
    linarith

end GrowthFragmentationMartingales.N17
