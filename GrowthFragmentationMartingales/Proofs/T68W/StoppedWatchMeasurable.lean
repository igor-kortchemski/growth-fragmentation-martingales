/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.FreezeTime

public section

open MeasureTheory Set PlanarMapsGrowthFragmentations
open BGW.Skorokhod (DLoc localJumpTimeCover localJumpTimeCover_spec)
open scoped NNReal ENNReal Classical

namespace GrowthFragmentationMartingales.T68W

open T68R

/-- At a regular cutoff, a stopped watch is an almost surely measurable
càdlàg path. Prefix survival is tested at rational times, and potential
splits are checked using a measurable enumeration of the jumps. -/
theorem aePath_stoppedWatch {W : Type*} [MeasurableSpace W] {μ : Measure W}
    {f : W → Path} (hm : ∀ t, Measurable (fun w => f w t)) (hf : ∀ᵐ w ∂μ, IsCadlag (f w))
    {b : ℝ} (hb : 0 < b) (hreg : ∀ᵐ w ∂μ, RegularWatchCutoff b (f w)) :
    AEPath μ (fun w (t : ℝ≥0) => if (t : ℝ≥0∞) < watchRetainedStop b b (f w) then f w t else 0) := by
  refine ⟨fun t => ?_, hf.mono fun w hw => isCadlag_eraseAt hw _⟩
  obtain ⟨F,hF,hEq⟩ := Xi.exists_measurable_cadlag_version hm hf
  let j (k : ℕ) (g : DLoc) := (localJumpTimeCover k g).untopD 0
  have hj (k : ℕ) : Measurable (j k) := (localJumpTimeCover_spec.1 k).untopD 0
  let S := {g : DLoc | ∃ η > 0, ∀ s ≤ t, b + η ≤ g.1 s}
  let J := ⋂ k : ℕ, {g : DLoc | j k g ≤ t → drop g.1 (j k g) ≤ b}
  have hS : MeasurableSet S :=
    measurableSet_has_prefix_margin measurable_const DLoc.measurable_eval₂
      (fun g : DLoc => g.2.isRightContinuous) b
  have hJ : MeasurableSet J := by
    refine MeasurableSet.iInter fun k => ?_
    have ht : MeasurableSet {g : DLoc | j k g ≤ t} := measurableSet_le (hj k) measurable_const
    have H := measurable_id.prodMk (hj k)
    have hd : Measurable (fun g : DLoc => drop g.1 (j k g)) :=
      ((BGW.StableTrees.measurable_leftLim_of_cadlag DLoc.measurable_eval₂ fun g => g.2).comp H).sub
        (DLoc.measurable_eval₂.comp H)
    have he : {g : DLoc | j k g ≤ t → drop g.1 (j k g) ≤ b} =
        {g : DLoc | j k g ≤ t}ᶜ ∪ {g : DLoc | drop g.1 (j k g) ≤ b} := by
      ext g
      simp only [mem_ofPred_eq,mem_union,mem_compl_iff]
      exact imp_iff_not_or
    rw [he]
    exact ht.compl.union (measurableSet_le hd measurable_const)
  refine ((DLoc.measurable_eval t).indicator (hS.inter hJ) |>.comp hF).aemeasurable.congr ?_
  filter_upwards [hEq,hreg] with w he hr
  rw [← he] at hr ⊢
  let g := F w
  have H : g ∈ S ∩ J ↔ (t : ℝ≥0∞) < watchRetainedStop b b g.1 := by
    rw [lt_watchRetainedStop_iff g.2 hb]
    constructor
    · rintro ⟨⟨η,hη,hs⟩,hd⟩
      refine ⟨fun s hst => (lt_add_of_pos_right b hη).trans_le (hs s hst),fun s hst hh => ?_⟩
      have hpos : 0 < s := by
        by_contra! h
        have hzero := le_antisymm h bot_le
        exact hb.not_gt (by
          simpa only [hzero,drop,leftLim_eq_of_isBot isBot_zero,sub_self] using hh.1)
      have hne : g.1 s ≠ Function.leftLim g.1 s := by
        intro he'
        exact hb.not_gt (by simpa only [drop,he',sub_self] using hh.1)
      obtain ⟨k,hk⟩ := localJumpTimeCover_spec.2 g s hpos hne
      have hj' : j k g = s := by dsimp [j]; rw [hk]; rfl
      have hle : drop g.1 (j k g) ≤ b := (mem_iInter.mp hd k) (hj'.symm ▸ hst)
      exact hh.1.not_ge (hj' ▸ hle)
    · rintro ⟨hs,hd⟩
      refine ⟨?_,mem_iInter.mpr fun k ht => ?_⟩
      · exact (prefix_gap_of_not_mem_rationalPrefixInfima g.2 hr.1 (hs t le_rfl).ne').resolve_right
          (fun ⟨s,hst,hh⟩ => hh.not_ge (hs s hst).le)
      · exact le_of_not_gt fun h => hd _ ht ⟨h,fun s hs' => hs s (hs'.trans ht)⟩
  change (S ∩ J).indicator (fun z : DLoc => z.1 t) g =
    if (t : ℝ≥0∞) < watchRetainedStop b b g.1 then g.1 t else 0
  by_cases ht : (t : ℝ≥0∞) < watchRetainedStop b b g.1
  · rw [indicator_of_mem (H.mpr ht),ite_eq_left ht]
  · rw [indicator_of_notMem (fun h => ht (H.mp h)),ite_eq_right ht]

end GrowthFragmentationMartingales.T68W
