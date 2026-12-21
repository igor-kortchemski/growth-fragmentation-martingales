/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.CutoffMatching
public import BGW.Skorokhod.JumpEnumeration
public import PlanarMapsGrowthFragmentations.Limit.JumpsBasic

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open BGW.Skorokhod (DLoc localJumpTimeCover localJumpTimeCover_spec)
open scoped NNReal ENNReal Classical Topology

namespace GrowthFragmentationMartingales.T68R

/-- Cutoffs at which prefix survival and jump comparisons are separated.
At a jump both the value and the left value are tested. -/
@[expose] def RegularWatchCutoff (b : ℝ) (f : ℝ≥0 → ℝ) : Prop :=
  b ∉ rationalPrefixInfima f ∧ b ≠ f 0 ∧
    ∀ t, f t ≠ Function.leftLim f t →
      b ≠ f t ∧ b ≠ Function.leftLim f t ∧ b ≠ drop f t

private theorem prefixInf_eq_iInf_eval (f : DLoc) (T : ℝ≥0) :
    sInf (f.1 '' Iic T) = ⨅ r : ℚ, f.1 (min (r : ℝ).toNNReal T) := by
  have hc : IsCompact (Iic T) := by rw [← Icc_bot]; exact isCompact_Icc
  have hb := (isBounded_image_of_isCadlag_of_isCompact f.2 hc).bddBelow
  have hb' : BddBelow (range fun r : ℚ => f.1 (min (r : ℝ).toNNReal T)) := by
    refine hb.mono ?_
    rintro _ ⟨r, rfl⟩
    exact ⟨_, min_le_right _ _, rfl⟩
  apply le_antisymm
  · exact le_ciInf fun r => csInf_le hb ⟨_, min_le_right _ _, rfl⟩
  · have hn : (f.1 '' Iic T).Nonempty :=
      ⟨f.1 0, mem_image_of_mem f.1 (show (0 : ℝ≥0) ∈ Iic T by simp)⟩
    refine le_csInf hn ?_
    rintro _ ⟨t, ht, rfl⟩
    exact (prefix_lower_bound_iff_rational f.2.isRightContinuous _ T).mpr (ciInf_le hb') t ht

theorem measurable_dloc_prefixInf (T : ℝ≥0) :
    Measurable (fun f : DLoc => sInf (f.1 '' Iic T)) := by
  simp_rw [prefixInf_eq_iInf_eval]
  exact Measurable.iInf fun r => DLoc.measurable_eval (min (r : ℝ).toNNReal T)

/-- A countable set of deterministic levels suffices for any
countable family of random watches, under a fixed finite law. -/
theorem exists_countable_badWatchCutoffs {W I : Type*} [MeasurableSpace W] [Countable I]
    {μ : Measure W} [IsFiniteMeasure μ] {f : W → I → ℝ≥0 → ℝ}
    (hm : ∀ i t, Measurable (fun w => f w i t))
    (hf : ∀ᵐ w ∂μ, ∀ i, IsCadlag (f w i)) :
    ∃ B : Set ℝ, B.Countable ∧ ∀ b ∉ B, ∀ᵐ w ∂μ, ∀ i, RegularWatchCutoff b (f w i) := by
  choose F hF he using fun i : I => Xi.exists_measurable_cadlag_version (hm i)
    (hf.mono fun w hw => hw i)
  let jump (n : ℕ) (g : DLoc) := (localJumpTimeCover n g).untopD 0
  have hjump (n : ℕ) : Measurable (jump n) := (localJumpTimeCover_spec.1 n).untopD 0
  let val (n : ℕ) (g : DLoc) := g.1 (jump n g)
  let prev (n : ℕ) (g : DLoc) := Function.leftLim g.1 (jump n g)
  have hv (n : ℕ) : Measurable (val n) :=
    DLoc.measurable_eval₂.comp (measurable_id.prodMk (hjump n))
  have hp (n : ℕ) : Measurable (prev n) :=
    (BGW.StableTrees.measurable_leftLim_of_cadlag DLoc.measurable_eval₂ fun g => g.2).comp
      (measurable_id.prodMk (hjump n))
  let test : ℚ ⊕ (Unit ⊕ (ℕ ⊕ (ℕ ⊕ ℕ))) → DLoc → ℝ
    | .inl r => fun g => sInf (g.1 '' Iic (r : ℝ).toNNReal)
    | .inr (.inl _) => fun g => g.1 0
    | .inr (.inr (.inl n)) => val n
    | .inr (.inr (.inr (.inl n))) => prev n
    | .inr (.inr (.inr (.inr n))) => fun g => prev n g - val n g
  have htest (j) : Measurable (test j) := by
    rcases j with r | (_ | (n | (n | n)))
    · exact measurable_dloc_prefixInf _
    · exact DLoc.measurable_eval 0
    · exact hv n
    · exact hp n
    · exact (hp n).sub (hv n)
  let B := ⋃ i : I, ⋃ j, {b : ℝ | 0 < μ {w | test j (F i w) = b}}
  refine ⟨B, countable_iUnion fun i => countable_iUnion fun j =>
    Measure.countable_meas_level_set_pos ((htest j).comp (hF i)), ?_⟩
  intro b hb
  have havoid (i j) : ∀ᵐ w ∂μ, test j (F i w) ≠ b := by
    have H : μ {w | test j (F i w) = b} = 0 :=
      nonpos_iff_eq_zero.mp (not_lt.mp fun hp' => hb (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, hp'⟩⟩))
    exact measure_eq_zero_iff_ae_notMem.mp H
  filter_upwards [ae_all_iff.mpr he, ae_all_iff.mpr fun i => ae_all_iff.mpr (havoid i)] with w hw H i
  rw [← hw i]
  refine ⟨fun ⟨r, hr⟩ => H i (.inl r) hr, (H i (.inr (.inl ()))).symm, ?_⟩
  intro t ht
  have ht0 : 0 < t := by
    by_contra! h
    rw [le_antisymm h zero_le, leftLim_eq_of_isBot isBot_zero] at ht
    exact ht rfl
  obtain ⟨n, hn⟩ := localJumpTimeCover_spec.2 (F i w) t ht0 ht
  have hj : jump n (F i w) = t := by dsimp [jump]; rw [hn]; rfl
  exact ⟨by simpa [test, val, hj] using (H i (.inr (.inr (.inl n)))).symm,
    by simpa [test, prev, hj] using (H i (.inr (.inr (.inr (.inl n))))).symm,
    by simpa [test, prev, val, hj, drop] using (H i (.inr (.inr (.inr (.inr n))))).symm⟩

/-- Positive levels avoiding countably many exceptions can be chosen
to converge to zero while staying below one. -/
theorem exists_cutoffSequence_avoiding {B : Set ℝ} (hB : B.Countable) :
    ∃ b : ℕ → ℝ, (∀ n, b n ∈ Ioo 0 1 ∧ b n ∉ B) ∧ Tendsto b atTop (𝓝 0) := by
  have h (n : ℕ) : ∃ t : ℝ, t ∈ Ioo 0 (1 / ((n : ℝ) + 1)) ∧ t ∉ B := by
    obtain ⟨t, ht, hB'⟩ := dense_iff_inter_open.mp (hB.dense_compl ℝ) _
      isOpen_Ioo (nonempty_Ioo.mpr (by positivity : 0 < (1 : ℝ) / ((n : ℝ) + 1)))
    exact ⟨t, ht, hB'⟩
  choose b hb hnot using h
  have hb₁ (n : ℕ) : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
  exact ⟨b, fun n => ⟨⟨(hb n).1, (hb n).2.trans_le (hb₁ n)⟩, hnot n⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n => (hb n).1.le) (fun n => (hb n).2.le)⟩

end GrowthFragmentationMartingales.T68R
