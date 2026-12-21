/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.BirthClock
public import BGW.Skorokhod.JumpDetection

public section

open Set Filter PlanarMapsGrowthFragmentations
open scoped NNReal Topology

namespace GrowthFragmentationMartingales.T68R

/-- On a compact interval a positive level avoided by all jump sizes
is separated uniformly from the signed drops. -/
theorem exists_gap_from_drop_on_compact {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    {T : ℝ≥0} {b : ℝ} (hb : 0 < b) (havoid : ∀ t ≤ T, drop f t ≠ b) :
    ∃ δ > 0, ∀ t ≤ T, δ ≤ |drop f t - b| := by
  let S := {t : ℝ≥0 | t ≤ T ∧ b / 2 < |drop f t|}
  have hS : S.Finite := by
    simpa [S, BGW.Skorokhod.jumpSize, drop, abs_sub_comm] using
      BGW.Skorokhod.finite_setOf_jump_gt_cadlag hf (half_pos hb) T
  have hgap (s : Finset ℝ≥0) (hs : ∀ t ∈ s, t ≤ T) :
      ∃ δ > 0, δ ≤ b / 2 ∧ ∀ t ∈ s, δ ≤ |drop f t - b| := by
    induction s using Finset.induction_on with
    | empty => exact ⟨b / 2, half_pos hb, le_rfl, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨δ, hp, hδ, hrest⟩ := ih (fun t ht => hs t (Finset.mem_insert_of_mem ht))
      have hapos : 0 < |drop f a - b| :=
        abs_pos.mpr (sub_ne_zero.mpr (havoid a (hs a (Finset.mem_insert_self _ _))))
      refine ⟨min δ |drop f a - b|, lt_min hp hapos, (min_le_left _ _).trans hδ, ?_⟩
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hrest t ht)
  obtain ⟨δ, hδ, hsmall, ht⟩ := hgap hS.toFinset (fun t ht => (hS.mem_toFinset.mp ht).1)
  refine ⟨δ, hδ, fun t htT => ?_⟩
  by_cases hs : t ∈ S
  · exact ht t (hS.mem_toFinset.mpr hs)
  · have H : drop f t ≤ b / 2 :=
      (le_abs_self _).trans (le_of_not_gt fun h => hs ⟨htT, h⟩)
    exact hsmall.trans (by rw [abs_of_nonpos (by linarith)]; linarith)

/-- A single alignment matches the full set of above-cutoff drops on
a compact live interval. The threshold may vary with the discrete
perimeter, and no extra large drop can appear between matched drops. -/
theorem eventually_aligned_drop_above_iff
    {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ} (hf : ∀ n, IsCadlag (f n)) (hg : IsCadlag g)
    {c : ℕ → ℝ≥0 ≃o ℝ≥0} {T : ℝ≥0}
    (hpath : TendstoUniformlyOn (fun n t => f n (c n t)) g atTop (Iic T))
    {b : ℝ} (hb : 0 < b) (havoid : ∀ t ≤ T, drop g t ≠ b)
    {b' : ℕ → ℝ} (hb' : Tendsto b' atTop (𝓝 b)) :
    ∀ᶠ n in atTop, ∀ t ≤ T, b' n < drop (f n) (c n t) ↔ b < drop g t := by
  obtain ⟨δ, hδ, hgap⟩ := exists_gap_from_drop_on_compact hg hb havoid
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hpath (δ / 4) (by positivity),
    Metric.tendsto_nhds.mp hb' (δ / 4) (by positivity)] with n hn hbₙ t ht
  have H := K11RankedJumps.aligned_drop_dist_le (hf n) hg (c n) ht
    (ε := δ / 4) (fun u hu => by rw [dist_comm]; exact (hn u hu).le)
  rw [Real.dist_eq, abs_lt] at hbₙ
  have H' := abs_le.mp H
  have hd := hgap t ht
  rcases lt_or_gt_of_ne (havoid t ht) with hl | hh
  · rw [abs_of_neg (sub_neg.mpr hl)] at hd
    exact iff_of_false (by linarith) hl.not_gt
  · rw [abs_of_pos (sub_pos.mpr hh)] at hd
    exact iff_of_true (by linarith) hh

/-- In the same alignment, the split survives in both branches exactly
when the drop and the continuing value both exceed the cutoff. The
continuing value needs separation only at the finitely many large drops. -/
theorem eventually_aligned_retained_split_iff
    {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ} (hf : ∀ n, IsCadlag (f n)) (hg : IsCadlag g)
    {c : ℕ → ℝ≥0 ≃o ℝ≥0} {T : ℝ≥0}
    (hpath : TendstoUniformlyOn (fun n t => f n (c n t)) g atTop (Iic T))
    {b : ℝ} (hb : 0 < b) (havoid : ∀ t ≤ T, drop g t ≠ b)
    (hvalue : ∀ t ≤ T, b < drop g t → g t ≠ b)
    {bDrop bValue : ℕ → ℝ} (hDrop : Tendsto bDrop atTop (𝓝 b))
    (hValue : Tendsto bValue atTop (𝓝 b)) :
    ∀ᶠ n in atTop, ∀ t ≤ T,
      (bDrop n < drop (f n) (c n t) ∧ bValue n < f n (c n t)) ↔
        (b < drop g t ∧ b < g t) := by
  have hfinite : {t : ℝ≥0 | t ≤ T ∧ b < drop g t}.Finite := by
    apply (BGW.Skorokhod.finite_setOf_jump_gt_cadlag hg hb T).subset
    intro t ht
    exact ⟨ht.1, ht.2.trans_le (by
      rw [BGW.Skorokhod.jumpSize, drop, abs_sub_comm]
      exact le_abs_self _)⟩
  have hsingle (t : ℝ≥0) (ht : t ≤ T) (hdrop : b < drop g t) :
      ∀ᶠ n in atTop, bValue n < f n (c n t) ↔ b < g t := by
    have hv := hpath.tendsto_at ht
    rcases lt_or_gt_of_ne (hvalue t ht hdrop) with hlt | hgt
    · filter_upwards [hv.eventually_lt hValue hlt] with n hn
      exact iff_of_false hn.not_gt hlt.not_gt
    · filter_upwards [hValue.eventually_lt hv hgt] with n hn
      exact iff_of_true hn hgt
  have hvalues : ∀ᶠ n in atTop, ∀ t ∈ hfinite.toFinset, bValue n < f n (c n t) ↔ b < g t := by
    rw [Filter.eventually_all_finset]
    intro t ht
    obtain ⟨htT, hd⟩ := hfinite.mem_toFinset.mp ht
    exact hsingle t htT hd
  filter_upwards [eventually_aligned_drop_above_iff hf hg hpath hb havoid hDrop, hvalues]
    with n hn hv t ht
  rw [hn t ht]
  exact and_congr_right (fun hd => hv t (hfinite.mem_toFinset.mpr ⟨ht, hd⟩))

end GrowthFragmentationMartingales.T68R
