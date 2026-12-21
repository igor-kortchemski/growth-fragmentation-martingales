/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.TaggedStoppedMesh

public section

open Set Filter PlanarMapsGrowthFragmentations
open scoped NNReal Topology

namespace GrowthFragmentationMartingales.T68W

@[expose] noncomputable def taggedSuffixAlignment (c : ℝ≥0 ≃o ℝ≥0) (s : ℝ≥0) : ℝ≥0 ≃o ℝ≥0 := by
  let f (t : ℝ≥0) := c (s+t) - c s
  have he (t : ℝ≥0) : c s + f t = c (s+t) :=
    add_tsub_cancel_of_le (c.monotone le_self_add)
  have hm : StrictMono f := by
    intro x y hxy
    apply lt_of_add_lt_add_left (a := c s)
    rw [he,he]
    exact c.strictMono (add_lt_add_right hxy s)
  apply hm.orderIsoOfSurjective
  intro t
  let x := c.symm (c s+t)
  have hx : s ≤ x := (c.le_iff_le).mp (by simp [x])
  refine ⟨x-s,?_⟩
  have hxs : s + (x-s) = x := add_tsub_cancel_of_le hx
  apply add_left_cancel (a := c s)
  rw [he,hxs]
  simp [x]

theorem taggedSuffixAlignment_eq (c : ℝ≥0 ≃o ℝ≥0) (s t : ℝ≥0) :
    c s + taggedSuffixAlignment c s t = c (s+t) := by
  change c s + (c (s+t) - c s) = _
  exact add_tsub_cancel_of_le (c.monotone le_self_add)

/-- Every successive tagged suffix uses the original alignment,
translated so that the matched split is its new origin. This keeps the
post-split value at age zero and applies even when the split is a jump. -/
theorem j1Tendsto_tagged_suffix_of_alignment {E : Type*} [PseudoMetricSpace E]
    {f : ℕ → ℝ≥0 → E} {g : ℝ≥0 → E} {c : ℕ → ℝ≥0 ≃o ℝ≥0}
    (hc : TendstoUniformly (fun n t => c n t) id atTop)
    (hfg : ∀ T, TendstoUniformlyOn (fun n t => f n (c n t)) g atTop (Iic T))
    (s : ℝ≥0) :
    let d n := taggedSuffixAlignment (c n) s
    TendstoUniformly (fun n t => d n t) id atTop ∧
    (∀ T, TendstoUniformlyOn (fun n t => f n (c n s + d n t)) (fun t => g (s+t)) atTop (Iic T)) ∧
    (∀ n b, d n b = c n (s+b) - c n s) := by
  intro d
  refine ⟨?_,fun T => ?_,fun _ _ => rfl⟩
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hc (ε/3) (by positivity)] with n hn t
    have H := congrArg (fun x : ℝ≥0 => (x : ℝ)) (taggedSuffixAlignment_eq (c n) s t)
    simp only [NNReal.coe_add] at H
    change (↑(c n s) : ℝ) + ↑(d n t) = ↑(c n (s+t)) at H
    have hs := hn s
    have ht := hn (s+t)
    rw [id_eq,NNReal.dist_eq] at hs ht ⊢
    have he : (t : ℝ) - d n t = ((s+t : ℝ≥0) : ℝ) - c n (s+t) - ((s : ℝ) - c n s) := by
      push_cast
      linarith
    rw [he]
    exact (abs_sub _ _).trans_lt (by linarith)
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hfg (s+T)) ε hε] with n hn t ht
    rw [taggedSuffixAlignment_eq]
    exact hn _ (show s + t ≤ s + T from add_le_add_right ht s)

/-- The segment from one matched tagged split to the next converges on
the same translated clock, with the next split opening a new segment. -/
theorem j1Tendsto_tagged_segment_of_alignment
    {f : ℕ → ℝ≥0 → ℝ} {g : Path} {c : ℕ → ℝ≥0 ≃o ℝ≥0}
    (hc : TendstoUniformly (fun n t => c n t) id atTop)
    (hfg : ∀ T, TendstoUniformlyOn (fun n t => f n (c n t)) g atTop (Iic T))
    (s b : ℝ≥0) :
    J1Tendsto
      (fun n t => if c n s + t < c n (s+b) then f n (c n s+t) else 0)
      (fun t => if t < b then g (s+t) else 0) := by
  obtain ⟨hd,hpath,_⟩ := j1Tendsto_tagged_suffix_of_alignment hc hfg s
  refine ⟨fun n => taggedSuffixAlignment (c n) s,hd,fun T => ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hpath T) ε hε] with n hn t ht
  have he : c n s + taggedSuffixAlignment (c n) s t < c n (s+b) ↔ t < b := by
    rw [taggedSuffixAlignment_eq,(c n).lt_iff_lt,add_lt_add_iff_left]
  by_cases h : t < b
  · rw [ite_eq_left h,ite_eq_left (he.mpr h)]
    exact hn t ht
  · rw [ite_eq_right h,ite_eq_right (fun h' => h (he.mp h')),dist_self]
    exact hε

/-- All tagged coordinates of a finite retained spine converge jointly
when their finite intervals are matched on the common height clock. -/
theorem j1Tendsto_tagged_segments_joint {I : Type*} [Fintype I]
    {f : ℕ → ℝ≥0 → ℝ} {g : Path} {c : ℕ → ℝ≥0 ≃o ℝ≥0}
    (hc : TendstoUniformly (fun n t => c n t) id atTop)
    (hfg : ∀ T, TendstoUniformlyOn (fun n t => f n (c n t)) g atTop (Iic T))
    {l r : I → ℝ≥0} {L R : ℕ → I → ℝ≥0}
    (hends : ∀ᶠ n in atTop, ∀ i, L n i = c n (l i) ∧ R n i = c n (r i)) :
    J1Tendsto (fun n t i => if t ∈ Ico (L n i) (R n i) then f n t else 0)
      (fun t i => if t ∈ Ico (l i) (r i) then g t else 0) := by
  refine ⟨c,hc,fun T => ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hfg T) ε hε,hends] with n hn he t ht
  apply (dist_pi_lt_iff hε).mpr
  intro i
  have H : c n t ∈ Ico (L n i) (R n i) ↔ t ∈ Ico (l i) (r i) := by
    rw [(he i).1,(he i).2,mem_Ico,mem_Ico,(c n).le_iff_le,(c n).lt_iff_lt]
  by_cases h : t ∈ Ico (l i) (r i)
  · simpa only [ite_eq_left h,ite_eq_left (H.mpr h)] using hn t ht
  · simp only [ite_eq_right h,ite_eq_right (fun hh => h (H.mp hh)),dist_self]
    exact hε


end GrowthFragmentationMartingales.T68W
