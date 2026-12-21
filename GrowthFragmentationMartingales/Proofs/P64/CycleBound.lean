/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P64.CycleLimit
public import GrowthFragmentationMartingales.Proofs.P64.StepGeometry

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.P64

private theorem eq_of_mem_of_length_le_one {α : Type*} {l : List α} (hl : l.length ≤ 1)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) : a = b := by
  cases l with
  | nil => simp at ha
  | cons x l =>
    cases l with
    | nil =>
      rw [List.mem_singleton] at ha hb
      exact ha.trans hb.symm
    | cons y l => simp at hl

private theorem short_hole_or_short_hole {u : BMap} {e : WithHoles u.toRootedMap}
    (h : Frontier e) {B : ℕ}
    (hfilter : (e.holes.filter (fun c => decide (B < c.length))).length ≤ 1)
    {i j : Fin e.holes.length} (hij : i ≠ j) :
    e.holes[i].length ≤ B ∨ e.holes[j].length ≤ B := by
  by_contra! hlen
  have hi : e.holes[i] ∈ e.holes.filter (fun c => decide (B < c.length)) :=
    List.mem_filter.mpr ⟨List.getElem_mem i.isLt, decide_eq_true hlen.1⟩
  have hj : e.holes[j] ∈ e.holes.filter (fun c => decide (B < c.length)) :=
    List.mem_filter.mpr ⟨List.getElem_mem j.isLt, decide_eq_true hlen.2⟩
  have he := eq_of_mem_of_length_le_one hfilter hi hj
  have hpair := List.pairwise_iff_getElem.mp (Frontier.holes_disjoint h)
  have hnonempty := h.valid.nonempty _ (List.getElem_mem i.isLt)
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hnonempty
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact (List.disjoint_left.mp (hpair i.val j.val i.isLt j.isLt hlt)) hd (he ▸ hd)
  · exact (List.disjoint_left.mp (hpair j.val i.val j.isLt i.isLt hgt)) (he ▸ hd) hd

private theorem fDown_nonneg {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (k : ℕ) : 0 ≤ fDown q γ k := by
  have hγ := hq.2.2.1
  unfold fDown hDown
  positivity

private theorem cycleErrorBound_le {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (k : ℕ) (u : BMap) (b₀ k₀ : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (hb : internalVertices (A.explore u k) ≤ b₀) (hk : (A.explore u k).holes.length ≤ k₀)
    (h : ∀ i j : Fin (A.explore u k).holes.length, i ≠ j →
      fDown q γ ((A.explore u k).holes[i].length / 2) ≤ D ∨
      fDown q γ ((A.explore u k).holes[j].length / 2) ≤ D) :
    cycleErrorBound A q γ k u ≤ (2 * (b₀ : ℝ) + 1 + 2 * D * (k₀ : ℝ)) * A.areaMart q γ k u := by
  let e := A.explore u k
  let d (i : Fin e.holes.length) := fDown q γ (e.holes[i].length / 2)
  let b := (internalVertices e : ℝ)
  let U := A.areaMart q γ k u
  have hnb : 0 ≤ b := Nat.cast_nonneg _
  have hnU : 0 ≤ U := areaMart_nonneg A hq k u
  have hd (i : Fin e.holes.length) : 0 ≤ d i := fDown_nonneg hq _
  have hsum : (∑ i, d i) ≤ U := by
    dsimp only [U]
    rw [areaMart_eq_fin_sum]
    change (∑ i, d i) ≤ b + ∑ i, d i
    linarith
  have hb' : b ≤ (b₀ : ℝ) := Nat.cast_le.mpr hb
  have hk' : (Fintype.card (Fin e.holes.length) : ℝ) ≤ k₀ := by
    rw [Fintype.card_fin]
    exact_mod_cast hk
  have hcross := sum_cross_means_le d hD hd h
  have hcross' : (∑ j, d j * ∑ i ∈ Finset.univ.erase j, d i) ≤
      (2 * D * (k₀ : ℝ)) * U := by
    apply hcross.trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left hk' (by positivity)) hsum
      (Finset.sum_nonneg fun i _ => hd i) (by positivity)
  have hrest := mul_le_mul (show b + 1 ≤ (b₀ : ℝ) + 1 by linarith) hsum
    (Finset.sum_nonneg fun i _ => hd i) (by positivity : 0 ≤ (b₀ : ℝ) + 1)
  have hbU := mul_le_mul_of_nonneg_right hb' hnU
  change b * U + (∑ j, d j * (b + 1 + ∑ i ∈ Finset.univ.erase j, d i)) ≤
    (2 * (b₀ : ℝ) + 1 + 2 * D * (k₀ : ℝ)) * U
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  nlinarith only [hbU, hrest, hcross']

/-- On an explored-state event, the next-step transform error is bounded by
a constant from the reference state times the next-step area prediction. -/
theorem cycleErrorBound_succ_le_on_explore {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (n : ℕ) (m : BMap) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : BMap) [Finite u.Dart],
      (A.explore m n).Same (A.explore u n) →
      cycleErrorBound A q γ (n + 1) u ≤ C * A.areaMart q γ (n + 1) u := by
  classical
  let e := A.explore m n
  let B := e.holes.toFinset.sup List.length
  let D := ∑ k ∈ Finset.range (B + 1), fDown q γ k
  let b₀ := internalVertices e + 2
  let k₀ := e.holes.length + 1
  have hD : 0 ≤ D := Finset.sum_nonneg fun k _ => fDown_nonneg hq k
  refine ⟨2 * (b₀ : ℝ) + 1 + 2 * D * (k₀ : ℝ), by positivity, ?_⟩
  intro u hu hs
  have hp := same_perimeters hs
  have hB (l : List u.Dart) (hl : l ∈ (A.explore u n).holes) : l.length ≤ B := by
    have hm : l.length ∈ (A.explore u n).holes.map List.length := List.mem_map_of_mem hl
    rw [← hp] at hm
    obtain ⟨a, ha, heq⟩ := List.mem_map.mp hm
    rw [← heq]
    exact Finset.le_sup (f := List.length) (List.mem_toFinset.mpr ha)
  obtain ⟨hb, hk, hfilter⟩ := explore_succ_profile_bounds A u n B hB
  have hv : internalVertices e = internalVertices (A.explore u n) := by
    obtain ⟨f, hf⟩ := hs
    exact internalVertices_eq_of_isIso hf
      (valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m n))
  have hk' : (A.explore u (n + 1)).holes.length ≤ k₀ :=
    hk.trans_eq (congrArg (· + 1) (same_hole_count hs).symm)
  have hb' : internalVertices (A.explore u (n + 1)) ≤ b₀ :=
    hb.trans_eq (congrArg (· + 2) hv.symm)
  apply cycleErrorBound_le hq A (n + 1) u b₀ k₀ hD hb' hk'
  have hu' := frontier_of_reachable (perimeter_pos u) (explore_reachable A u (n + 1))
  have hsmall (l : List u.Dart) (hl : l.length ≤ B) : fDown q γ (l.length / 2) ≤ D := by
    apply Finset.single_le_sum (f := fDown q γ) (fun k _ => fDown_nonneg hq k)
    exact Finset.mem_range.mpr (by omega)
  intro i j hij
  exact (short_hole_or_short_hole hu' hfilter hij).imp (hsmall _) (hsmall _)

end GrowthFragmentationMartingales.P64
