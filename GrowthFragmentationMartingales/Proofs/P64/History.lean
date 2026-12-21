/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.HistoryLocality
public import GrowthFragmentationMartingales.Proofs.P63.BallTransfer

public section

open MeasureTheory Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped NNReal

namespace GrowthFragmentationMartingales.P64

/-- Agreement at the final state of a finite reference history implies agreement
at each earlier step, even for an infinite completion. -/
theorem explore_same_of_le (A : EdgePeelingAlgorithm) {m u : BMap} [Finite m.Dart]
    {i n : ℕ} (hi : i ≤ n) (hn : (A.explore m n).Same (A.explore u n)) :
    (A.explore m i).Same (A.explore u i) := by
  obtain ⟨f, hf⟩ := hn
  have he := P63.sideEmbedding_of_isIso hf
  have hp := P63.perimeter_pos m
  have hfaces : Monotone fun k => (A.explore m k).faces := by
    apply monotone_nat_of_le_succ
    intro k
    rw [EdgePeelingAlgorithm.explore]
    split
    · exact fun _ hx => Or.inr hx
    · exact le_rfl
  rw [P63.replay_image A hp he i hi]
  exact ⟨f, he.image_iso (hfaces hi) (P63.explore_isGlued_mono hp A hi)
    (P63.frontier_of_reachable hp (P63.explore_reachable A m i))⟩

/-- The state event of a finite reference exploration is a filtration event. -/
theorem measurableSet_filtration_explore (A : EdgePeelingAlgorithm) (m : BMap) [Finite m.Dart]
    (n : ℕ) : MeasurableSet[A.filtration n] {u | (A.explore m n).Same (A.explore u n)} := by
  obtain ⟨r, hr⟩ := P63.exploreEvent_ball_invariant A m n
  refine ⟨P63.measurableSet_of_ball_invariant r hr, ?_⟩
  intro u v huv
  have hv (w : BMap) := P63.valid_of_edgeReachable (P63.perimeter_pos w)
    (P63.explore_reachable A w n)
  have he := huv n le_rfl
  exact ⟨fun h => same_trans (hv m) h he,
    fun h => same_trans (hv m) h (same_symm (hv u) (hv v) he)⟩

/-- Filtration membership is constant on each finite-reference exploration event. -/
theorem mem_filtration_iff_of_explore_same (A : EdgePeelingAlgorithm)
    {m u : BMap} [Finite m.Dart] {n : ℕ}
    (hn : (A.explore m n).Same (A.explore u n)) {S : Set BMap}
    (hS : MeasurableSet[A.filtration n] S) : m ∈ S ↔ u ∈ S :=
  hS.2 m u fun _ hi => explore_same_of_le A hi hn

/-- The cycle value depends only on the lengths of the ordered hole boundaries. -/
theorem cycleMart_eq_of_same (A : EdgePeelingAlgorithm) (q : ℕ → ℝ≥0) (γ : ℝ)
    {m u : BMap} {n : ℕ} (h : (A.explore m n).Same (A.explore u n)) :
    A.cycleMart q γ n m = A.cycleMart q γ n u := by
  have he := congrArg (fun l : List ℕ => l.map (fun k => fUp q γ (k / 2))) (same_perimeters h)
  simpa only [EdgePeelingAlgorithm.cycleMart, List.map_map, Function.comp_def] using
    congrArg List.sum he

end GrowthFragmentationMartingales.P64
