/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.LocalLayers

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.T68R

open T68

private theorem eq_explore_of_next_none (A : EdgePeelingAlgorithm) {m : BMap} {i j : ℕ}
    (hi : A.next m (A.explore m i) = none) (hij : i ≤ j) :
    A.explore m j = A.explore m i := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j _ ih => rw [EdgePeelingAlgorithm.explore, ih, hi]

private theorem exists_explore_halt (A : EdgePeelingAlgorithm) (m : BMap) [Finite m.Dart] :
    ∃ i, A.next m (A.explore m i) = none := by
  by_contra! h
  let k := Nat.card m.Dart + 1
  have he := gluedDartCount_explore_eq A m (n := k) (fun i _ => h i)
  have hc : gluedDartCount (A.explore m k) ≤ Nat.card m.Dart := by
    rw [gluedDartCount_eq_ncard (frontier_of_reachable (perimeter_pos m) (explore_reachable A m k))]
    exact Set.ncard_le_card _
  change gluedDartCount (A.explore m k) = 2 * (Nat.card m.Dart + 1) at he
  omega

private theorem exists_resumeAt_empty (A : EdgePeelingAlgorithm) (m : BMap) [Finite m.Dart]
    {k : ℕ} (hk : ∀ i < k, A.next m (A.explore m i) ≠ none) :
    ∃ j, ((resumeAt A k).explore m (k + j)).holes = [] := by
  let B := resumeAt A k
  obtain ⟨i, hi⟩ := exists_explore_halt B m
  let j := i - k
  have hn : i ≤ k + j := by dsimp [j]; omega
  have he := eq_explore_of_next_none B hi hn
  have hnone : B.next m (B.explore m (k + j)) = none := by rwa [he]
  have H := resumeAt_next_after A m hk (Nat.le_add_right k j)
  refine ⟨j, by_contra fun h => ?_⟩
  exact layerAlgorithm_exhaustive m _ (explore_reachable B m _) h (H.symm ▸ hnone)

private theorem next_low_of_not_reached (A : EdgePeelingAlgorithm) (m : BMap) [Finite m.Dart]
    {k : ℕ} (hk : ∀ i < k, A.next m (A.explore m i) ≠ none)
    (hpath : ∀ a ∈ (A.explore m k).sides,
      ExploredPath (A.explore m k) (faceHeight m.toRootedMap (m.leftFace a)) a)
    {r j : ℕ} (h : ¬ ∀ c ∈ ((resumeAt A k).explore m (k + j)).holes, ∀ e ∈ c,
      r ≤ faceHeight m.toRootedMap (m.leftFace (m.edge e))) :
    ∃ d, (resumeAt A k).next m ((resumeAt A k).explore m (k + j)) = some d ∧
      faceHeight m.toRootedMap (m.leftFace (m.edge d)) < r := by
  let B := resumeAt A k
  let e := B.explore m (k + j)
  push Not at h
  obtain ⟨c, hc, a, ha, hlow⟩ := h
  let F := frontier_of_reachable (perimeter_pos m) (explore_reachable B m (k + j))
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp
    (layerAlgorithm_exhaustive m e (explore_reachable B m _) (List.ne_nil_of_mem hc))
  have he := resumeAt_next_after A m hk (Nat.le_add_right k j)
  have hd' : B.next m e = some d := he.trans hd
  obtain ⟨b, hb, hdb⟩ := B.mem_hole m e d hd'
  have H := layerAlgorithm_min hd c hc a ha
  have hw := resumeAt_exploredPath A m hk hpath j
  rw [exploredHeight_eq (hw _ (F.valid.right_side b hb d hdb)),
    exploredHeight_eq (hw _ (F.valid.right_side c hc a ha))] at H
  exact ⟨d, hd', (WithTop.coe_le_coe.mp H).trans_lt hlow⟩

/-- At the first height crossing after resuming, all the ball faces have
been revealed. New faces are within the ball, and every newly glued edge
has a side of height strictly below the radius. -/
theorem exists_resumeAt_level (A : EdgePeelingAlgorithm) (m : BMap) [Finite m.Dart]
    {k : ℕ} (hk : ∀ i < k, A.next m (A.explore m i) ≠ none)
    (hpath : ∀ a ∈ (A.explore m k).sides,
      ExploredPath (A.explore m k) (faceHeight m.toRootedMap (m.leftFace a)) a) (r : ℕ) :
    ∃ j, let J := (resumeAt A k).explore m (k + j)
         let H := A.explore m k
         let F := {f | faceHeight m.toRootedMap f ≤ r}
         F ⊆ J.faces ∧ J.faces ⊆ H.faces ∪ F ∧
           (∀ d, IsGlued J d → IsGlued H d ∨
             faceHeight m.toRootedMap (m.leftFace d) < r ∨
             faceHeight m.toRootedMap (m.leftFace (m.edge d)) < r) ∧
           ∀ c ∈ J.holes, ∀ d ∈ c, r ≤ faceHeight m.toRootedMap (m.leftFace (m.edge d)) := by
  let B := resumeAt A k
  let H := A.explore m k
  let F := {f | faceHeight m.toRootedMap f ≤ r}
  let P (j : ℕ) := ∀ c ∈ (B.explore m (k + j)).holes, ∀ d ∈ c,
    r ≤ faceHeight m.toRootedMap (m.leftFace (m.edge d))
  obtain ⟨j₀, h₀⟩ := exists_resumeAt_empty A m hk
  have hex : ∃ j, P j := ⟨j₀, by simp [P, B, h₀]⟩
  have hs := Nat.find_spec hex
  have H' : ∀ j, (∀ i < j, ¬ P i) →
      (B.explore m (k + j)).faces ⊆ H.faces ∪ F ∧
        ∀ d, IsGlued (B.explore m (k + j)) d → IsGlued H d ∨
          faceHeight m.toRootedMap (m.leftFace d) < r ∨
          faceHeight m.toRootedMap (m.leftFace (m.edge d)) < r := by
    intro j hj
    induction j with
    | zero =>
      change (B.explore m k).faces ⊆ H.faces ∪ F ∧ _
      have he : B.explore m k = H := resumeAt_explore_prefix A m le_rfl
      simp only [Nat.add_zero, he]
      exact ⟨subset_union_left, fun _ hg => Or.inl hg⟩
    | succ j ih =>
      have H' := ih (fun i hi => hj i (hi.trans (Nat.lt_succ_self _)))
      obtain ⟨d, hd, hlow⟩ := next_low_of_not_reached A m hk hpath (hj j (Nat.lt_succ_self _))
      let J := B.explore m (k + j)
      have hE : B.explore m (k + (j + 1)) = edgePeel J d := by
        rw [show k + (j + 1) = (k + j) + 1 by omega, EdgePeelingAlgorithm.explore,
          show B.next m (B.explore m (k + j)) = some d from hd]
      obtain ⟨c, hc, hdc⟩ := B.mem_hole m J d hd
      let V := frontier_of_reachable (perimeter_pos m) (explore_reachable B m (k + j))
      rw [hE]
      refine ⟨Set.insert_subset (Or.inr ((faceHeight_edge_le _ d).trans (by omega))) H'.1, ?_⟩
      intro a ha
      rcases InfBoltzmann.glued_after_peel_cases V hc hdc ha with rfl | rfl | hg
      · exact Or.inr (Or.inr hlow)
      · exact Or.inr (Or.inl hlow)
      · exact H'.2 _ hg
  obtain ⟨hf, hg⟩ := H' _ (fun i hi => Nat.find_min hex hi)
  exact ⟨Nat.find hex, faces_subset_of_frontier_height
    (valid_of_edgeReachable (perimeter_pos m) (explore_reachable B m _)) hs, hf, hg, hs⟩

end GrowthFragmentationMartingales.T68R
