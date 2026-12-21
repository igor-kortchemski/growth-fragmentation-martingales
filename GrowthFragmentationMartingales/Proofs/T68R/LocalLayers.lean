/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.Resume

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.T68R

open T68

/-- A dual edge entering a hole from outside that hole crosses one of its
boundary darts, oriented toward the inside face. -/
theorem mem_hole_of_cross_into_inside {m : BMap} [Finite m.Dart]
    {e : WithHoles m.toRootedMap} (F : Frontier e) {c : List m.Dart} (hc : c ∈ e.holes)
    {d : m.Dart} (hd : m.leftFace d ∈ m.toRootedMap.inside c)
    (he : m.leftFace (m.edge d) ∉ m.toRootedMap.inside c) : d ∈ c := by
  by_contra hn
  have H := F.chainFlow_inside hc d
  rw [indQ_of hd, indQ_of_not he, sub_zero, chainFlow, ite_eq_right hn] at H
  split at H <;> norm_num at H

/-- The minimum outside height on one hole bounds the heights of all its
interior faces. This uses only that hole and allows other holes to be frozen
at smaller heights. -/
theorem inside_height_gt_boundary_lower_bound {m : BMap} [Finite m.Dart]
    {e : WithHoles m.toRootedMap} (F : Frontier e) {c : List m.Dart} (hc : c ∈ e.holes)
    {r : ℕ} (hr : ∀ a ∈ c, r ≤ faceHeight m.toRootedMap (m.leftFace (m.edge a)))
    {f : m.Face} (hf : f ∈ m.toRootedMap.inside c) : r < faceHeight m.toRootedMap f := by
  have rootOutside : m.externalFace ∉ m.toRootedMap.inside c :=
    fun h => Set.disjoint_left.mp (F.inside_disjoint_faces hc) F.valid.external h
  have walk {u v : m.Face} (P : (dualGraph m.toRootedMap).Walk u v)
      (hu : u = m.externalFace) (hv : v ∈ m.toRootedMap.inside c) : r < P.length := by
    induction P using SimpleGraph.Walk.concatRec with
    | Hnil => exact (rootOutside (hu ▸ hv)).elim
    | @Hconcat a b v P adj ih =>
      rw [SimpleGraph.Walk.length_concat]
      by_cases ha : b ∈ m.toRootedMap.inside c
      · exact (ih hu ha).trans_le (Nat.le_succ _)
      · obtain ⟨d, hda, hdb⟩ :
            ∃ d : m.Dart, m.leftFace (m.edge d) = b ∧ m.leftFace d = v := by
          rcases ((SimpleGraph.fromRel_adj _ _ _).mp adj).2 with ⟨d, h₁, h₂⟩ | ⟨d, h₁, h₂⟩
          · exact ⟨m.edge d, by simpa only [m.edge_edge] using h₁, h₂⟩
          · exact ⟨d, h₂, h₁⟩
        have hd := mem_hole_of_cross_into_inside F hc (d := d)
          (show m.leftFace d ∈ m.toRootedMap.inside c by rwa [hdb])
          (show m.leftFace (m.edge d) ∉ m.toRootedMap.inside c by rwa [hda])
        have hdist : faceHeight m.toRootedMap b ≤ P.length := by
          rw [faceHeight, ← hu]
          exact SimpleGraph.dist_le P
        exact Nat.lt_succ_of_le ((hda ▸ hr d hd).trans hdist)
  obtain ⟨P, hP⟩ := (dualGraph_reachable _ f).exists_walk_length_eq_dist
  change r < (dualGraph m.toRootedMap).dist m.externalFace f
  rw [← hP]
  exact walk P rfl hf

/-- Peeling a minimum-height side of its own hole gives the next height
upon discovery, even if a different hole has previously been frozen. -/
theorem faceHeight_discovery_of_hole_min {m : BMap} [Finite m.Dart]
    {e : WithHoles m.toRootedMap} (F : Frontier e) {c : List m.Dart} (hc : c ∈ e.holes)
    {d : m.Dart} (hd : d ∈ c) (hnew : m.leftFace d ∉ e.faces)
    (hmin : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge d)) ≤
      faceHeight m.toRootedMap (m.leftFace (m.edge a))) :
    faceHeight m.toRootedMap (m.leftFace d) = faceHeight m.toRootedMap (m.leftFace (m.edge d)) + 1 := by
  have hno : m.edge d ∉ c := fun h => hnew (by
    have H := F.valid.right_side c hc _ h
    change m.leftFace (m.edge (m.edge d)) ∈ e.faces at H
    rwa [m.edge_edge] at H)
  exact le_antisymm (faceHeight_edge_le _ d) (Nat.succ_le_of_lt
    (inside_height_gt_boundary_lower_bound F hc hmin ⟨d, hd, hno, .refl⟩))

private theorem exploredPath_step_of_hole_min {m : BMap} [Finite m.Dart]
    {e : WithHoles m.toRootedMap} (F : Frontier e)
    (hpath : ∀ a ∈ e.sides, ExploredPath e (faceHeight m.toRootedMap (m.leftFace a)) a)
    {c : List m.Dart} (hc : c ∈ e.holes) {d : m.Dart} (hd : d ∈ c)
    (hmin : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge d)) ≤
      faceHeight m.toRootedMap (m.leftFace (m.edge a))) :
    ∀ a ∈ (edgePeel e d).sides,
      ExploredPath (edgePeel e d) (faceHeight m.toRootedMap (m.leftFace a)) a := by
  intro a ha
  by_cases hold : a ∈ e.sides
  · exact (hpath a hold).peel F d
  · have hface : m.leftFace a = m.leftFace d := (Set.mem_insert_iff.mp ha).resolve_right hold
    have hnew : m.leftFace d ∉ e.faces := fun h => hold (show m.leftFace a ∈ e.faces by rwa [hface])
    rw [hface, faceHeight_discovery_of_hole_min F hc hd hnew hmin]
    have H := (hpath _ (F.valid.right_side c hc d hd)).peel F d
    have hc' := (F.peeled_glued ⟨c, hc, hd⟩).2.2
    exact (H.cross hc').rotate (by rwa [m.edge_edge])

/-- The selected-dart minimum within its hole suffices to propagate
ambient-height witnesses through the cutoff exploration. -/
theorem cutoff_exploredPath_of_hole_min (m : BMap) [Finite m.Dart] (cutoff : ℕ)
    (hmin : ∀ {e : WithHoles m.toRootedMap} {d : m.Dart},
      (cutoffLayerAlgorithm cutoff).next m e = some d →
      ∀ c ∈ e.holes, d ∈ c → ∀ a ∈ c, exploredHeight e (m.edge d) ≤ exploredHeight e (m.edge a))
    (n : ℕ) :
    ∀ a ∈ ((cutoffLayerAlgorithm cutoff).explore m n).sides,
      ExploredPath ((cutoffLayerAlgorithm cutoff).explore m n)
        (faceHeight m.toRootedMap (m.leftFace a)) a := by
  let A := cutoffLayerAlgorithm cutoff
  change ∀ a ∈ (A.explore m n).sides, ExploredPath (A.explore m n) _ a
  induction n with
  | zero =>
    intro a ha
    change m.leftFace a = m.externalFace at ha
    rw [ha, faceHeight, SimpleGraph.dist_self]
    exact (ExploredPath.root (e := WithHoles.start m.toRootedMap)).rotate ha
  | succ n ih =>
    let e := A.explore m n
    let F := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
    cases hd : A.next m e with
    | none =>
      rw [EdgePeelingAlgorithm.explore, show A.next m (A.explore m n) = none from hd]
      exact ih
    | some d =>
      obtain ⟨c, hc, hdc⟩ := A.mem_hole m e d hd
      rw [EdgePeelingAlgorithm.explore, show A.next m (A.explore m n) = some d from hd]
      refine exploredPath_step_of_hole_min F ih hc hdc fun a ha => ?_
      have h := hmin hd c hc hdc a ha
      rw [exploredHeight_eq (ih _ (F.valid.right_side c hc d hdc)),
        exploredHeight_eq (ih _ (F.valid.right_side c hc a ha))] at h
      exact WithTop.coe_le_coe.mp h

/-- Once a stopped state has ambient-height witnesses, by-layer
continuation preserves those witnesses. -/
theorem resumeAt_exploredPath (A : EdgePeelingAlgorithm) (m : BMap) [Finite m.Dart]
    {k : ℕ} (hk : ∀ i < k, A.next m (A.explore m i) ≠ none)
    (hpath : ∀ a ∈ (A.explore m k).sides,
      ExploredPath (A.explore m k) (faceHeight m.toRootedMap (m.leftFace a)) a) (j : ℕ) :
    ∀ a ∈ ((resumeAt A k).explore m (k + j)).sides,
      ExploredPath ((resumeAt A k).explore m (k + j))
        (faceHeight m.toRootedMap (m.leftFace a)) a := by
  let B := resumeAt A k
  change ∀ a ∈ (B.explore m (k + j)).sides, ExploredPath (B.explore m (k + j)) _ a
  induction j with
  | zero =>
    change ∀ a ∈ ((resumeAt A k).explore m (k + 0)).sides,
      ExploredPath ((resumeAt A k).explore m (k + 0)) _ a
    simpa only [Nat.add_zero, resumeAt_explore_prefix A m le_rfl] using hpath
  | succ j ih =>
    let e := B.explore m (k + j)
    let F := frontier_of_reachable (perimeter_pos m) (explore_reachable B m (k + j))
    have hnext := resumeAt_next_after A m hk (Nat.le_add_right k j)
    cases hd : B.next m e with
    | none =>
      rw [show k + (j + 1) = (k + j) + 1 by omega, EdgePeelingAlgorithm.explore,
        show B.next m (B.explore m (k + j)) = none from hd]
      exact ih
    | some d =>
      have hd' : layerAlgorithm.next m e = some d := hnext.symm.trans hd
      obtain ⟨c, hc, hdc⟩ := B.mem_hole m e d hd
      rw [show k + (j + 1) = (k + j) + 1 by omega, EdgePeelingAlgorithm.explore,
        show B.next m (B.explore m (k + j)) = some d from hd]
      refine exploredPath_step_of_hole_min F ih hc hdc fun a ha => ?_
      have h := layerAlgorithm_min hd' c hc a ha
      rw [exploredHeight_eq (ih _ (F.valid.right_side c hc d hdc)),
        exploredHeight_eq (ih _ (F.valid.right_side c hc a ha))] at h
      exact WithTop.coe_le_coe.mp h

end GrowthFragmentationMartingales.T68R
