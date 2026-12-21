/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.DualBall

public section

open Set PlanarMapsGrowthFragmentations

namespace GrowthFragmentationMartingales.T68

theorem finite_face_fiber (m : BMap) (f : m.Face) :
    {d | m.leftFace d = f}.Finite := by
  refine Quotient.inductionOn f (fun d => ?_)
  apply (m.face_finite d).subset
  intro a ha
  exact (Quotient.exact ha).symm

theorem finite_dual_neighbors (m : BMap) (f : m.Face) :
    ((dualGraph m.toRootedMap).neighborSet f).Finite := by
  apply ((finite_face_fiber m f).image fun d => m.leftFace (m.edge d)).subset
  intro g h
  change (dualGraph m.toRootedMap).Adj f g at h
  rw [dualGraph] at h
  rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with ⟨d, hd, he⟩ | ⟨d, hd, he⟩
  · exact ⟨d, hd, he⟩
  · exact ⟨m.edge d, he, by simpa only [m.edge_edge] using hd⟩

private def dualLayers (m : BMap) : ℕ → Set m.Face
  | 0 => {m.externalFace}
  | n + 1 => dualLayers m n ∪ ⋃ f ∈ dualLayers m n, (dualGraph m.toRootedMap).neighborSet f

private theorem finite_dualLayers (m : BMap) (n : ℕ) : (dualLayers m n).Finite := by
  induction n with
  | zero => exact finite_singleton _
  | succ n ih => exact ih.union (ih.biUnion (fun f _ => finite_dual_neighbors m f))

private theorem mem_dualLayers_of_walk (m : BMap) {u v : m.Face}
    (p : (dualGraph m.toRootedMap).Walk u v) (hu : u = m.externalFace) :
    v ∈ dualLayers m p.length := by
  induction p using SimpleGraph.Walk.concatRec with
  | Hnil => simpa [dualLayers] using hu
  | Hconcat p ha ih =>
    rw [SimpleGraph.Walk.length_concat, dualLayers]
    exact Or.inr (mem_iUnion₂.mpr ⟨_, ih hu, ha⟩)

/-- The faces of every fixed-height ball form a finite set even in an infinite map. -/
theorem finite_faces_below (m : BMap) (r : ℕ) :
    {f | faceHeight m.toRootedMap f ≤ r}.Finite := by
  apply (finite_dualLayers m r).subset
  intro f hf
  obtain ⟨p, hp⟩ := (dualGraph_reachable _ f).exists_walk_length_eq_dist
  have hm := mem_dualLayers_of_walk m p rfl
  have hmono : Monotone (dualLayers m) :=
    monotone_nat_of_le_succ (fun _ => Set.subset_union_left)
  exact hmono (hp.trans_le hf) hm

/-- Only finitely many darts have a right face below a fixed layer. -/
theorem finite_right_faces_below (m : BMap) (r : ℕ) :
    {d | faceHeight m.toRootedMap (m.leftFace (m.edge d)) ≤ r}.Finite := by
  have hf := (finite_faces_below m r).preimage' (f := m.leftFace) fun f _ => finite_face_fiber m f
  exact hf.preimage m.edge.injective.injOn

end GrowthFragmentationMartingales.T68
