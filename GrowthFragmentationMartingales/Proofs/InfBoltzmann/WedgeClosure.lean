/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.FrontierOrder
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.DiscoveryGeometry

public section

open Set Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles

namespace GrowthFragmentationMartingales.InfBoltzmann

open P63

private theorem gluedVertexStep_vertex {T : RootedMap} {e : WithHoles T}
    {a b : T.Dart} (h : GluedVertexStep e a b) : b = T.vertex a := by
  rw [h.2]
  change T.vertex (T.edge (T.edge a)) = T.vertex a
  rw [T.edge_edge]

private theorem vertexSteps_iterate {T : RootedMap} {e : WithHoles T} {a b : T.Dart}
    (h : Relation.ReflTransGen (GluedVertexStep e) a b) :
    ∃ n : ℕ, T.vertex^[n] a = b ∧ ∀ i < n, IsGlued e (T.vertex^[i] a) := by
  induction h with
  | refl => exact ⟨0, rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | @tail x y _ hs ih =>
    obtain ⟨n, hn, hg⟩ := ih
    refine ⟨n + 1, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hn, gluedVertexStep_vertex hs]
    · intro i hi
      by_cases he : i = n
      · rw [he, hn]
        exact hs.1
      · exact hg i (by omega)

theorem vertexCycle_exists_pow {T : RootedMap} {a b : T.Dart}
    (h : T.origin a = T.origin b) : ∃ n : ℕ, T.vertex^[n] a = b := by
  let S := {v | T.vertex.SameCycle a v}
  have hc : T.vertex.IsCycleOn S :=
    ⟨T.vertex.bijOn (fun _ => Equiv.Perm.sameCycle_apply_right),
      fun _ h₁ _ h₂ => (show T.vertex.SameCycle a _ from h₁).symm.trans h₂⟩
  obtain ⟨n, hn⟩ := hc.exists_pow_eq' (T.locallyFinite a) (.refl _ _) (Quotient.exact h)
  exact ⟨n, by simpa only [Equiv.Perm.coe_pow] using hn⟩

private theorem internal_of_closed_glued_walk {m : BMap} {e : WithHoles m.toRootedMap}
    {d : m.Dart} {n : ℕ} (hn : 0 < n) (hp : IsPeriodicPt m.vertex n d)
    (hg : ∀ i < n, IsGlued e (m.vertex^[i] d)) :
    m.origin d ∈ internalVertexSet e := by
  apply internalVertexSet_iff_glued.mpr
  intro a ha
  obtain ⟨i, rfl⟩ := vertexCycle_exists_pow ha.symm
  rw [← hp.iterate_mod_apply i]
  exact hg _ (Nat.mod_lt _ hn)

/-- Pairing the two successive frontier sides of a corner completes
the vertex rotation at that corner. -/
theorem internalVertex_of_adjacent_identification {m : BMap} [Finite m.Dart]
    {e : WithHoles m.toRootedMap} (h : Frontier e) {d : m.Dart}
    (hd : ∃ c ∈ e.holes, d ∈ c) (hlink : FrontierLink e d (m.edge d)) :
    m.origin (m.edge d) ∈ internalVertexSet (edgePeel e d) := by
  have H := hlink.peel h d
  change Relation.ReflTransGen (GluedVertexStep (edgePeel e d))
    (m.face (m.edge (m.edge d))) (m.edge d) at H
  rw [m.edge_edge] at H
  have hs : GluedVertexStep (edgePeel e d) (m.edge d) (m.face d) :=
    ⟨h.peeled_glued hd, congrArg m.face (m.edge_edge d).symm⟩
  obtain ⟨n, hp, hg⟩ := vertexSteps_iterate ((Relation.ReflTransGen.single hs).trans H)
  by_cases hn : 0 < n
  · exact internal_of_closed_glued_walk hn hp hg
  · have hl := vertexSteps_iterate H
    obtain ⟨k, hk, hkg⟩ := hl
    have he : m.vertex (m.edge d) = m.face d := (gluedVertexStep_vertex hs).symm
    apply internal_of_closed_glued_walk (n := k + 1) (by omega)
    · change m.vertex^[k + 1] (m.edge d) = m.edge d
      rw [Function.iterate_succ_apply, he, hk]
    · intro i hi
      cases i with
      | zero => exact hs.1
      | succ i =>
        rw [Function.iterate_succ_apply, he]
        exact hkg _ (by omega)

end GrowthFragmentationMartingales.InfBoltzmann
