/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.WedgeSchedule

public section

open Set Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.InfBoltzmann

open P63

theorem origin_vertex_iterate (T : RootedMap) (a : T.Dart) (n : ℕ) :
    T.origin (T.vertex^[n] a) = T.origin a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', K5Potential.origin_vertex, ih]

/-- Every unfinished vertex with a displayed dart has a first unsettled
crossing in the vertex rotation. -/
theorem exists_vertexTarget {m : BMap} [Finite m.Dart] {e : WithHoles m.toRootedMap}
    (h : Frontier e) {a : m.Dart} (ha : a ∈ e.sides)
    (hu : m.origin a ∉ internalVertexSet e) : ∃ d, VertexTarget e a d := by
  have hex : ∃ n : ℕ, m.edge (m.vertex^[n] a) ∈ e.holes.flatten := by
    by_contra hn
    have hc (n : ℕ) : m.edge (m.vertex^[n] a) ∉ e.holes.flatten := fun hm => hn ⟨n, hm⟩
    have hs (n : ℕ) : m.vertex^[n] a ∈ e.sides := by
      induction n with
      | zero => exact ha
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        let d := m.vertex^[n] a
        have hno : ∀ c ∈ e.holes, m.edge d ∉ c :=
          fun c hc' hd => hc n (List.mem_flatten.mpr ⟨c, hc', hd⟩)
        have he : m.vertex d = m.face (m.edge d) := by
          change m.vertex d = m.vertex (m.edge (m.edge d))
          rw [m.edge_edge]
        rw [he]
        exact face_mem_sides.mpr (h.valid.edge_mem_of_no_hole ih hno)
    apply hu
    apply internalVertexSet_iff_glued.mpr
    intro b hb
    obtain ⟨n, rfl⟩ := vertexCycle_exists_pow hb.symm
    exact (isGlued_iff h (hs n)).mpr (hc n)
  exact ⟨_, Nat.find hex, fun i hi => Nat.find_min hex hi, rfl, Nat.find_spec hex⟩

/-- A readable word at an unfinished vertex forces selection of a wedge
of no greater priority. -/
theorem wedgeAlgorithm_selects_at_most {m : BMap} [Finite m.Dart] {e : WithHoles m.toRootedMap}
    (h : Frontier e) {w : List Bool} {a : m.Dart}
    (hw : readWord e w (m.edge m.root) = some a) (hu : m.origin a ∉ internalVertexSet e) :
    ∃ k ≤ Encodable.encode w, ∃ d, WedgeCandidate e k d ∧ wedgeAlgorithm.next m e = some d := by
  obtain ⟨b, hb⟩ := exists_vertexTarget h (readWord_side h.valid w h.valid.root_side hw) hu
  have hc : WedgeCandidate e (Encodable.encode w) b := ⟨w, a, rfl, hw, hb⟩
  have hex : ∃ k, ∃ d, WedgeCandidate e k d := ⟨_, b, hc⟩
  let k := Nat.find hex
  let d := Classical.choose (Nat.find_spec hex)
  have hd : WedgeCandidate e k d := Classical.choose_spec (Nat.find_spec hex)
  exact ⟨k, Nat.find_min' hex ⟨b, hc⟩, d, hd,
    nextWedge_eq_some_of_minimal hd (fun _ hj => Nat.find_min hex hj)⟩

/-- If the selected frontier side is paired to the side immediately after
it, the vertex anchored by the selected word becomes internal. -/
theorem vertexTarget_closed_of_adjacent {m : BMap} [Finite m.Dart] {e : WithHoles m.toRootedMap}
    (he : EdgeReachable e) {a d : m.Dart} (ha : VertexTarget e a d)
    {c l : List m.Dart} (hc : c ∈ e.holes) (hd : d ∈ c)
    (hl : after d c = m.edge d :: l) :
    m.origin a ∈ internalVertexSet (edgePeel e d) := by
  have H := frontier_chain_of_reachable he c hc
  have hh : ((d :: m.edge d :: l : List m.Dart) : Cycle m.Dart) = (c : Cycle m.Dart) := by
    rw [← hl, cons_after hd]
    exact (Cycle.coe_eq_coe.mpr ⟨c.idxOf d, rfl⟩).symm
  rw [← hh, Cycle.chain_ne_nil _ (List.cons_ne_nil _ _), List.isChain_cons] at H
  have hc' : (d :: m.edge d :: l).IsChain (FrontierLink e) := H.2
  have hlink := List.isChain_cons_cons.mp hc'
  have hg := internalVertex_of_adjacent_identification
    (frontier_of_reachable (perimeter_pos m) he) ⟨c, hc, hd⟩ hlink.1
  obtain ⟨j, _, rfl, _⟩ := ha
  simpa only [m.edge_edge, origin_vertex_iterate] using hg

end GrowthFragmentationMartingales.InfBoltzmann
