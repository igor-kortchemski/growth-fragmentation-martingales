/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.FrontierOrder
public import GrowthFragmentationMartingales.Proofs.P63.HistoryLocality

@[expose] public section

open Set Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.P63

variable {m u : BMap} [Finite m.Dart]
variable {e : WithHoles m.toRootedMap} {s : WithHoles u.toRootedMap}
variable {f : m.Dart → u.Dart} (hf : IsIso f e s) (h : Frontier e)

omit [Finite m.Dart] in
include hf in
private theorem flat_eq : s.holes.flatten = e.holes.flatten.map (across f) := by
  rw [hf.holes]
  generalize e.holes = l
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]

omit [Finite m.Dart] in
include hf h in
private theorem across_injOn_flat :
    InjOn (across (T := m.toRootedMap) (T' := u.toRootedMap) f) {d | d ∈ e.holes.flatten} := by
  intro a ha b hb he
  obtain ⟨c, hc, hac⟩ := List.mem_flatten.mp ha
  obtain ⟨d, hd, hbd⟩ := List.mem_flatten.mp hb
  apply m.edge.injective
  apply hf.bijOn.injOn (h.valid.right_side c hc a hac) (h.valid.right_side d hd b hbd)
  exact u.edge.injective he

include hf h in
private theorem image_glued {d : m.Dart} (hd : IsGlued e d) : IsGlued s (f d) := by
  have H := sideEmbedding_of_isIso hf
  have hg (a : m.Dart) (ha : IsGlued e a) : f a ∉ s.holes.flatten := by
    rw [flat_eq hf]
    intro hm
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    obtain ⟨c, hc, hbc⟩ := List.mem_flatten.mp hb
    have he' : f (m.edge b) = f (m.edge a) := by
      change u.edge (f (m.edge b)) = f a at he
      rw [H.edge a ha, ← he, u.edge_edge]
    have heq := hf.bijOn.injOn (h.valid.right_side c hc b hbc) ((isGlued_edge h a).mpr ha).1 he'
    exact ha.2.1 (m.edge.injective heq ▸ hb)
  refine ⟨hf.bijOn.mapsTo hd.1, hg d hd, ?_⟩
  rw [← H.edge d hd]
  exact hg _ ((isGlued_edge h d).mpr hd)

include hf h in
private theorem link_map {a b : m.Dart} (hb : m.edge b ∈ e.sides)
    (hl : FrontierLink e a b) : FrontierLink s (across f a) (across f b) := by
  unfold FrontierLink at hl ⊢
  simp only [across, u.edge_edge, ← hf.face _ hb]
  refine Relation.ReflTransGen.lift f ?_ _ _ hl
  intro x y hxy
  obtain ⟨hx, rfl⟩ := hxy
  refine ⟨image_glued hf h hx, ?_⟩
  rw [hf.face _ ((isGlued_edge h x).mpr hx).1, (sideEmbedding_of_isIso hf).edge _ hx]

include hf h in
private theorem chain_map_frontier {c : List m.Dart} (hc : c ∈ e.holes)
    (hl : Cycle.Chain (FrontierLink e) c) : Cycle.Chain (FrontierLink s) (c.map (across f)) := by
  cases c with
  | nil => exact Cycle.Chain.nil _
  | cons a l =>
    rw [List.map_cons, Cycle.chain_coe_cons]
    rw [← List.map_singleton (f := across f) (a := a), ← List.map_append, ← List.map_cons, List.isChain_map]
    have H := (Cycle.chain_coe_cons _ _ _).mp hl
    apply H.imp_of_mem_imp
    intro x y _ hy hxy
    have hym : y ∈ a :: l := by
      rcases List.mem_cons.mp hy with h | h
      · exact List.mem_cons.mpr (Or.inl h)
      · rcases List.mem_append.mp h with h | h
        · exact List.mem_cons.mpr (Or.inr h)
        · exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h))
    exact link_map hf h (h.valid.right_side _ hc y hym) hxy

private theorem link_target_origin {T : RootedMap} {s : WithHoles T} {a b : T.Dart}
    (h : FrontierLink s a b) : T.target a = T.origin b := by
  have H' (d : T.Dart) (R : Relation.ReflTransGen (GluedVertexStep s) (T.face (T.edge b)) d) :
      T.origin d = T.origin (T.face (T.edge b)) := by
    induction R with
    | refl => rfl
    | tail _ hs ih =>
      obtain ⟨_, rfl⟩ := hs
      rw [← vertex_eq_face_edge, K5Potential.origin_vertex, ih]
  change T.origin (T.edge a) = T.origin b
  rw [H' _ h, ← vertex_eq_face_edge, K5Potential.origin_vertex]

private theorem walk_of_chain {T : RootedMap} {a b : T.Dart} {l : List T.Dart}
    (h : (a :: (l ++ [b])).IsChain (fun d e : T.Dart => T.target d = T.origin e)) :
    Walk (T.origin a) (a :: l) (T.origin b) := by
  induction l generalizing a with
  | nil =>
    apply Walk.cons
    rw [(List.isChain_cons_cons.mp h).1]
    exact .nil _
  | cons d l ih =>
    have H := List.isChain_cons_cons.mp h
    exact .cons a (H.1.symm ▸ ih H.2)

private theorem closed_of_link_chain {T : RootedMap} {s : WithHoles T} {l : List T.Dart}
    (hl : Cycle.Chain (FrontierLink s) l) : ∃ v, Walk v l v := by
  cases l with
  | nil => exact ⟨T.origin T.root, .nil _⟩
  | cons a l =>
    have hh := (Cycle.chain_coe_cons _ _ _).mp hl
    have h' : (a :: (l ++ [a])).IsChain (fun d e : T.Dart => T.target d = T.origin e) :=
      hh.imp fun _ _ h => link_target_origin h
    exact ⟨T.origin a, walk_of_chain h'⟩

include hf h in
/-- The ordered corner walks transfer to any matching completion. -/
theorem frontier_links_of_same
    (hl : ∀ c ∈ e.holes, Cycle.Chain (FrontierLink e) c) :
    ∀ c ∈ s.holes, Cycle.Chain (FrontierLink s) c := by
  intro c hc
  rw [hf.holes] at hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
  exact chain_map_frontier hf h hb (hl b hb)

include hf h in
/-- The finite reference frontier yields the same frontier invariant in
a matching completion, regardless of the size of that completion. -/
theorem frontier_of_same (hv : Valid s) (hl : ∀ c ∈ e.holes, Cycle.Chain (FrontierLink e) c) :
    Frontier s := by
  constructor
  · exact hv
  · rw [flat_eq hf]
    exact h.nodup.map_on (across_injOn_flat hf h)
  · intro c hc
    exact closed_of_link_chain (frontier_links_of_same hf h hl c hc)
  · intro d hd
    obtain ⟨a, ha, rfl⟩ := hf.bijOn.surjOn hd
    rw [← hf.root]
    have H := h.connected a ha
    clear ha hd
    suffices a ∈ e.sides ∧ Relation.ReflTransGen (GluedStep s) (f (m.edge m.root)) (f a) from this.2
    induction H with
    | refl => exact ⟨h.valid.external, .refl⟩
    | @tail x y _ hs ih =>
      rcases hs with rfl | ⟨rfl, hx⟩
      · exact ⟨face_mem_sides.mpr ih.1, ih.2.tail (Or.inl (hf.face x ih.1))⟩
      · exact ⟨((isGlued_edge h x).mpr hx).1,
          ih.2.tail (Or.inr ⟨(sideEmbedding_of_isIso hf).edge _ hx, image_glued hf h hx⟩)⟩

end GrowthFragmentationMartingales.P63
