/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.CutFilling
public import GrowthFragmentationMartingales.Proofs.T68.OrientedPath
public import PlanarMapsGrowthFragmentations.Layers.Cost

@[expose] public section

open PlanarMapsGrowthFragmentations
open scoped Classical

namespace GrowthFragmentationMartingales.C67

/-- At a bipartite gluing the discarded hole accounts for the live drop
except for the one glued edge. The strict lower bound excludes the case
where the other replacement contour is empty. -/
theorem bipartite_drop_has_discarded_hole {m : BMap} [Finite m.Dart]
    {e : WithHoles m.toRootedMap} (hF : P63.Frontier e)
    {c b : List m.Dart} (hc : c ∈ e.holes) {d : m.Dart} (hd : d ∈ c)
    (hb : b ∈ peelHole e.faces d (WithHoles.after d c))
    (hdrop : b.length / 2 + 1 < c.length / 2) :
    ∃ a : List m.Dart, a ∈ peelHole e.faces d (WithHoles.after d c) ∧
      a ∈ (edgePeel e d).holes ∧ a ≠ b ∧
      c.length / 2 = b.length / 2 + a.length / 2 + 1 := by
  let l := WithHoles.after d c
  have hcLen : l.length + 1 = c.length := by
    simpa [l] using PeelingD2.length_cons_after hd
  have hmem {a : List m.Dart} (ha : a ∈ peelHole e.faces d l) :
      a ∈ (edgePeel e d).holes := by
    exact List.mem_flatMap.mpr ⟨c, hc, by simpa only [ite_eq_left hd] using ha⟩
  have hf : m.leftFace d ∈ e.faces := by
    by_contra hn
    rw [peelHole, ite_eq_right hn, List.mem_singleton] at hb
    have hlen := congrArg List.length hb
    simp only [List.length_append, List.length_map, List.length_range] at hlen
    change b.length = _ + l.length at hlen
    omega
  have hop : m.edge d ∈ l := by
    have he := hF.opposite_mem hc hd hf
    have hh : m.edge d ∈ d :: l := by
      rw [show d :: l = _ from PeelingD2.cons_after hd, List.mem_rotate]
      exact he
    exact (List.mem_cons.mp hh).resolve_left (m.edge_ne d)
  let a₁ := T68.gluingFront d c
  let a₂ := T68.gluingBack d c
  have hsplit : peelHole e.faces d l = [a₁, a₂].filter (· ≠ []) :=
    T68.peelHole_eq_gluingDaughters hf
  have hdecomp : l = a₁ ++ m.edge d :: a₂ := P63.split_arc_at hop
  have hnodup : (a₁ ++ m.edge d :: a₂).Nodup := by
    have hnc : c.Nodup := (List.nodup_flatten.mp hF.nodup).1 _ hc
    have hn : (d :: l).Nodup := by
      rw [show d :: l = _ from PeelingD2.cons_after hd]
      exact (List.rotate_perm _ _).nodup_iff.mpr hnc
    exact hdecomp ▸ (List.nodup_cons.mp hn).2
  have hdis : a₁.Disjoint a₂ := fun a ha hb =>
    List.disjoint_left.mp (List.disjoint_of_nodup_append hnodup) ha (List.mem_cons_of_mem _ hb)
  have hlen : a₁.length + a₂.length + 2 = c.length := by
    have hh := congrArg List.length hdecomp
    simp only [List.length_append, List.length_cons] at hh
    omega
  have hb' : b ∈ [a₁, a₂] := List.mem_of_mem_filter (hsplit ▸ hb)
  have heven : Even c.length := by
    simpa only [P63.cutRootedMap_perimeter] using P63.cutRootedMap_even_perimeter hF hc
  have hbEven : Even b.length := by
    have ha := P63.cutRootedMap_even_perimeter (hF.peel ⟨c, hc, hd⟩) (hmem hb)
    simpa only [P63.cutRootedMap_perimeter] using ha
  obtain ⟨j, hj⟩ := heven
  obtain ⟨k, hk⟩ := hbEven
  rcases List.mem_pair.mp hb' with eq | eq
  · have hpos : a₂ ≠ [] := by
      intro he
      simp only [he, List.length_nil, add_zero, ← eq] at hlen
      omega
    have ha : a₂ ∈ peelHole e.faces d l := by
      rw [hsplit]
      exact List.mem_filter.mpr ⟨by simp, decide_eq_true hpos⟩
    refine ⟨a₂, ha, hmem ha, ?_, by rw [← eq] at hlen; omega⟩
    intro he
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hpos
    exact hdis (he.trans eq ▸ hx) hx
  · have hpos : a₁ ≠ [] := by
      intro he
      simp only [he, List.length_nil, zero_add, ← eq] at hlen
      omega
    have ha : a₁ ∈ peelHole e.faces d l := by
      rw [hsplit]
      exact List.mem_filter.mpr ⟨by simp, decide_eq_true hpos⟩
    refine ⟨a₁, ha, hmem ha, ?_, by rw [← eq] at hlen; omega⟩
    intro he
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hpos
    exact hdis hx (he.trans eq ▸ hx)

/-- At a triangulation split the discarded perimeter exceeds the live drop
by one. A positive drop therefore has an actual discarded contour. -/
theorem triangle_drop_has_discarded_hole {T : RootedMap} {c b : List T.Dart} {d : T.Dart}
    (hd : d ∈ c) (hb : b ∈ WithHoles.peelHole d (WithHoles.after d c))
    (hdrop : b.length < c.length) :
    ∃ a : List T.Dart, a ∈ WithHoles.peelHole d (WithHoles.after d c) ∧
      a.length + b.length = c.length + 1 := by
  let l := WithHoles.after d c
  have hlen : (d :: l).length = c.length := PeelingD2.length_cons_after hd
  have hb' : b.length ∈ (WithHoles.peelHole d l).map List.length := List.mem_map_of_mem hb
  rw [PeelingD2.peelHole_perimeters] at hb'
  cases he : PeelingD2.event d l with
  | close => simp [he] at hb'
  | grow => simp [he, hlen] at hb'; omega
  | split k =>
    have hk : k < c.length := hlen ▸ PeelingD2.event_split_lt he
    have hm : (WithHoles.peelHole d l).map List.length = [k + 1, c.length - k] := by
      rw [PeelingD2.peelHole_perimeters, he, hlen]
    have hb'' : b.length ∈ [k + 1, c.length - k] := by
      simpa only [he, hlen] using hb'
    rcases List.mem_pair.mp hb'' with h₁ | h₂
    · obtain ⟨a, ha, ha'⟩ : ∃ a ∈ WithHoles.peelHole d l, a.length = c.length - k :=
        List.mem_map.mp (by rw [hm]; simp)
      exact ⟨a, ha, by omega⟩
    · obtain ⟨a, ha, ha'⟩ : ∃ a ∈ WithHoles.peelHole d l, a.length = k + 1 :=
        List.mem_map.mp (by rw [hm]; simp)
      exact ⟨a, ha, by omega⟩

end GrowthFragmentationMartingales.C67
