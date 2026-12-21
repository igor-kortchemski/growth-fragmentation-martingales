/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.StepGeometry

public section

open Set Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.InfBoltzmann

open P63

private theorem eq_index_of_frontier_mem {m : BMap} {e : WithHoles m.toRootedMap}
    (h : Frontier e) {d : m.Dart} {i j : Fin e.holes.length}
    (hi : d ∈ e.holes[i]) (hj : d ∈ e.holes[j]) : j = i := by
  rcases lt_trichotomy j i with hl | he | hg
  · exact (List.disjoint_left.mp (h.holes_disjoint.rel_get_of_lt hl) hj hi).elim
  · exact he
  · exact (List.disjoint_left.mp (h.holes_disjoint.rel_get_of_lt hg) hi hj).elim

/-- An adjacent identification in a hole of half-perimeter at least two
keeps the number of holes and decreases precisely the selected perimeter
by two. -/
theorem adjacent_hole_lengths {m : BMap} {e : WithHoles m.toRootedMap} [Finite m.Dart]
    (h : Frontier e) {d : m.Dart} {i : Fin e.holes.length} (hd : d ∈ e.holes[i])
    {l : List m.Dart} (hl : after d e.holes[i] = m.edge d :: l)
    (hi : 2 ≤ e.holes[i].length / 2) :
    ∃ hj : (edgePeel e d).holes.length = e.holes.length,
      ∀ j : Fin (edgePeel e d).holes.length,
        (edgePeel e d).holes[j].length / 2 =
          if Fin.cast hj j = i then e.holes[i].length / 2 - 1 else e.holes[(Fin.cast hj j)].length / 2 := by
  have he : m.leftFace d ∈ e.faces := by
    have hh := cons_after hd
    rw [hl] at hh
    have hm : m.edge d ∈ e.holes[i] := by
      have hm : m.edge d ∈ d :: m.edge d :: l := List.mem_cons_of_mem _ List.mem_cons_self
      rwa [hh, List.mem_rotate] at hm
    have hs := h.valid.right_side _ (List.getElem_mem i.isLt) _ hm
    change m.leftFace (m.edge (m.edge d)) ∈ e.faces at hs
    simpa only [m.edge_edge] using hs
  have hl' : l.length + 2 = e.holes[i].length := by
    have hh := congrArg List.length (cons_after hd)
    rwa [hl, List.length_rotate, List.length_cons, List.length_cons] at hh
  have hnil : l ≠ [] := by
    intro hn
    rw [hn] at hl'
    have heq : e.holes[i.val].length = 2 := by simpa using hl'.symm
    have hh : 2 ≤ e.holes[i.val].length / 2 := hi
    omega
  have hout : peelHole e.faces d (after d e.holes[i]) = [l] := by
    rw [peelHole, ite_eq_left he, hl]
    simp [hnil]
  have hmap : (edgePeel e d).holes.map List.length =
      e.holes.map (fun c => if d ∈ c then c.length - 2 else c.length) := by
    change (e.holes.flatMap _).map List.length = _
    rw [List.map_flatMap, List.map_eq_flatMap]
    apply List.flatMap_congr
    intro c hc
    by_cases hdc : d ∈ c
    · have hc' : c = e.holes[i] := by
        obtain ⟨j, hj₁⟩ := List.mem_iff_get.mp hc
        have hje := eq_index_of_frontier_mem h hd (show d ∈ e.holes[j] from (show d ∈ e.holes.get j by rwa [hj₁]))
        exact hj₁.symm.trans (congrArg (fun k : Fin e.holes.length => e.holes[k]) hje)
      subst c
      rw [ite_eq_left hd, ite_eq_left hd, hout]
      simp only [List.map_cons, List.map_nil]
      congr 1
      omega
    · simp only [ite_eq_right hdc, List.map_cons, List.map_nil]
  have hlen : (edgePeel e d).holes.length = e.holes.length := by
    simpa only [List.length_map] using congrArg List.length hmap
  refine ⟨hlen, fun j => ?_⟩
  have heq := congrArg (fun l : List ℕ => l[j.val]?) hmap
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem j.isLt,
    List.getElem?_eq_getElem (show j.val < e.holes.length from (Fin.cast hlen j).isLt)] at heq
  simp only [Option.map_some, Option.some.injEq] at heq
  change (edgePeel e d).holes[j.val].length / 2 = _
  rw [heq]
  by_cases hj : Fin.cast hlen j = i
  · have hh : e.holes[j.val] = e.holes[i] :=
      congrArg (fun k : Fin e.holes.length => e.holes[k.val]) hj
    rw [hh, ite_eq_left hd, ite_eq_left hj]
    omega
  · have hnot : d ∉ e.holes[j.val] := fun hm => hj (eq_index_of_frontier_mem h hd hm)
    rw [ite_eq_right hnot, ite_eq_right hj]
    rfl

/-- Identifying two already explored darts leaves the explored weight
unchanged. -/
theorem tildeWeight_identification {m : BMap} {e : WithHoles m.toRootedMap}
    (q : ℕ → ℝ≥0) {d : m.Dart} (hd : d ∈ e.sides) :
    tildeWeight q (edgePeel e d) = tildeWeight q e := by
  have he : (edgePeel e d).faces = e.faces := insert_eq_of_mem hd
  simp only [tildeWeight, he]

end GrowthFragmentationMartingales.InfBoltzmann
