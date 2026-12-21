/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.InfiniteCut

@[expose] public section

open Set Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles UIPT
open scoped Classical

namespace GrowthFragmentationMartingales.P63

/-- The properties of an ordered frontier needed to cut out its holes. -/
structure CutGeometry {m : BMap} (e : WithHoles m.toRootedMap) : Prop where
  frontier : Frontier e
  separated : SeparatedHoles e
  linked : ∀ c ∈ e.holes, Cycle.Chain (FrontierLink e) c
  even : ∀ c ∈ e.holes, Even c.length

/-- Matching completions that admit finite approximants have well-defined
cut-outs at all their holes. -/
theorem explore_cutGeometry (A : EdgePeelingAlgorithm) {m u : BMap} [Finite m.Dart] (n : ℕ)
    (hmu : (A.explore m n).Same (A.explore u n)) (hu : HasFiniteApproximants u) :
    CutGeometry (A.explore u n) := by
  let h := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
  have hl := frontier_chain_of_reachable (explore_reachable A m n)
  obtain ⟨f, hf⟩ := hmu
  refine ⟨frontier_of_same hf h (valid_of_edgeReachable (perimeter_pos u)
    (explore_reachable A u n)) hl,
    ⟨fun _ _ hc => explored_disjoint_inside A n ⟨f, hf⟩ hu hc⟩,
    frontier_links_of_same hf h hl, ?_⟩
  intro c hc
  rw [hf.holes] at hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
  rw [List.length_map, ← cutRootedMap_perimeter h hb]
  exact cutRootedMap_even_perimeter h hb

namespace CutGeometry

variable {m : BMap} {e : WithHoles m.toRootedMap} (h : CutGeometry e)

/-- The canonical rooted filling of a specified hole. -/
noncomputable def filling {c : List m.Dart} (hc : c ∈ e.holes) : BMap :=
  @cutBMapOfLinks m e c h.separated h.frontier hc (h.linked c hc) (h.even c hc)

/-- The filling is the cut-out dart subtype included in the ambient map. -/
def incl {c : List m.Dart} (hc : c ∈ e.holes) : (h.filling hc).Dart → m.Dart :=
  Subtype.val

theorem incl_isSubmap {c : List m.Dart} (hc : c ∈ e.holes) :
    IsSubmap (h.filling hc).toRootedMap m.toRootedMap (h.incl hc) :=
  @cutRootedMap_isSubmap m e c h.separated h.frontier hc (h.linked c hc)

theorem incl_injective {c : List m.Dart} (hc : c ∈ e.holes) : Injective (h.incl hc) :=
  (h.incl_isSubmap hc).injective

theorem incl_edge {c : List m.Dart} (hc : c ∈ e.holes) (d : (h.filling hc).Dart) :
    h.incl hc ((h.filling hc).edge d) = m.edge (h.incl hc d) :=
  (h.incl_isSubmap hc).edge d

theorem incl_range {c : List m.Dart} (hc : c ∈ e.holes) :
    range (h.incl hc) = cutDartSet m.toRootedMap c := by
  ext d
  exact ⟨fun ⟨a, ha⟩ => ha ▸ a.property, fun hd => ⟨⟨d, hd⟩, rfl⟩⟩

theorem incl_root {c : List m.Dart} (hc : c ∈ e.holes)
    (h0 : 0 < c.length := List.length_pos_iff.mpr (h.frontier.valid.nonempty c hc)) :
    h.incl hc (h.filling hc).root = c[0] := by
  let : SeparatedHoles e := h.separated
  change m.edge ((cutExteriorEquiv h.frontier hc ⟨0, h0⟩).val.val) = c[0]
  rw [cutExteriorEquiv_val, m.edge_edge]
  rfl

theorem isFilling {c : List m.Dart} (hc : c ∈ e.holes) :
    IsFilling c (h.filling hc).toRootedMap :=
  @cutRootedMap_isFilling m e c h.separated h.frontier hc

theorem filling_perimeter {c : List m.Dart} (hc : c ∈ e.holes) :
    (h.filling hc).perimeter = c.length :=
  @cutRootedMap_perimeter m e c h.separated h.frontier hc

/-- The canonical filling has infinitely many faces inside its boundary
exactly when the ambient region does. -/
theorem infinite_filling_of_inside {c : List m.Dart} (hc : c ∈ e.holes)
    (hi : (m.inside c).Infinite) : Infinite (h.filling hc).Dart := by
  apply not_finite_iff_infinite.mp
  intro hf
  let : Finite (h.filling hc).Dart := hf
  obtain ⟨g, hg⟩ := h.isFilling hc
  apply hi
  apply (Set.finite_range (fun d => m.leftFace (g d))).subset
  intro X hx
  have he : m.leftFace X.out = X := Quotient.out_eq X
  have hh : m.leftFace X.out ∈ m.inside c := by rwa [he]
  obtain ⟨d, _, hd⟩ := hg.2.1.surjOn hh
  exact ⟨d, (congrArg m.leftFace hd).trans he⟩

end CutGeometry

end GrowthFragmentationMartingales.P63
