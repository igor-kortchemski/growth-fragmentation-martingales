/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.CutoffHeight

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.T68W

open T68

private theorem firstMin_on_member_hole {D : Type*} (h : D → WithTop ℕ)
    (holes : List (List D)) (F : holes.flatten.Nodup) {c : List D} {d : D}
    (hc : c ∈ holes) (hdc : d ∈ c)
    (hd : firstMin h (layerCandidates h holes) = some d) :
    firstMin h (layerCandidates h [c]) = some d := by
  classical
  let keep (a : D) := decide (a ∈ c)
  obtain ⟨l, r, hr⟩ := List.append_of_mem hc
  have H : (l.flatten ++ c ++ r.flatten).Nodup := by
    simpa only [hr, List.flatten_append, List.flatten_cons, List.append_assoc] using F
  have HL := (List.nodup_append'.mp (List.nodup_append'.mp H).1).2.2
  have HR := (List.nodup_append'.mp H).2.2
  have hl (a : D) (ha : a ∈ l.flatten) : keep a = false := by
    exact decide_eq_false (List.disjoint_left.mp HL ha)
  have he (a : D) (ha : a ∈ r.flatten) : keep a = false := by
    exact decide_eq_false (fun h => List.disjoint_left.mp HR (List.mem_append_right _ h) ha)
  have hf (s : List (List D)) (hs : ∀ a ∈ s.flatten, keep a = false) :
      (riseCandidates h s).filter keep = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    obtain ⟨z, hz, ha⟩ := List.mem_flatMap.mp ha
    rw [hs a (List.mem_flatten.mpr ⟨z, hz, boundaryRises_mem h ha⟩)]
    decide
  have hC : (boundaryRises h c).filter keep = boundaryRises h c :=
    List.filter_eq_self.mpr fun _ ha => decide_eq_true (boundaryRises_mem h ha)
  have hh : (layerCandidates h holes).filter keep = layerCandidates h [c] := by
    rw [hr]
    simp only [layerCandidates, List.filter_append, List.flatten_append, List.flatten_cons,
      riseCandidates, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.flatten_nil]
    have hfl : (l.flatMap (boundaryRises h)).filter keep = [] := hf l hl
    have hfr : (r.flatMap (boundaryRises h)).filter keep = [] := hf r he
    have hal : l.flatten.filter keep = [] := List.filter_eq_nil_iff.mpr (fun x hx => by rw [hl x hx]; decide)
    have har : r.flatten.filter keep = [] := List.filter_eq_nil_iff.mpr (fun x hx => by rw [he x hx]; decide)
    have hac : c.filter keep = c := List.filter_eq_self.mpr (fun x hx => decide_eq_true hx)
    simp [hfl, hfr, hal, har, hac, hC]
  have hlocal := firstMin_filter_of_selected h keep hd (decide_eq_true hdc)
  rw [hh] at hlocal
  exact hlocal

/-- The selected dart of a hole depends only on the ambient heights on
that hole and the clockwise order. -/
noncomputable def localDart (m : BMap) (c : List m.Dart) : Option m.Dart :=
  let h (a : m.Dart) : WithTop ℕ := faceHeight m.toRootedMap (m.leftFace (m.edge a))
  firstMin h (layerCandidates h [c])

theorem localDart_mem {m : BMap} {c : List m.Dart} {d : m.Dart}
    (hd : localDart m c = some d) : d ∈ c := by
  let h (a : m.Dart) : WithTop ℕ := faceHeight m.toRootedMap (m.leftFace (m.edge a))
  have hs := firstMin_spec h (layerCandidates h [c])
  change firstMin h (layerCandidates h [c]) = some d at hd
  rw [hd] at hs
  simpa using (mem_layerCandidates ..).mp hs.1

private theorem localDart_of_selection {m : BMap} {e : WithHoles m.toRootedMap}
    (F : Frontier e) (hpath : ∀ a ∈ e.sides, ExploredPath e (faceHeight m.toRootedMap (m.leftFace a)) a)
    {holes : List (List m.Dart)} (hsub : List.Sublist holes e.holes)
    {c : List m.Dart} {d : m.Dart} (hc : c ∈ holes) (hdc : d ∈ c)
    (hd : firstMin (fun a => exploredHeight e (m.edge a))
      (layerCandidates (fun a => exploredHeight e (m.edge a)) holes) = some d) :
    localDart m c = some d := by
  let h (a : m.Dart) := exploredHeight e (m.edge a)
  let g (a : m.Dart) : WithTop ℕ := faceHeight m.toRootedMap (m.leftFace (m.edge a))
  have he (a : m.Dart) (ha : a ∈ [c].flatten) : h a = g a :=
    exploredHeight_eq (hpath _ (F.valid.right_side c (hsub.subset hc) a (by simpa using ha)))
  have hc' : layerCandidates g [c] = layerCandidates h [c] := by
    simpa using layerCandidates_map h g id [c] (fun a ha => (he a ha).symm)
  have hf : firstMin g (layerCandidates h [c]) = firstMin h (layerCandidates h [c]) := by
    simpa using firstMin_map h g id (layerCandidates h [c]) (fun a ha =>
      (he a ((mem_layerCandidates ..).mp ha)).symm)
  change firstMin g (layerCandidates g [c]) = some d
  rw [hc',hf]
  exact firstMin_on_member_hole h holes (hsub.flatten.nodup F.nodup) hc hdc hd

theorem localDart_of_layerAlgorithm {m : BMap} [Finite m.Dart] (n : ℕ)
    {c : List m.Dart} {d : m.Dart}
    (hd : layerAlgorithm.next m (layerAlgorithm.explore m n) = some d)
    (hc : c ∈ (layerAlgorithm.explore m n).holes) (hdc : d ∈ c) : localDart m c = some d :=
  localDart_of_selection (frontier_of_reachable (perimeter_pos m) (explore_reachable _ m n))
    (layerAlgorithm_exploredPath m n) (List.Sublist.refl _) hc hdc (by simpa only [layerAlgorithm_next_eq_firstMin] using hd)

theorem localDart_of_cutoffLayerAlgorithm {m : BMap} [Finite m.Dart] (cutoff n : ℕ)
    {c : List m.Dart} {d : m.Dart}
    (hd : (cutoffLayerAlgorithm cutoff).next m ((cutoffLayerAlgorithm cutoff).explore m n) = some d)
    (hc : c ∈ ((cutoffLayerAlgorithm cutoff).explore m n).holes) (hdc : d ∈ c) :
    cutoff < c.length / 2 ∧ localDart m c = some d := by
  let F := frontier_of_reachable (perimeter_pos m)
    (explore_reachable (cutoffLayerAlgorithm cutoff) m n)
  obtain ⟨b,hb,hdb,hs⟩ := cutoffLayerAlgorithm_peels_large hd
  have he := P66.frontier_hole_eq_of_common_dart F hc hb hdc hdb
  subst b
  exact ⟨hs,localDart_of_selection F (cutoffLayerAlgorithm_exploredPath m cutoff n)
    List.filter_sublist (List.mem_filter.mpr ⟨hc,decide_eq_true hs⟩) hdc
      (by simpa only [cutoffLayerAlgorithm_next_eq_firstMin] using hd)⟩

/-- The daughter lists can be computed without the other holes. -/
noncomputable def localDaughters (m : BMap) (c : List m.Dart) (d : m.Dart) : List (List m.Dart) :=
  peelHole (if m.edge d ∈ c then Set.univ else ∅) d (after d c)

theorem localDaughters_eq {m : BMap} [Finite m.Dart] {e : WithHoles m.toRootedMap}
    (F : Frontier e) {c : List m.Dart} (hc : c ∈ e.holes) {d : m.Dart} (hd : d ∈ c) :
    localDaughters m c d = peelHole e.faces d (after d c) := by
  have he : m.edge d ∈ c ↔ m.leftFace d ∈ e.faces := by
    refine ⟨fun h => ?_, fun h => F.opposite_mem hc hd h⟩
    change d ∈ e.sides
    simpa only [m.edge_edge] using F.valid.right_side c hc (m.edge d) h
  by_cases h : m.leftFace d ∈ e.faces <;> simp [localDaughters,peelHole,he,h]

end GrowthFragmentationMartingales.T68W
