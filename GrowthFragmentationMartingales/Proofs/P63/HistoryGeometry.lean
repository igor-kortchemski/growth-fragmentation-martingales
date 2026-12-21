/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.LocalApproximation

@[expose] public section

open Set Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles UIPT
open scoped Classical

namespace GrowthFragmentationMartingales.P63

/-- A ball containing all sides of the explored state and their reversals
transports both the side set and the ordered hole list. -/
theorem explore_ball_image (A : EdgePeelingAlgorithm) {m u v : BMap} [Finite m.Dart] (n : ℕ)
    {f : m.Dart → u.Dart} (hf : IsIso f (A.explore m n) (A.explore u n))
    {R : ℕ} (hR : (A.explore u n).sides ⊆ near u.toRootedMap R)
    (F : BallIso (R + 1) u.toRootedMap v.toRootedMap) :
    (A.explore v n).sides = F.darts '' (A.explore u n).sides ∧
      (A.explore v n).holes = (A.explore u n).holes.map (List.map F.darts) := by
  let e := A.explore m n
  let h := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
  let g := F.darts ∘ f
  have H := sideEmbedding_of_isIso hf
  have hg : SideEmbedding e g := sideEmbedding_ballIso h H
    (fun _ hd => near_mono (Nat.le_succ R) (hR (hf.bijOn.mapsTo hd))) F
  have hb := replay_image A (perimeter_pos m) hg n le_rfl
  constructor
  · rw [hb, hg.image_sides subset_rfl, image_comp]
    exact congrArg (fun s => F.darts '' s) hf.bijOn.image_eq
  · have hh := (hg.image_iso subset_rfl le_rfl h).holes
    rw [hb, hh, hf.holes, List.map_map]
    apply List.map_congr_left
    intro c hc
    change c.map (across g) = (c.map (across f)).map F.darts
    rw [List.map_map]
    apply List.map_congr_left
    intro d hd
    change v.edge (F.darts (f (m.edge d))) = F.darts (u.edge (f (m.edge d)))
    have hd' := hR (hf.bijOn.mapsTo (h.valid.right_side c hc d hd))
    exact (Proposition3Infinite.edge_map F (near_mono (Nat.le_succ R) hd') (edge_near_succ hd')).symm

/-- A finite reference exploration gives a single radius containing the
explored sides in every matching completion. -/
theorem exists_explore_subset_near (A : EdgePeelingAlgorithm) (m : BMap) [Finite m.Dart] (n : ℕ) :
    ∃ R : ℕ, ∀ {u : BMap}, (A.explore m n).Same (A.explore u n) →
      (A.explore u n).sides ⊆ near u.toRootedMap R := by
  let h := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
  obtain ⟨R, hR⟩ := exists_exploredSides_near h
  refine ⟨R, fun {u} ⟨f, hf⟩ d hd => ?_⟩
  obtain ⟨a, ha, rfl⟩ := hf.bijOn.surjOn hd
  exact hR u f (sideEmbedding_of_isIso hf) ha

/-- No interior dart of a hole has an explored face on its left, in any
completion admitting finite bipartite approximants. -/
theorem explored_disjoint_inside (A : EdgePeelingAlgorithm) {m u : BMap} [Finite m.Dart] (n : ℕ)
    (hmu : (A.explore m n).Same (A.explore u n)) (hu : HasFiniteApproximants u)
    {c : List u.Dart} (hc : c ∈ (A.explore u n).holes) :
    Disjoint (A.explore u n).faces (u.toRootedMap.inside c) := by
  apply disjoint_left.mpr
  intro X hx hi
  let d := Quotient.out X
  have hd : u.leftFace d = X := Quotient.out_eq X
  have hx' : d ∈ (A.explore u n).sides := by change u.leftFace d ∈ (A.explore u n).faces; rwa [hd]
  rw [← hd] at hi
  obtain ⟨r, hr⟩ := inside_eventually_maps hi
  obtain ⟨s, hs⟩ := exists_explore_subset_near A m n
  let R := max r s
  obtain ⟨v, hfin, hv⟩ := hu (R + 1)
  let : Finite v.Dart := hfin
  obtain ⟨F⟩ := BallIso.nonempty_iff.mpr hv
  obtain ⟨f, hf⟩ := hmu
  have hnear : (A.explore u n).sides ⊆ near u.toRootedMap R :=
    (hs ⟨f, hf⟩).trans (near_mono (le_max_right r s))
  obtain ⟨ha, hb⟩ := explore_ball_image A n hf hnear F
  have hmem : c.map F.darts ∈ (A.explore v n).holes := by
    rw [hb]
    exact List.mem_map.mpr ⟨c, hc, rfl⟩
  have hsides : F.darts d ∈ (A.explore v n).sides := by
    rw [ha]
    exact ⟨d, hx', rfl⟩
  exact disjoint_left.mp ((frontier_of_reachable (perimeter_pos v)
    (explore_reachable A v n)).inside_disjoint_faces hmem) hsides
    (hr ((le_max_left r s).trans (Nat.le_succ R)) F)

/-- Distinct ordered holes have disjoint interiors in every completion
admitting finite bipartite approximants. -/
theorem explored_pairwise_inside (A : EdgePeelingAlgorithm) {m u : BMap} [Finite m.Dart] (n : ℕ)
    (hmu : (A.explore m n).Same (A.explore u n)) (hu : HasFiniteApproximants u)
    {i j : Fin (A.explore u n).holes.length} (hij : i ≠ j) :
    Disjoint (u.inside (A.explore u n).holes[i]) (u.inside (A.explore u n).holes[j]) := by
  apply disjoint_left.mpr
  intro X hi hj
  let d := Quotient.out X
  have hd : u.leftFace d = X := Quotient.out_eq X
  rw [← hd] at hi hj
  obtain ⟨ri, hri⟩ := inside_eventually_maps hi
  obtain ⟨rj, hrj⟩ := inside_eventually_maps hj
  obtain ⟨s, hs⟩ := exists_explore_subset_near A m n
  let R := max (max ri rj) s
  have hri' : ri ≤ R + 1 := by dsimp [R]; omega
  have hrj' : rj ≤ R + 1 := by dsimp [R]; omega
  obtain ⟨v, hfin, hv⟩ := hu (R + 1)
  let : Finite v.Dart := hfin
  obtain ⟨F⟩ := BallIso.nonempty_iff.mpr hv
  obtain ⟨f, hf⟩ := hmu
  have hnear : (A.explore u n).sides ⊆ near u.toRootedMap R :=
    (hs ⟨f, hf⟩).trans (near_mono (le_max_right (max ri rj) s))
  obtain ⟨_, hb⟩ := explore_ball_image A n hf hnear F
  have hlen : (A.explore u n).holes.length = (A.explore v n).holes.length :=
    (List.length_map _).symm.trans (congrArg List.length hb).symm
  let I := finCongr hlen i
  let J := finCongr hlen j
  have hi' : (A.explore v n).holes[I] = (A.explore u n).holes[i].map F.darts := by
    have H := List.getElem_of_eq hb I.isLt
    rw [List.getElem_map] at H
    exact H
  have hj' : (A.explore v n).holes[J] = (A.explore u n).holes[j].map F.darts := by
    have H := List.getElem_of_eq hb J.isLt
    rw [List.getElem_map] at H
    exact H
  have hD := (frontier_of_reachable (perimeter_pos v) (explore_reachable A v n)).pairwise_inside
    (i := I) (j := J) (fun h => hij ((finCongr hlen).injective h))
  change Disjoint (v.inside (A.explore v n).holes[I]) (v.inside (A.explore v n).holes[J]) at hD
  rw [hi', hj'] at hD
  exact disjoint_left.mp hD (hri hri' F) (hrj hrj' F)

end GrowthFragmentationMartingales.P63
