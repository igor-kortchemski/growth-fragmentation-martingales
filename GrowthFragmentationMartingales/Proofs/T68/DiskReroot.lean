/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.SlotFilling
public import PlanarMapsGrowthFragmentations.Counting.RootStepReroot

public section

open Set Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.T68

set_option backward.isDefEq.respectTransparency false

/-- Reroot the finite disk by moving along its boundary contour. -/
@[expose] noncomputable def rerootDisk (m : BMap) [Finite m.Dart] (k : ℕ) : BMap where
  toRootedMap := RootStep.rerootMap m.toRootedMap (contour m.toRootedMap k)
  planar r := by
    let T := RootStep.rerootMap m.toRootedMap (contour m.toRootedMap k)
    exact ⟨T, ⟨inferInstanceAs (Finite m.Dart), (Counting.finitePlanar_of_isPlanar m.planar).2⟩,
      Counting.agreeUpTo_self T r⟩
  face_finite := m.face_finite
  even_degree := m.even_degree

theorem rerootDisk_external (m : BMap) [Finite m.Dart] (k : ℕ) :
    (rerootDisk m k).externalFace = m.externalFace := by
  change m.leftFace (m.edge (contour m.toRootedMap k)) = _
  exact external_edge_contour (perimeter_pos m) k

theorem rerootDisk_perimeter (m : BMap) [Finite m.Dart] (k : ℕ) :
    (rerootDisk m k).perimeter = m.perimeter := by
  unfold RootedMap.perimeter
  rw [rerootDisk_external]
  rfl

theorem rerootDisk_boundary (m : BMap) [Finite m.Dart] (k : ℕ) :
    (rerootDisk m k).boundary = m.boundary.rotate k := by
  apply List.ext_getElem
  · rw [List.length_rotate, length_boundary, length_boundary, rerootDisk_perimeter]
  · intro j hj hj'
    rw [List.getElem_rotate, getElem_boundary]
    calc
      _ = contour m.toRootedMap (j + k) := by
        change (fun d => m.vertex.symm (m.edge d))^[j] (contour m.toRootedMap k) =
          contour m.toRootedMap (j + k)
        rw [contour, contour, Function.iterate_add_apply]
      _ = contour m.toRootedMap ((j + k) % m.boundary.length) := by
        rw [length_boundary, contour_mod (perimeter_pos m)]
      _ = _ := (getElem_boundary _).symm

/-- Rotate a disk so that its original root dart has any specified boundary
index. This allows a rooted test disk to fill any selected peeling slot. -/
theorem exists_rerootDisk_at_slot (m : BMap) [Finite m.Dart] {j : ℕ} (hj : j < m.perimeter) :
    ∃ k : ℕ, (rerootDisk m k).boundary[j]? = some m.root := by
  refine ⟨m.perimeter - j, ?_⟩
  rw [rerootDisk_boundary, List.getElem?_rotate (by rwa [length_boundary]), length_boundary,
    show (j + (m.perimeter - j)) % m.perimeter = 0 by rw [Nat.add_sub_of_le hj.le, Nat.mod_self]]
  have h0 : 0 < m.boundary.length := by simpa only [length_boundary] using perimeter_pos m
  have H := List.getElem?_eq_getElem (l := m.boundary) h0
  exact H.trans (congrArg some (getElem_boundary (T := m.toRootedMap) h0))

/-- A face-discovery disk, positioned with the prescribed half-degree at
the selected boundary slot, realizes that discovery in a finite completion
of the given history. -/
theorem exists_completion_discovery {m disk : BMap} [Finite m.Dart] [Finite disk.Dart]
    (A : EdgePeelingAlgorithm) {n : ℕ} {d : m.Dart} {cy : List m.Dart}
    (hd : A.next m (A.explore m n) = some d)
    (j : Fin (A.explore m n).holes.length) (hc : (A.explore m n).holes[j] = cy)
    {slot : ℕ} (hslot : cy[slot]? = some d) {x : disk.Dart}
    (hx : disk.boundary[slot]? = some x) {p k : ℕ} (hcy : cy.length = 2 * p)
    (hp : disk.perimeter = cy.length) (hinner : disk.leftFace x ≠ disk.externalFace)
    (hdeg : disk.faceDeg (disk.leftFace x) = 2 * (k + 1)) :
    ∃ u : BMap, Finite u.Dart ∧ u.perimeter = m.perimeter ∧
      (A.explore m n).Same (A.explore u n) ∧
      RealizedLetter (m := u) A n p (p + k) (.discovery k) := by
  obtain ⟨u, hu, hper, f, hf, g, hg⟩ :=
    exists_completion_with_slot_filling A n j (hp.trans (congrArg List.length hc).symm)
  let : Finite u.Dart := hu
  let e := A.explore m n
  let v := A.explore u n
  let b := across f d
  have hh : cy.map (across f) ∈ v.holes := by
    rw [hf.holes]
    exact List.mem_map_of_mem (hc ▸ List.getElem_mem j.isLt)
  have he : g x = b := by
    have H := congrArg (fun l : List u.Dart => l[slot]?) hg.1
    rw [hc, List.getElem?_map, List.getElem?_map, hslot, hx, Option.map_some, Option.map_some,
      Option.some.injEq] at H
    exact H
  have hnext := A.next_eq m u e v f (explore_reachable A m n) (explore_reachable A u n) hf
  rw [hd, Option.map_some] at hnext
  have hfront := frontier_of_reachable (perimeter_pos u) (explore_reachable A u n)
  have ⟨hinside, hperiod⟩ := fillingVia_face_period hg hinner
  rw [hc] at hinside
  have hn : u.leftFace b ∉ v.faces := by
    rw [← he]
    exact fun h => Set.disjoint_left.mp (hfront.inside_disjoint_faces hh) h hinside
  have hl : u.faceDeg (u.leftFace b) = 2 * (k + 1) := by
    rw [← he, faceDeg_eq_period, hperiod, ← faceDeg_eq_period, hdeg]
  obtain ⟨l, r, hr⟩ := List.append_of_mem hh
  refine ⟨u, hu, hper, ⟨f, hf⟩, RealizedLetter.discovery hnext hr ?_ hn ?_ hl⟩
  · exact List.mem_map_of_mem (List.mem_of_getElem? hslot)
  · simpa only [List.length_map] using hcy

/-- A disk positioned in the chosen slot and having the specified opposite
boundary dart realizes either oriented gluing in a finite completion. -/
theorem exists_completion_gluing {m disk : BMap} [Finite m.Dart] [Finite disk.Dart]
    (A : EdgePeelingAlgorithm) {n : ℕ} {d : m.Dart} {cy : List m.Dart}
    (hd : A.next m (A.explore m n) = some d)
    (j : Fin (A.explore m n).holes.length) (hc : (A.explore m n).holes[j] = cy)
    {slot : ℕ} (hslot : cy[slot]? = some d) {x : disk.Dart}
    (hx : disk.boundary[slot]? = some x) {a b : ℕ}
    (hp : disk.perimeter = cy.length) (hop : disk.edge x ∈ after x disk.boundary)
    (ha : (gluingFront x disk.boundary).length = 2 * a)
    (hb : (gluingBack x disk.boundary).length = 2 * b) :
    ∃ u : BMap, Finite u.Dart ∧ u.perimeter = m.perimeter ∧
      (A.explore m n).Same (A.explore u n) ∧
      RealizedLetter (m := u) A n (a + b + 1) a (.gluing b true) ∧
      RealizedLetter (m := u) A n (a + b + 1) b (.gluing a false) := by
  obtain ⟨u, hu, hper, f, hf, g, hg⟩ :=
    exists_completion_with_slot_filling A n j (hp.trans (congrArg List.length hc).symm)
  let : Finite u.Dart := hu
  let e := A.explore m n
  let v := A.explore u n
  let x' := across f d
  let cy' := cy.map (across f)
  have hc' : cy' ∈ v.holes := by
    rw [hf.holes]
    exact List.mem_map_of_mem (hc ▸ List.getElem_mem j.isLt)
  have hedge : disk.edge x ∈ disk.boundary := by
    have H := List.mem_cons_of_mem x hop
    rwa [cons_after (List.mem_of_getElem? hx), List.mem_rotate] at H
  have H := fillingVia_boundary_pair hg (List.mem_of_getElem? hx) hedge
  have hmap := hg.1
  rw [hc] at hmap
  have he : g x = x' := by
    have E := congrArg (fun l : List u.Dart => l[slot]?) hmap
    rw [List.getElem?_map, List.getElem?_map, hslot, hx, Option.map_some, Option.map_some,
      Option.some.injEq] at E
    exact E
  have hPair : g (disk.edge x) = u.edge x' := by rw [H.2.2, he]
  have hnext := A.next_eq m u e v f (explore_reachable A m n) (explore_reachable A u n) hf
  rw [hd, Option.map_some] at hnext
  have hfront := frontier_of_reachable (perimeter_pos u) (explore_reachable A u n)
  have hleft : u.leftFace x' ∈ v.faces := by
    have hx' := H.2.1
    rw [hc, he] at hx'
    have hh := hfront.valid.right_side cy' hc' (u.edge x') hx'
    change u.edge (u.edge x') ∈ v.sides at hh
    rw [u.edge_edge] at hh
    exact hh
  have hinj (z y : disk.Dart) (hz : z ∈ disk.boundary) (hy : y ∈ disk.boundary)
      (heq : g z = g y) : z = y := hg.2.2.1 (Or.inr hz) (Or.inr hy) heq
  have haf := after_map_on g (d := x) (cy := disk.boundary)
    (fun z hz => hinj z x hz (List.mem_of_getElem? hx))
  rw [hmap, he] at haf
  have hop' : u.edge x' ∈ after x' cy' := by
    rw [haf, ← hPair]
    exact List.mem_map_of_mem hop
  have hchop := chop_map_on g (disk.edge x) (after x disk.boundary) (fun z hz => by
    have Hz := List.mem_cons_of_mem x hz
    rw [cons_after (List.mem_of_getElem? hx), List.mem_rotate] at Hz
    exact hinj z _ Hz hedge)
  have ha' : (gluingFront x' cy').length = 2 * a := by
    unfold gluingFront
    rw [haf, ← hPair, hchop.1, List.length_map]
    exact ha
  have hb' : (gluingBack x' cy').length = 2 * b := by
    unfold gluingBack
    rw [haf, ← hPair, hchop.2, ← List.map_drop, List.length_map]
    exact hb
  obtain ⟨l, r, hr⟩ := List.append_of_mem hc'
  have hm' : x' ∈ cy' := List.mem_map_of_mem (List.mem_of_getElem? hslot)
  exact ⟨u, hu, hper, ⟨f, hf⟩, RealizedLetter.front hnext hr hm' hleft hop' ha' hb',
    RealizedLetter.back hnext hr hm' hleft hop' ha' hb'⟩

/-- Cyclically shifting the root of a disk keeps the arc following a specified
boundary dart. -/
theorem after_rerootDisk (m : BMap) [Finite m.Dart] (k : ℕ)
    {d : m.Dart} (hd : d ∈ m.boundary) :
    after (T := (rerootDisk m k).toRootedMap) d (rerootDisk m k).boundary =
      after d m.boundary := by
  let l := m.boundary
  have hh : d ∈ (rerootDisk m k).boundary := by rwa [rerootDisk_boundary, List.mem_rotate]
  have h₀ : l ~r d :: after d l := ⟨_, (cons_after hd).symm⟩
  have h₁ : l ~r d :: after (T := (rerootDisk m k).toRootedMap) d (rerootDisk m k).boundary := by
    rw [rerootDisk_boundary]
    have hm : d ∈ l.rotate k := List.mem_rotate.mpr hd
    exact (show l ~r l.rotate k from ⟨k, rfl⟩).trans ⟨_, (cons_after hm).symm⟩

  exact eq_of_rotated_cons (h₁.nodup_iff.mp (boundary_nodup (perimeter_pos m))) (h₁.symm.trans h₀)

theorem root_mem_boundary_bipartite (m : BMap) : m.root ∈ m.boundary :=
  (boundary_mem (perimeter_pos m) _).mpr rfl

end GrowthFragmentationMartingales.T68
