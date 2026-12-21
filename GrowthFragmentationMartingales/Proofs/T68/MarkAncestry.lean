/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.PointedCylinder

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.T68

set_option backward.isDefEq.respectTransparency false

theorem frontier_dart_before_or_new_face {m : BMap} {e : WithHoles m.toRootedMap}
    {d a : m.Dart} {q : List m.Dart}
    (hq : q ∈ (edgePeel e d).holes) (ha : a ∈ q) :
    (∃ c ∈ e.holes, a ∈ c) ∨ m.leftFace (m.edge a) = m.leftFace d ∧ m.leftFace d ∉ e.faces := by
  obtain ⟨c, hc, hq⟩ := List.mem_flatMap.mp hq
  by_cases hd : d ∈ c
  · rw [ite_eq_left hd] at hq
    have old {b : m.Dart} (hb : b ∈ after d c) : b ∈ c := by
      have hh := List.mem_cons_of_mem d hb
      rwa [cons_after hd, List.mem_rotate] at hh
    unfold peelHole at hq
    split at hq
    · have h := List.mem_flatten.mpr ⟨q, (List.mem_filter.mp hq).1, ha⟩
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at h
      have hh : a ∈ after d c := by
        rw [← List.takeWhile_append_dropWhile (p := fun x => decide (x ≠ m.edge d)) (l := after d c)]
        exact List.mem_append.mpr (h.imp_right List.mem_of_mem_drop)
      exact Or.inl ⟨c, hc, old hh⟩
    · next hn =>
      rw [List.mem_singleton] at hq
      rw [hq, List.mem_append] at ha
      rcases ha with ha | ha
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
        refine Or.inr ⟨?_, hn⟩
        rw [m.edge_edge]
        exact Quotient.sound (Equiv.Perm.sameCycle_pow_right.mpr (.refl _ _)).symm
      · exact Or.inl ⟨c, hc, old ha⟩
  · rw [ite_eq_right hd, List.mem_singleton] at hq
    exact Or.inl ⟨c, hc, hq ▸ ha⟩

/-- An explored internal vertex can never become a filling vertex again. -/
theorem internalVertexSet_explore_mono (A : EdgePeelingAlgorithm) (m : BMap) :
    Monotone fun n => internalVertexSet (A.explore m n) := by
  apply monotone_nat_of_le_succ
  intro i v hv
  rw [EdgePeelingAlgorithm.explore]
  split
  · rename_i d hd
    intro a ha
    obtain ⟨hleft, hnot⟩ := hv a ha
    have hright : m.leftFace (m.edge a) ∈ (A.explore m i).faces := by
      rw [← K5Potential.leftFace_vertex]
      exact (hv (m.vertex a) ((K5Potential.origin_vertex a).trans ha)).1
    refine ⟨Or.inr hleft, fun q hq => ⟨?_, ?_⟩⟩
    · intro hqa
      rcases frontier_dart_before_or_new_face hq hqa with ⟨c, hc, hm⟩ | ⟨he, hn⟩
      · exact (hnot c hc).1 hm
      · exact hn (he ▸ hright)
    · intro hqa
      rcases frontier_dart_before_or_new_face hq hqa with ⟨c, hc, hm⟩ | ⟨he, hn⟩
      · exact (hnot c hc).2 hm
      · rw [m.edge_edge] at he
        exact hn (he ▸ hleft)
  · exact hv

/-- At every earlier step some hole contains the terminal marked vertex. -/
theorem exists_pointed_hole_of_terminal (A : EdgePeelingAlgorithm) (p : PMap)
    [Finite p.map.Dart] {i n : ℕ} (hi : i ≤ n) {c : List p.map.Dart}
    (hc : c ∈ (A.explore p.map n).holes) (hm : p.pt ∈ fillingVertices c) :
    ∃ b ∈ (A.explore p.map i).holes, p.pt ∈ fillingVertices b := by
  have H (j : ℕ) := frontier_of_reachable (perimeter_pos p.map) (explore_reachable A p.map j)
  apply (not_internalVertexSet_iff (H i) p.pt).mp
  intro h
  exact (not_internalVertexSet_iff (H n) p.pt).mpr ⟨c, hc, hm⟩
    (internalVertexSet_explore_mono A p.map hi h)

/-- The filling vertex sets at a finite exploration frontier are disjoint. -/
theorem pointed_hole_unique (A : EdgePeelingAlgorithm) (p : PMap) [Finite p.map.Dart]
    (n : ℕ) {c b : List p.map.Dart} (hc : c ∈ (A.explore p.map n).holes)
    (hb : b ∈ (A.explore p.map n).holes)
    (hmc : p.pt ∈ fillingVertices c) (hmb : p.pt ∈ fillingVertices b) : c = b := by
  let e := A.explore p.map n
  let hr := explore_reachable A p.map n
  let F := frontier_of_reachable (perimeter_pos p.map) hr
  have hac : across (T := p.map.toRootedMap) id = id := by
    funext a
    exact p.map.edge_edge a
  have hf : IsIso id e e :=
    ⟨Set.bijOn_id _, rfl, fun _ _ => rfl, fun _ _ _ => rfl, by simp [hac]⟩
  have hfill (j : Fin e.holes.length) :
      ∃ y : allMapClasses (e.holes[j].length / 2),
        IsFilling (e.holes[j].map (across id)) (Quotient.out y.val).toRootedMap := by
    have hj : e.holes[j] ∈ e.holes := List.getElem_mem j.isLt
    obtain ⟨u, hfin, hu, hper⟩ := exists_finite_filling (perimeter_pos p.map) hr hj
    let : Finite u.Dart := hfin
    have hev := cutRootedMap_even_perimeter F hj
    rw [cutRootedMap_perimeter] at hev
    obtain ⟨k, hk⟩ := hev
    have hper' : u.perimeter = 2 * (e.holes[j].length / 2) := by omega
    let y : allMapClasses (e.holes[j].length / 2) :=
      ⟨Quotient.mk BMap.isoSetoid u, Set.mem_iUnion.mpr ⟨Nat.card u.Vertex, u,
        ⟨hfin, hper', rfl⟩, rfl⟩⟩
    obtain ⟨G⟩ := nonempty_mapIso (show (Quotient.out y.val).Iso u from
      Quotient.exact (Quotient.out_eq (Quotient.mk BMap.isoSetoid u)))
    exact ⟨y, by simpa only [hac, List.map_id] using filling_of_sourceIso G hu⟩
  choose y hy using hfill
  obtain ⟨V, hV⟩ := exists_pointed_fibre A n (y := y) ⟨id, hf, hy⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hc
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hb
  have H (k : Fin e.holes.length) (z : List p.map.Dart) (hz : e.holes[k] = z)
      (hm : p.pt ∈ fillingVertices z) :
      ∃ a : (Quotient.out (y k).val).Vertex, (V ⟨k, a⟩).val = p.pt := by
    have hget : (A.explore p.map n).holes[k.val]? = some z :=
      (List.getElem?_eq_getElem k.isLt).trans (congrArg some hz)
    obtain ⟨a, _, ha⟩ := (hV k Set.univ (by intro a b hab; simp) p.pt).mp
      ((pointedInHole_univ_iff A hget).mpr hm)
    exact ⟨a, ha⟩
  obtain ⟨a, ha⟩ := H i c hi hmc
  obtain ⟨a', ha'⟩ := H j b hj hmb
  have he := V.injective (Subtype.ext (ha.trans ha'.symm))
  exact hi.symm.trans ((congrArg (fun k : Fin e.holes.length => e.holes[k])
    (congrArg Sigma.fst he)).trans hj)

private theorem finite_explore_faces (A : EdgePeelingAlgorithm) (m : BMap) (i : ℕ) :
    (A.explore m i).faces.Finite := by
  induction i with
  | zero => exact Set.finite_singleton _
  | succ i ih =>
    rw [EdgePeelingAlgorithm.explore]
    split
    · exact ih.insert _
    · exact ih

/-- A terminal infinite filling entails an infinite filling at every
exploration time. The explored faces and lists of holes are finite. -/
theorem exists_infinite_hole_of_terminal (A : EdgePeelingAlgorithm) (m : BMap)
    (i : ℕ) {c : List m.Dart} (hm : (m.toRootedMap.inside c).Infinite) :
    ∃ b ∈ (A.explore m i).holes, (m.toRootedMap.inside b).Infinite := by
  by_contra! h
  have he := valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m i)
  have H : (⋃ b ∈ {b | b ∈ (A.explore m i).holes}, m.toRootedMap.inside b).Finite := by
    apply Set.Finite.biUnion (List.finite_toSet _)
    intro b hb
    exact h b hb
  apply hm
  apply ((finite_explore_faces A m i).union H).subset
  intro f _
  rcases face_covered he f with hf | ⟨b, hb, hf⟩
  · exact Or.inl hf
  · exact Or.inr (mem_iUnion₂.mpr ⟨b, hb, hf⟩)

end GrowthFragmentationMartingales.T68
