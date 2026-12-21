/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.StepGeometry
public import GrowthFragmentationMartingales.Proofs.P63.PointedGeometry

public section

open Set Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.InfBoltzmann

open P63

/-- The number of darts in a face is the period of its face rotation. -/
theorem faceDeg_eq_period (m : BMap) (d : m.Dart) :
    m.faceDeg (m.leftFace d) = minimalPeriod m.face d := by
  let S := {a | m.leftFace a = m.leftFace d}
  let f (i : Fin (minimalPeriod m.face d)) : S :=
    ⟨(m.face ^ i.val) d, face_pow_leftFace d i.val⟩
  have hf : Bijective f := by
    refine ⟨fun i j he => Fin.ext (orbit_injective d i.isLt j.isLt (congrArg Subtype.val he)), ?_⟩
    intro a
    obtain ⟨i, hi, he⟩ := exists_face_pow a.property
    exact ⟨⟨i, hi⟩, Subtype.ext he⟩
  change S.ncard = _
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_fin]

/-- Every dart at an internal vertex belongs to a glued edge, and
conversely. -/
theorem internalVertexSet_iff_glued {m : BMap} {e : WithHoles m.toRootedMap} {x : m.Vertex} :
    x ∈ internalVertexSet e ↔ ∀ d, m.origin d = x → IsGlued e d := by
  constructor
  · intro hx d hd
    exact ⟨(hx d hd).1, fun h => let ⟨c, hc, hh⟩ := List.mem_flatten.mp h; ((hx d hd).2 c hc).1 hh,
      fun h => let ⟨c, hc, hh⟩ := List.mem_flatten.mp h; ((hx d hd).2 c hc).2 hh⟩
  · intro hx d hd
    have h := hx d hd
    exact ⟨h.1, fun c hc => ⟨fun ha => h.2.1 (List.mem_flatten.mpr ⟨c, hc, ha⟩),
      fun ha => h.2.2 (List.mem_flatten.mpr ⟨c, hc, ha⟩)⟩⟩

/-- Discovering a face does not close either endpoint of the peeled edge,
so the set of internal vertices is unchanged. -/
theorem internalVertices_discovery {m : BMap} {e : WithHoles m.toRootedMap} [Finite m.Dart]
    (h : Frontier e) {c : List m.Dart} {d : m.Dart} (hc : c ∈ e.holes) (hd : d ∈ c)
    (hnew : d ∉ e.sides) : internalVertices (edgePeel e d) = internalVertices e := by
  have hs : internalVertexSet (edgePeel e d) = internalVertexSet e := by
    ext x
    simp only [internalVertexSet_iff_glued]
    refine ⟨?_, fun hx a ha => h.isGlued_peel d a (hx a ha)⟩
    intro hx a ha
    have hperiod : 1 < minimalPeriod m.face d := by
      obtain ⟨_, hp, _⟩ := exists_face_pow (m := m) (d := d) rfl
      obtain ⟨k, hk⟩ := m.even_degree d
      omega
    have hface : m.face d ≠ d := by
      intro he
      have hh : IsPeriodicPt m.face 1 d := by simpa [IsPeriodicPt, IsFixedPt] using he
      exact (not_le_of_gt hperiod) (hh.minimalPeriod_le Nat.one_pos)
    rcases glued_after_peel_cases h hc hd (hx a ha) with had | hae | hgl
    · subst a
      exfalso
      let g := m.face.symm d
      have hg : m.face g = d := m.face.apply_symm_apply d
      have hg' : g ≠ d := fun he => hface (he ▸ hg)
      have hleft : m.leftFace g = m.leftFace d := by
        rw [← leftFace_face g, hg]
      have hmem := opposite_mem_after_discovery hc hd hnew hleft hg'
      have horg : m.origin (m.edge g) = m.origin d := by
        rw [← hg]
        exact (K5Potential.origin_vertex (m.edge g)).symm
      exact (hx (m.edge g) (horg.trans ha)).2.1 hmem
    · subst a
      have hmem := opposite_mem_after_discovery hc hd hnew (leftFace_face d) hface
      exact ((hx (m.face d) ((K5Potential.origin_vertex (m.edge d)).trans ha)).2.2 hmem).elim
    · exact hgl
  exact congrArg Set.ncard hs

/-- Discovery multiplies the exploration weight by the weight of the
newly displayed face. -/
theorem tildeWeight_discovery {m : BMap} {e : WithHoles m.toRootedMap} [Finite m.Dart]
    (q : ℕ → ℝ≥0) (h : Frontier e) {d : m.Dart} (hd : d ∉ e.sides) :
    tildeWeight q (edgePeel e d) =
      (q (minimalPeriod m.face d / 2) : ℝ≥0∞) * tildeWeight q e := by
  let S : Set m.Face := {a | a ∈ e.faces ∧ a ≠ m.externalFace}
  let w (a : m.Face) : ℝ≥0∞ := q (m.faceDeg a / 2)
  have he : m.leftFace d ≠ m.externalFace := fun he => hd (show m.leftFace d ∈ e.faces by
    rw [he]; exact h.valid.external)
  have hS : {a : m.Face | a ∈ (edgePeel e d).faces ∧ a ≠ m.externalFace} = insert (m.leftFace d) S := by
    ext a
    constructor
    · rintro ⟨ha, ha'⟩
      rcases (show a = m.leftFace d ∨ a ∈ e.faces from ha) with rfl | hh
      · exact mem_insert _ _
      · exact Or.inr ⟨hh, ha'⟩
    · rintro (rfl | ha)
      · exact ⟨mem_insert _ _, he⟩
      · exact ⟨Or.inr ha.1, ha.2⟩
  let : Finite m.Face := inferInstanceAs (Finite (Quotient _))
  simp only [tildeWeight, ← finprod_subtype_eq_finprod_cond]
  change (∏ᶠ a : {a : m.Face | a ∈ (edgePeel e d).faces ∧ a ≠ m.externalFace}, w a) = _
  rw [hS]
  rw [finprod_set_coe_eq_finprod_mem, finprod_mem_insert w (fun hd' => hd hd'.1) S.toFinite]
  change w (m.leftFace d) * (∏ᶠ a ∈ S, w a) =
    _ * (∏ᶠ a : S, w a)
  rw [finprod_set_coe_eq_finprod_mem]
  simp only [w, faceDeg_eq_period]

/-- A discovery replaces one hole by one hole and increases its
perimeter by the new face degree minus two. -/
theorem discovery_perimeters {m : BMap} {e : WithHoles m.toRootedMap} {d : m.Dart}
    (hnew : d ∉ e.sides) :
    (edgePeel e d).holes.map List.length =
      e.holes.map (fun c => if d ∈ c then c.length + (minimalPeriod m.face d - 2) else c.length) := by
  change (e.holes.flatMap _).map List.length = _
  rw [List.map_flatMap, List.map_eq_flatMap]
  apply List.flatMap_congr
  intro c hc
  by_cases hd : d ∈ c
  · rw [ite_eq_left hd, ite_eq_left hd, peelHole, ite_eq_right (show m.leftFace d ∉ e.faces from hnew)]
    simp only [List.map_cons, List.map_nil, List.length_append, List.length_map, List.length_range]
    have hlen := congrArg List.length (cons_after hd)
    simp only [List.length_cons, List.length_rotate] at hlen
    obtain ⟨k, hk, _⟩ := exists_face_pow (m := m) (d := d) rfl
    obtain ⟨j, hj⟩ := m.even_degree d
    congr 1
    omega
  · simp only [ite_eq_right hd, List.map_cons, List.map_nil]

/-- The internal vertex count is bounded by the number of explored
darts, a quantity invariant under history isomorphism. -/
theorem internalVertices_le_sides {m : BMap} {e : WithHoles m.toRootedMap} [Finite m.Dart] :
    internalVertices e ≤ e.sides.ncard := by
  have hs : internalVertexSet e ⊆ m.origin '' e.sides := by
    intro x hx
    let d := Quotient.out x
    have hd : m.origin d = x := Quotient.out_eq x
    exact ⟨d, (hx d hd).1, hd⟩
  exact (Set.ncard_le_ncard hs).trans (Set.ncard_image_le (f := m.origin) (s := e.sides))

/-- The selected hole is the only one whose perimeter changes in a
discovery. -/
theorem discovery_hole_lengths {m : BMap} {e : WithHoles m.toRootedMap} {d : m.Dart}
    [Finite m.Dart] (h : Frontier e) (hnew : d ∉ e.sides)
    {i : Fin e.holes.length} (hi : d ∈ e.holes[i]) :
    ∃ hj : (edgePeel e d).holes.length = e.holes.length,
      ∀ j : Fin (edgePeel e d).holes.length,
        (edgePeel e d).holes[j].length =
          e.holes[(Fin.cast hj j)].length + if Fin.cast hj j = i then minimalPeriod m.face d - 2 else 0 := by
  have hh := discovery_perimeters hnew
  have hlen : (edgePeel e d).holes.length = e.holes.length := by
    simpa only [List.length_map] using congrArg List.length hh
  refine ⟨hlen, fun j => ?_⟩
  have heq := congrArg (fun l : List ℕ => l[j.val]?) hh
  rw [List.getElem?_map, List.getElem?_map,
    List.getElem?_eq_getElem j.isLt, List.getElem?_eq_getElem (show j.val < e.holes.length from (Fin.cast hlen j).isLt)] at heq
  simp only [Option.map_some, Option.some.injEq] at heq
  have hu : d ∈ e.holes[(Fin.cast hlen j)] ↔ Fin.cast hlen j = i := by
    refine ⟨fun hm => ?_, fun he => he.symm ▸ hi⟩
    rcases lt_trichotomy (Fin.cast hlen j) i with hl | he | hg
    · exact (List.disjoint_left.mp (h.holes_disjoint.rel_get_of_lt hl) hm hi).elim
    · exact he
    · exact (List.disjoint_left.mp (h.holes_disjoint.rel_get_of_lt hg) hi hm).elim
  change (edgePeel e d).holes[j.val].length = e.holes[j.val].length + _
  rw [heq]
  by_cases hj : Fin.cast hlen j = i
  · rw [ite_eq_left hj, ite_eq_left (show d ∈ e.holes[j.val] from hu.mpr hj)]
  · rw [ite_eq_right hj, ite_eq_right (show d ∉ e.holes[j.val] from hu.not.mpr hj), add_zero]

end GrowthFragmentationMartingales.InfBoltzmann
