/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.PeelingGeometry
public import PlanarMapsGrowthFragmentations.Counting.MapIso
public import PlanarMapsGrowthFragmentations.Peeling.PotentialInfinite
public import PlanarMapsGrowthFragmentations.Peeling.RegionsSplitFlow

@[expose] public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.P63

/-- An explored side is glued if neither orientation is on a hole frontier. -/
def IsGlued {m : RootedMap} (e : WithHoles m) (a : m.Dart) : Prop :=
  a ∈ e.sides ∧ a ∉ e.holes.flatten ∧ m.edge a ∉ e.holes.flatten

/-- A face step, or a step across an exposed edge that has already been glued. -/
def GluedStep {m : RootedMap} (e : WithHoles m) (a b : m.Dart) : Prop :=
  b = m.face a ∨ (b = m.edge a ∧ IsGlued e a)

/-- The ordered frontier consists of closed walks with globally distinct
darts. The explored sides are connected through faces and glued edges. -/
structure Frontier {m : RootedMap} (e : WithHoles m) : Prop where
  valid : PeelingD2.Valid e
  nodup : e.holes.flatten.Nodup
  closed : ∀ c ∈ e.holes, ∃ v, PeelingD2.Walk v c v
  connected : ∀ d ∈ e.sides, Relation.ReflTransGen (GluedStep e) (m.edge m.root) d

variable {m : BMap} {e : WithHoles m.toRootedMap}

theorem Frontier.holes_disjoint (h : Frontier e) : e.holes.Pairwise List.Disjoint :=
  (List.nodup_flatten.mp h.nodup).2

private theorem Frontier.face_potential [Finite m.Dart] (h : Frontier e) {c : List m.Dart}
    (hc : c ∈ e.holes) :
    ∃ φ : m.Face → ℚ,
      (∀ f ∈ e.faces, φ f = 0) ∧
        ∀ d, chainFlow c d = φ (m.leftFace d) - φ (m.leftFace (m.edge d)) := by
  have hn := (List.nodup_flatten.mp h.nodup).1 _ hc
  obtain ⟨ψ, hp⟩ := K5Potential.exists_facePotential_of_isFinitePlanar m.toRootedMap
    (Counting.finitePlanar_of_isPlanar m.planar) (chainFlow c) (K5Potential.chainFlow_alternating c)
    (K5Potential.divergence_chainFlow_of_closed_walk hn (h.valid.nonempty _ hc) (h.closed _ hc))
  let φ (f : m.Face) := ψ f - ψ m.externalFace
  have hφ (d : m.Dart) :
      chainFlow c d = φ (m.leftFace d) - φ (m.leftFace (m.edge d)) := by
    rw [hp, sub_sub_sub_cancel_right]
  refine ⟨φ, ?_, hφ⟩
  have hs (d : m.Dart) (hd : d ∈ e.sides) : φ (m.leftFace d) = 0 := by
    have H := h.connected d hd
    clear hd
    induction H with
    | refl => exact sub_self _
    | @tail a b _ hab ih =>
      rcases hab with rfl | ⟨rfl, _, hab⟩
      · simpa only [PeelingD2.leftFace_face] using ih
      · have ha : a ∉ c := fun ha => hab.1 (List.mem_flatten.mpr ⟨c, hc, ha⟩)
        have hb : m.edge a ∉ c := fun hb => hab.2 (List.mem_flatten.mpr ⟨c, hc, hb⟩)
        have hflow := hφ a
        rw [show chainFlow c a = 0 by simp [chainFlow, ha, hb], ih, zero_sub] at hflow
        exact (neg_eq_zero.mp hflow.symm)
  intro f hf
  have he : m.leftFace f.out = f := Quotient.out_eq f
  simpa only [he] using hs f.out (show m.leftFace f.out ∈ e.faces by rwa [he])

private theorem Frontier.potential_eq_inside [Finite m.Dart] (h : Frontier e) {c : List m.Dart}
    {φ : m.Face → ℚ} (hc : c ∈ e.holes) (hzero : ∀ f ∈ e.faces, φ f = 0)
    (hφ : ∀ d, chainFlow c d = φ (m.leftFace d) - φ (m.leftFace (m.edge d))) (f : m.Face) :
    φ f = indQ (f ∈ m.toRootedMap.inside c) := by
  have hins {f : m.Face} (hf : f ∈ m.toRootedMap.inside c) : φ f = 1 := by
    obtain ⟨a, ha, he, hpath⟩ := hf
    have hs : φ (m.leftFace (m.edge a)) = 0 := hzero _ (h.valid.right_side c hc a ha)
    have hstart := hφ a
    rw [show chainFlow c a = 1 by simp [chainFlow, ha, he], hs, sub_zero] at hstart
    induction hpath with
    | refl => exact hstart.symm
    | tail _ hstep ih =>
      obtain ⟨b, hb, hb', hb₁, hb₂⟩ := hstep
      have hf := hφ b
      rw [show chainFlow c b = 0 by simp [chainFlow, hb₁, hb₂], hb, hb', ih] at hf
      exact (sub_eq_zero.mp hf.symm).symm
  have hz (d : m.Dart) : φ (m.leftFace d) = 0 ∨ m.leftFace d ∈ m.toRootedMap.inside c := by
    apply dart_induction (a := m.edge m.root) (P := fun a =>
      φ (m.leftFace a) = 0 ∨ m.leftFace a ∈ m.toRootedMap.inside c)
      (Or.inl (hzero _ h.valid.external)) _ _ d
    · intro a ha
      by_cases hmem : a ∈ c
      · exact Or.inl (hzero _ (h.valid.right_side c hc a hmem))
      · by_cases hedge : m.edge a ∈ c
        · exact Or.inr ⟨m.edge a, hedge, by rwa [m.edge_edge], .refl⟩
        · rcases ha with ha | ⟨b, hb, hb', hpath⟩
          · left
            have hh := hφ a
            rw [show chainFlow c a = 0 by simp [chainFlow, hmem, hedge], ha, zero_sub] at hh
            exact neg_eq_zero.mp hh.symm
          · exact Or.inr ⟨b, hb, hb', hpath.tail ⟨a, rfl, rfl, hmem, hedge⟩⟩
    · intro a ha
      simpa only [PeelingD2.leftFace_face] using ha
  by_cases hf : f ∈ m.toRootedMap.inside c
  · rw [indQ_of hf, hins hf]
  · have hh := hz f.out
    have hout : m.leftFace f.out = f := Quotient.out_eq f
    rw [hout] at hh
    rw [indQ_of_not hf, hh.resolve_right hf]

/-- Every hole interior avoids the explored faces. -/
theorem Frontier.inside_disjoint_faces [Finite m.Dart] (h : Frontier e) {c : List m.Dart}
    (hc : c ∈ e.holes) : Disjoint e.faces (m.toRootedMap.inside c) :=
by
  obtain ⟨φ, hzero, hφ⟩ := h.face_potential hc
  apply disjoint_left.mpr
  intro f he hf
  have hh := h.potential_eq_inside hc hzero hφ f
  rw [hzero f he, indQ_of hf] at hh
  norm_num at hh

/-- An explored dart on a frontier has its opposite dart on that same
frontier. This is the geometric precondition of the splitting step. -/
theorem Frontier.opposite_mem [Finite m.Dart] (h : Frontier e) {c : List m.Dart}
    (hc : c ∈ e.holes) {d : m.Dart} (hd : d ∈ c) (he : d ∈ e.sides) :
    m.edge d ∈ c := by
  by_contra hn
  have hi : m.leftFace d ∈ m.toRootedMap.inside c := ⟨d, hd, hn, .refl⟩
  exact disjoint_left.mp (h.inside_disjoint_faces hc) he hi

/-- The signed boundary flow is the difference of the interior indicators
on its two incident faces. -/
theorem Frontier.chainFlow_inside [Finite m.Dart] (h : Frontier e) {c : List m.Dart}
    (hc : c ∈ e.holes) (d : m.Dart) :
    chainFlow c d = indQ (m.leftFace d ∈ m.toRootedMap.inside c) -
      indQ (m.leftFace (m.edge d) ∈ m.toRootedMap.inside c) :=
by
  obtain ⟨φ, hzero, hφ⟩ := h.face_potential hc
  rw [hφ, h.potential_eq_inside hc hzero hφ, h.potential_eq_inside hc hzero hφ]

/-- Dart-disjoint hole boundaries enclose disjoint sets of faces. -/
theorem Frontier.inside_disjoint [Finite m.Dart] (h : Frontier e) {c q : List m.Dart}
    (hc : c ∈ e.holes) (hq : q ∈ e.holes) (hd : c.Disjoint q) :
    Disjoint (m.toRootedMap.inside c) (m.toRootedMap.inside q) := by
  obtain ⟨φ, hzero, hφ⟩ := h.face_potential hq
  have hz {f : m.Face} (hf : f ∈ m.toRootedMap.inside c) : φ f = 0 := by
    obtain ⟨a, ha, ha', hpath⟩ := hf
    have ha₁ : a ∉ q := List.disjoint_left.mp hd ha
    have ha₂ : m.edge a ∉ q := by
      intro hm
      have he := h.valid.right_side q hq _ hm
      have hi : m.leftFace a ∈ m.toRootedMap.inside c := ⟨a, ha, ha', .refl⟩
      change m.leftFace (m.edge (m.edge a)) ∈ e.faces at he
      rw [m.edge_edge] at he
      exact disjoint_left.mp (h.inside_disjoint_faces hc) he hi
    have hstart := hφ a
    rw [show chainFlow q a = 0 by simp [chainFlow, ha₁, ha₂],
      hzero _ (h.valid.right_side c hc a ha), sub_zero] at hstart
    induction hpath with
    | refl => exact hstart.symm
    | tail hpath hstep ih =>
      obtain ⟨b, hb, hb', hb₁, hb₂⟩ := hstep
      have hi : m.leftFace b ∈ m.toRootedMap.inside c := ⟨a, ha, ha', hb ▸ hpath⟩
      have hi' : m.leftFace (m.edge b) ∈ m.toRootedMap.inside c :=
        ⟨a, ha, ha', hb' ▸ hpath.tail ⟨b, hb, hb', hb₁, hb₂⟩⟩
      have hbn : b ∉ q := fun hm =>
        disjoint_left.mp (h.inside_disjoint_faces hc) (h.valid.right_side q hq b hm) hi'
      have hbn' : m.edge b ∉ q := by
        intro hm
        have he := h.valid.right_side q hq _ hm
        change m.leftFace (m.edge (m.edge b)) ∈ e.faces at he
        rw [m.edge_edge] at he
        exact disjoint_left.mp (h.inside_disjoint_faces hc) he hi
      have hh := hφ b
      rw [show chainFlow q b = 0 by simp [chainFlow, hbn, hbn'], hb, hb', ih, zero_sub] at hh
      exact neg_eq_zero.mp hh.symm
  apply disjoint_left.mpr
  intro f hf hqf
  have hh := h.potential_eq_inside hq hzero hφ f
  rw [hz hf, indQ_of hqf] at hh
  norm_num at hh

end GrowthFragmentationMartingales.P63
