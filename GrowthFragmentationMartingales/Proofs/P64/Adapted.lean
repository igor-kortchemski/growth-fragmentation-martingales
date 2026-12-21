/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P64.LocalReplay
public import GrowthFragmentationMartingales.Proofs.P64.Area

public section

open MeasureTheory Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63
open WithHoles UIPT
open scoped NNReal Classical

namespace GrowthFragmentationMartingales.P64

section InternalVertices

variable {m u : RootedMap} {s : WithHoles m} {t : WithHoles u}
  {f : m.Dart → u.Dart} (hf : WithHoles.IsIso f s t) (hs : Valid s)

include hf hs in
private theorem across_mem_holes {d : m.Dart} (hd : m.edge d ∈ s.sides) :
    across f d ∈ t.holes.flatten ↔ d ∈ s.holes.flatten := by
  rw [hf.holes]
  constructor
  · intro hm
    obtain ⟨l, hl, hmem⟩ := List.mem_flatten.mp hm
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
    obtain ⟨a, ha, heq⟩ := List.mem_map.mp hmem
    have he : a = d := m.edge.injective
      (hf.bijOn.injOn (hs.right_side c hc a ha) hd (u.edge.injective heq))
    exact List.mem_flatten.mpr ⟨c, hc, he ▸ ha⟩
  · intro hm
    obtain ⟨c, hc, ha⟩ := List.mem_flatten.mp hm
    exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hc, List.mem_map_of_mem ha⟩

include hf hs in
private theorem glued_map_iff {d : m.Dart} (hd : d ∈ s.sides) :
    IsGlued t (f d) ↔ IsGlued s d := by
  have he : u.edge (f d) ∈ t.holes.flatten ↔ m.edge d ∈ s.holes.flatten := by
    simpa only [across, m.edge_edge] using
      (across_mem_holes hf hs (d := m.edge d) (by rwa [m.edge_edge]))
  have hboth (hh : m.edge d ∉ s.holes.flatten) :
      f d ∈ t.holes.flatten ↔ d ∈ s.holes.flatten := by
    have hed := hs.edge_mem_of_no_hole hd
      (fun c hc hdc => hh (List.mem_flatten.mpr ⟨c, hc, hdc⟩))
    have hmap := hf.edge d hd (fun c hc hdc => hh (List.mem_flatten.mpr ⟨c, hc, hdc⟩))
    simpa only [across, hmap, u.edge_edge] using across_mem_holes hf hs hed
  constructor
  · rintro ⟨_, h₁, h₂⟩
    exact ⟨hd, (hboth (he.not.mp h₂)).not.mp h₁, he.not.mp h₂⟩
  · rintro ⟨_, h₁, h₂⟩
    exact ⟨hf.bijOn.mapsTo hd, (hboth h₂).not.mpr h₁, he.not.mpr h₂⟩

include hf hs in
private theorem map_vertex_of_glued {d : m.Dart} (hd : IsGlued s d) :
    f (m.vertex d) = u.vertex (f d) := by
  have hn : ∀ c ∈ s.holes, m.edge d ∉ c :=
    fun c hc hm => hd.2.2 (List.mem_flatten.mpr ⟨c, hc, hm⟩)
  have he := hs.edge_mem_of_no_hole hd.1 hn
  have hv := hf.face (m.edge d) he
  change f (m.vertex (m.edge (m.edge d))) = u.vertex (u.edge (f (m.edge d))) at hv
  simpa only [m.edge_edge, hf.edge d hd.1 hn, u.edge_edge] using hv

private theorem sameVertex_exists_pow {a b : m.Dart} (h : m.vertex.SameCycle a b) :
    ∃ k : ℕ, (m.vertex ^ k) a = b := by
  let D := {d | m.vertex.SameCycle a d}
  have he : m.vertex.IsCycleOn D := by
    refine ⟨m.vertex.bijOn (fun d => Equiv.Perm.sameCycle_apply_right), ?_⟩
    exact fun _ ha _ hb => (show m.vertex.SameCycle a _ from ha).symm.trans hb
  exact he.exists_pow_eq' (m.locallyFinite a) (.refl _ _) h

private theorem origin_out (x : m.Vertex) : m.origin x.out = x :=
  Quotient.out_eq x

private theorem internal_iff_glued_pow {d : m.Dart} :
    m.origin d ∈ internalVertexSet s ↔ ∀ n : ℕ, IsGlued s ((m.vertex ^ n) d) := by
  constructor
  · intro h n
    have he : m.origin ((m.vertex ^ n) d) = m.origin d :=
      Quotient.sound (Equiv.Perm.sameCycle_pow_right.mpr (.refl _ _)).symm
    obtain ⟨h₁, h₂⟩ := h _ he
    exact ⟨h₁, fun hm => by
      obtain ⟨c, hc, hm⟩ := List.mem_flatten.mp hm
      exact (h₂ c hc).1 hm, fun hm => by
      obtain ⟨c, hc, hm⟩ := List.mem_flatten.mp hm
      exact (h₂ c hc).2 hm⟩
  · intro h a ha
    obtain ⟨n, rfl⟩ := sameVertex_exists_pow (show m.vertex.SameCycle d a from (Quotient.exact ha).symm)
    exact ⟨(h n).1, fun c hc => ⟨fun hm => (h n).2.1 (List.mem_flatten.mpr ⟨c, hc, hm⟩),
      fun hm => (h n).2.2 (List.mem_flatten.mpr ⟨c, hc, hm⟩)⟩⟩

include hf hs in
private theorem map_pow_of_internal {d : m.Dart} (hd : m.origin d ∈ internalVertexSet s)
    (n : ℕ) : f ((m.vertex ^ n) d) = (u.vertex ^ n) (f d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ' u.vertex, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      map_vertex_of_glued hf hs (internal_iff_glued_pow.mp hd n), ih]

include hf hs in
private theorem internal_map_iff {d : m.Dart} (hd : d ∈ s.sides) :
    u.origin (f d) ∈ internalVertexSet t ↔ m.origin d ∈ internalVertexSet s := by
  simp only [internal_iff_glued_pow]
  constructor
  · intro h n
    have hpair (k : ℕ) : IsGlued s ((m.vertex ^ k) d) ∧
        f ((m.vertex ^ k) d) = (u.vertex ^ k) (f d) := by
      induction k with
      | zero => exact ⟨(glued_map_iff hf hs hd).mp (h 0), rfl⟩
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        have hno : ∀ c ∈ s.holes, m.edge ((m.vertex ^ k) d) ∉ c :=
          fun c hc hm => ih.1.2.2 (List.mem_flatten.mpr ⟨c, hc, hm⟩)
        have hv : m.vertex ((m.vertex ^ k) d) ∈ s.sides := by
          have hh := face_mem_sides.mpr (hs.edge_mem_of_no_hole ih.1.1 hno)
          change m.vertex (m.edge (m.edge ((m.vertex ^ k) d))) ∈ s.sides at hh
          simpa only [m.edge_edge] using hh
        have he : f (m.vertex ((m.vertex ^ k) d)) = (u.vertex ^ (k + 1)) (f d) := by
          rw [map_vertex_of_glued hf hs ih.1, ih.2, pow_succ', Equiv.Perm.mul_apply]
        exact ⟨(glued_map_iff hf hs hv).mp (he ▸ h (k + 1)), he⟩
    exact (hpair n).1
  · intro h n
    have he := map_pow_of_internal hf hs (internal_iff_glued_pow.mpr h) n
    rw [← he]
    exact (glued_map_iff hf hs (h n).1).mpr (h n)

include hf hs in
/-- An explored-state isomorphism preserves the number of internal vertices. -/
theorem internalVertices_eq_of_isIso : internalVertices s = internalVertices t := by
  let g (x : internalVertexSet s) : internalVertexSet t :=
    ⟨u.origin (f x.val.out), (internal_map_iff hf hs (x.property _ (origin_out x.val)).1).mpr
      ((origin_out x.val).symm ▸ x.property)⟩
  apply Nat.card_congr (Equiv.ofBijective g ⟨?_, ?_⟩)
  · intro x y he
    have hx : m.origin x.val.out ∈ internalVertexSet s := (origin_out x.val).symm ▸ x.property
    have hh : u.vertex.SameCycle (f x.val.out) (f y.val.out) :=
      Quotient.exact (congrArg Subtype.val he)
    obtain ⟨k, hk⟩ := sameVertex_exists_pow hh
    have hp : (m.vertex ^ k) x.val.out = y.val.out := hf.bijOn.injOn
      (internal_iff_glued_pow.mp hx k).1 (y.property _ (origin_out y.val)).1
      ((map_pow_of_internal hf hs hx k).trans hk)
    apply Subtype.ext
    have hpow : m.origin x.val.out = m.origin ((m.vertex ^ k) x.val.out) :=
      Quotient.sound (Equiv.Perm.sameCycle_pow_right.mpr (.refl _ _))
    have hxy := hpow.trans (congrArg m.origin hp)
    simpa only [origin_out] using hxy
  · intro y
    obtain ⟨d, hd, he⟩ := hf.bijOn.surjOn (y.property y.val.out (Quotient.out_eq _)).1
    have hy : u.origin (f d) ∈ internalVertexSet t := he.symm ▸ ((origin_out y.val).symm ▸ y.property)
    have hx := (internal_map_iff hf hs hd).mp hy
    refine ⟨⟨m.origin d, hx⟩, Subtype.ext ?_⟩
    have hh : m.vertex.SameCycle d (m.origin d).out := Quotient.exact (origin_out (m.origin d)).symm
    obtain ⟨k, hk⟩ := sameVertex_exists_pow hh
    change u.origin (f (m.origin d).out) = y.val
    rw [← hk, map_pow_of_internal hf hs hx, he]
    exact (Quotient.sound (Equiv.Perm.sameCycle_pow_right.mpr (.refl _ _))).symm.trans
      (origin_out y.val)

end InternalVertices

/-- The area observable depends only on the explored state. -/
theorem areaMart_eq_of_same (A : EdgePeelingAlgorithm) (q : ℕ → ℝ≥0) (γ : ℝ)
    {m u : BMap} {n : ℕ} (h : (A.explore m n).Same (A.explore u n)) :
    A.areaMart q γ n m = A.areaMart q γ n u := by
  obtain ⟨f, hf⟩ := h
  have hs := valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m n)
  have he := congrArg (fun l : List ℕ => l.map (fun k => fDown q γ (k / 2)))
    (same_perimeters ⟨f, hf⟩)
  unfold EdgePeelingAlgorithm.areaMart
  rw [internalVertices_eq_of_isIso hf hs]
  congr 1
  simpa only [List.map_map, Function.comp_def] using congrArg List.sum he

private theorem measurableSet_of_locally_invariant {S : Set BMap}
    (hS : ∀ m ∈ S, ∃ r, ∀ u : BMap, m.toRootedMap.AgreeUpTo r u.toRootedMap → u ∈ S) :
    MeasurableSet S := by
  let D (r : ℕ) := {m : BMap | ∀ u : BMap, m.toRootedMap.AgreeUpTo r u.toRootedMap → u ∈ S}
  have hD (r : ℕ) : MeasurableSet (D r) := by
    apply measurableSet_of_ball_invariant r
    intro m u h
    let e := agreeUpTo_equivalence r
    exact ⟨fun hm v hv => hm v (e.trans h hv), fun hu v hv => hu v (e.trans (e.symm h) hv)⟩
  have he : S = ⋃ r, D r := Set.ext fun m => ⟨fun hm =>
    mem_iUnion.mpr (hS m hm), fun hm => by
    obtain ⟨r, hr⟩ := mem_iUnion.mp hm
    exact hr m ((agreeUpTo_equivalence r).refl _)⟩
  rw [he]
  exact MeasurableSet.iUnion hD

/-- An observable constant on explored-state isomorphism classes
is measurable at that time. -/
theorem measurable_of_explore_same (A : EdgePeelingAlgorithm) (n : ℕ) {α : Type*}
    [MeasurableSpace α] (g : BMap → α)
    (hg : ∀ m u : BMap, (A.explore m n).Same (A.explore u n) → g m = g u) :
    Measurable[A.filtration n] g := by
  intro B _
  refine ⟨measurableSet_of_locally_invariant ?_, fun m u hu => by
    change g m ∈ B ↔ g u ∈ B
    rw [hg m u (hu n le_rfl)]⟩
  intro m hm
  obtain ⟨r, hr⟩ := exists_radius_explore_same A m n
  refine ⟨r, fun u hu => ?_⟩
  change g u ∈ B
  rw [← hg m u (hr u hu)]
  exact hm

/-- A real observable constant on explored-state isomorphism classes
is strongly measurable at that time. -/
theorem stronglyMeasurable_of_explore_same (A : EdgePeelingAlgorithm) (n : ℕ) (g : BMap → ℝ)
    (hg : ∀ m u : BMap, (A.explore m n).Same (A.explore u n) → g m = g u) :
    StronglyMeasurable[A.filtration n] g :=
  (measurable_of_explore_same A n g hg).stronglyMeasurable

theorem stronglyAdapted_cycleMart (A : EdgePeelingAlgorithm) (q : ℕ → ℝ≥0) (γ : ℝ) :
    StronglyAdapted A.filtration (A.cycleMart q γ) :=
  fun n => stronglyMeasurable_of_explore_same A n _ fun _ _ => cycleMart_eq_of_same A q γ

theorem stronglyAdapted_areaMart (A : EdgePeelingAlgorithm) (q : ℕ → ℝ≥0) (γ : ℝ) :
    StronglyAdapted A.filtration (A.areaMart q γ) :=
  fun n => stronglyMeasurable_of_explore_same A n _ fun _ _ => areaMart_eq_of_same A q γ

theorem martingale_areaMart {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (A : EdgePeelingAlgorithm) :
    Martingale (A.areaMart q γ) A.filtration (boltzmannLaw q ℓ) :=
  ⟨stronglyAdapted_areaMart A q γ, fun _ _ hij => condExp_areaMart hq hℓ A hij⟩

end GrowthFragmentationMartingales.P64
