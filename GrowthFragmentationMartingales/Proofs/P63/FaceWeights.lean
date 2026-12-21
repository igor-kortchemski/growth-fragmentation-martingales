/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.Frontier

@[expose] public section

open Function Set PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P63

/-- All oriented sides of the faces in a set. -/
def faceSides {m : RootedMap} (s : Set m.Face) : Set m.Dart :=
  RootedMap.leftFace ⁻¹' s

private theorem leftFace_apply {m : RootedMap} (d : m.Dart) :
    m.leftFace (m.face d) = m.leftFace d :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_right.mpr (.refl _ _)).symm

private theorem leftFace_zpow {m : RootedMap} (d : m.Dart) (n : ℤ) :
    m.leftFace ((m.face ^ n) d) = m.leftFace d :=
  Quotient.sound (show m.face.SameCycle d ((m.face ^ n) d) from ⟨n, rfl⟩).symm

private theorem map_face_zpow {m u : RootedMap} {s : Set u.Face} {g : u.Dart → m.Dart}
    (hface : ∀ d ∈ faceSides s, g (u.face d) = m.face (g d))
    {d : u.Dart} (hd : d ∈ faceSides s) (n : ℤ) :
    g ((u.face ^ n) d) = (m.face ^ n) (g d) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by omega, zpow_add, zpow_add, zpow_one, zpow_one]
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hface, ih]
    simpa only [faceSides, mem_preimage, leftFace_zpow] using hd
  | pred n ih =>
    apply m.face.injective
    rw [← hface]
    · have hp {α : Type} (p : Equiv.Perm α) :
          p * p ^ (-(n : ℤ) - 1) = p ^ (-(n : ℤ)) := by
        calc
          _ = p ^ (1 : ℤ) * p ^ (-(n : ℤ) - 1) := by rw [zpow_one]
          _ = _ := by rw [← zpow_add, show 1 + (-(n : ℤ) - 1) = -(n : ℤ) by omega]
      simpa only [← Equiv.Perm.mul_apply, hp] using ih
    · simpa only [faceSides, mem_preimage, leftFace_zpow] using hd

private theorem leftFace_eq_iff {m u : RootedMap} {s : Set u.Face} {g : u.Dart → m.Dart}
    (hinj : InjOn g (faceSides s))
    (hface : ∀ d ∈ faceSides s, g (u.face d) = m.face (g d))
    {a b : u.Dart} (ha : a ∈ faceSides s) (hb : b ∈ faceSides s) :
    u.leftFace a = u.leftFace b ↔ m.leftFace (g a) = m.leftFace (g b) := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Quotient.exact h
    rw [← hn, map_face_zpow hface ha, leftFace_zpow]
  · intro h
    obtain ⟨n, hn⟩ := Quotient.exact h
    have hab : (u.face ^ n) a = b :=
      hinj (by simpa only [faceSides, mem_preimage, leftFace_zpow] using ha) hb
        ((map_face_zpow hface ha n).trans hn)
    rw [← hab, leftFace_zpow]

/-- A bijection of two sets of face sides that commutes with the face step
preserves the face classes and their degrees. -/
theorem faceEquiv_of_sides {m u : BMap} {s : Set u.Face} {t : Set m.Face}
    {g : u.Dart → m.Dart} (hg : BijOn g (faceSides s) (faceSides t))
    (hface : ∀ d ∈ faceSides s, g (u.face d) = m.face (g d)) :
    ∃ E : s ≃ t, ∀ f : s, u.faceDeg f = m.faceDeg (E f) := by
  classical
  have rep (f : u.Face) : u.leftFace f.out = f := Quotient.out_eq f
  have hrep (f : s) : f.val.out ∈ faceSides s := by
    change u.leftFace f.val.out ∈ s
    rw [rep]
    exact f.property
  let F : s → t := fun f => ⟨m.leftFace (g f.val.out), hg.mapsTo (hrep f)⟩
  have hF {d : u.Dart} (hd : d ∈ faceSides s) :
      F ⟨u.leftFace d, hd⟩ = ⟨m.leftFace (g d), hg.mapsTo hd⟩ := by
    apply Subtype.ext
    apply (leftFace_eq_iff hg.injOn hface (hrep _) hd).mp
    exact rep _
  have hbij : Bijective F := by
    constructor
    · intro a b h
      apply Subtype.ext
      rw [← rep a.val, ← rep b.val]
      exact (leftFace_eq_iff hg.injOn hface (hrep a) (hrep b)).mpr (congrArg Subtype.val h)
    · intro b
      have hb : m.leftFace b.val.out = b.val := Quotient.out_eq _
      have hbt : b.val.out ∈ faceSides t := by
        change m.leftFace b.val.out ∈ t
        rw [hb]
        exact b.property
      obtain ⟨d, hd, he⟩ := hg.surjOn hbt
      refine ⟨⟨u.leftFace d, hd⟩, ?_⟩
      rw [hF hd]
      exact Subtype.ext ((congrArg RootedMap.leftFace he).trans hb)
  refine ⟨Equiv.ofBijective F hbij, fun f => ?_⟩
  apply Set.BijOn.ncard_eq (f := g)
  change BijOn g {d | u.leftFace d = f.val} {d | m.leftFace d = m.leftFace (g f.val.out)}
  refine ⟨?_, hg.injOn.mono ?_, ?_⟩
  · intro d hd
    have hds : d ∈ faceSides s := by
      change u.leftFace d ∈ s
      rw [show u.leftFace d = f.val from hd]
      exact f.property
    exact (leftFace_eq_iff hg.injOn hface hds (hrep f)).mp (hd.trans (rep _).symm)
  · intro d hd
    change u.leftFace d ∈ s
    rw [show u.leftFace d = f.val from hd]
    exact f.property
  · intro d hd
    have hdt : d ∈ faceSides t := by
      change m.leftFace d ∈ t
      rw [show m.leftFace d = m.leftFace (g f.val.out) from hd]
      exact hg.mapsTo (hrep f)
    obtain ⟨a, ha, he⟩ := hg.surjOn hdt
    refine ⟨a, ?_, he⟩
    exact ((leftFace_eq_iff hg.injOn hface ha (hrep f)).mpr
      ((congrArg RootedMap.leftFace he).trans hd)).trans (rep _)

/-- The face-side bijection from a filling preserves its inner face weights. -/
theorem filling_weight (q : ℕ → ℝ≥0) {m u : BMap} {c : List m.Dart}
    (h : IsFilling c u.toRootedMap) :
    u.weight q = ∏ᶠ (f : m.Face) (_ : f ∈ m.toRootedMap.inside c),
      (q (m.faceDeg f / 2) : ℝ≥0∞) := by
  classical
  obtain ⟨g, _, hbij, _, hface, _⟩ := h
  obtain ⟨E, hE⟩ := faceEquiv_of_sides
    (s := {f | f ≠ u.externalFace}) (t := m.toRootedMap.inside c) hbij hface
  simp only [BMap.weight, ← finprod_subtype_eq_finprod_cond]
  rw [← finprod_comp_equiv E]
  exact finprod_congr fun f => by rw [hE f]

/-- The weight of a finite map factors over the explored faces and its
fillings once the hole interiors are disjoint and avoid explored faces. -/
theorem weight_factorization (q : ℕ → ℝ≥0) {m : BMap} [Finite m.Dart]
    (e : WithHoles m.toRootedMap) (hv : PeelingD2.Valid e) (u : Fin e.holes.length → BMap)
    (hfill : ∀ i, IsFilling e.holes[i] (u i).toRootedMap)
    (hdisj : Pairwise (Disjoint on fun i : Fin e.holes.length =>
      m.toRootedMap.inside e.holes[i]))
    (hout : ∀ i : Fin e.holes.length, Disjoint e.faces (m.toRootedMap.inside e.holes[i])) :
    m.weight q = tildeWeight q e * ∏ i, (u i).weight q := by
  classical
  have : Finite m.Face := inferInstanceAs (Finite (Quotient _))
  let s : Set m.Face := {f | f ∈ e.faces ∧ f ≠ m.externalFace}
  let t : Set m.Face := ⋃ i : Fin e.holes.length, m.toRootedMap.inside e.holes[i]
  have hcover : {f | f ≠ m.externalFace} = s ∪ t := by
    ext f
    constructor
    · intro hf
      rcases face_covered hv f with he | ⟨c, hc, hinside⟩
      · exact Or.inl ⟨he, hf⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        exact Or.inr (mem_iUnion.mpr ⟨⟨i, hi⟩, hinside⟩)
    · rintro (hf | hf)
      · exact hf.2
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hf
        intro he
        exact disjoint_left.mp (hout i) (show f ∈ e.faces by rw [he]; exact hv.external) hi
  have hst : Disjoint s t := by
    apply disjoint_left.mpr
    intro f hf ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    exact disjoint_left.mp (hout i) hf.1 hi
  change (∏ᶠ f ∈ {f | f ≠ m.externalFace}, (q (m.faceDeg f / 2) : ℝ≥0∞)) = _
  rw [hcover, finprod_mem_union hst (Set.toFinite _) (Set.toFinite _)]
  change tildeWeight q e * (∏ᶠ f ∈ t, (q (m.faceDeg f / 2) : ℝ≥0∞)) = _
  have hprod :
      (∏ᶠ i : Fin e.holes.length, ∏ᶠ f ∈ m.toRootedMap.inside e.holes[i],
        (q (m.faceDeg f / 2) : ℝ≥0∞)) = ∏ i, (u i).weight q := by
    rw [finprod_eq_prod_of_fintype]
    exact Finset.prod_congr rfl fun i _ => (filling_weight q (hfill i)).symm
  rw [show t = ⋃ i : Fin e.holes.length, m.toRootedMap.inside e.holes[i] from rfl,
    finprod_mem_iUnion hdisj (fun _ => Set.toFinite _), hprod]

/-- The explored weight depends only on the rooted map with ordered holes. -/
theorem tildeWeight_same (q : ℕ → ℝ≥0) {m u : BMap}
    {e : WithHoles u.toRootedMap} {e' : WithHoles m.toRootedMap}
    (hroot : u.externalFace ∈ e.faces) (h : e.Same e') :
    tildeWeight q e = tildeWeight q e' := by
  classical
  obtain ⟨g, hg⟩ := h
  have hr : u.edge u.root ∈ faceSides e.faces := hroot
  have hext {d : u.Dart} (hd : d ∈ faceSides e.faces) :
      u.leftFace d = u.externalFace ↔ m.leftFace (g d) = m.externalFace := by
    simpa only [hg.root, RootedMap.externalFace] using
      leftFace_eq_iff hg.bijOn.injOn hg.face hd hr
  let s : Set u.Face := {f | f ∈ e.faces ∧ f ≠ u.externalFace}
  let t : Set m.Face := {f | f ∈ e'.faces ∧ f ≠ m.externalFace}
  have hbij : BijOn g (faceSides s) (faceSides t) := by
    refine ⟨?_, hg.bijOn.injOn.mono (fun _ hd => hd.1), ?_⟩
    · intro d hd
      exact ⟨hg.bijOn.mapsTo hd.1, (hext hd.1).not.mp hd.2⟩
    · intro d hd
      obtain ⟨a, ha, rfl⟩ := hg.bijOn.surjOn hd.1
      exact ⟨a, ⟨ha, (hext ha).not.mpr hd.2⟩, rfl⟩
  obtain ⟨E, hE⟩ := faceEquiv_of_sides hbij fun d hd => hg.face d hd.1
  simp only [tildeWeight, ← finprod_subtype_eq_finprod_cond]
  change (∏ᶠ f : s, (q (u.faceDeg f / 2) : ℝ≥0∞)) =
    ∏ᶠ f : t, (q (m.faceDeg f / 2) : ℝ≥0∞)
  rw [← finprod_comp_equiv E]
  exact finprod_congr fun f => by rw [hE f]

/-- For a reachable finite map, the geometric partition hypotheses of the
weight factorization follow from reachability. -/
theorem weight_factorization_of_reachable (q : ℕ → ℝ≥0) {m : BMap} [Finite m.Dart]
    (hp : 0 < m.perimeter) {e : WithHoles m.toRootedMap} (he : EdgeReachable e)
    (u : Fin e.holes.length → BMap)
    (hfill : ∀ i, IsFilling e.holes[i] (u i).toRootedMap) :
    m.weight q = tildeWeight q e * ∏ i, (u i).weight q := by
  have h := frontier_of_reachable hp he
  exact weight_factorization q e h.valid u hfill h.pairwise_inside
    (fun i => h.inside_disjoint_faces (List.getElem_mem i.isLt))

end GrowthFragmentationMartingales.P63
