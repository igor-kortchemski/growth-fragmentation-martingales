/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Defs.Maps
public import PlanarMapsGrowthFragmentations.Counting.BGWTransport
public import PlanarMapsGrowthFragmentations.StageB.AnnulusContact
public import BGW.RandomMaps.ScoopLawAuxBase
public import BGW.RandomMaps.PlanarRotationComparison

@[expose] public section

open scoped ENNReal NNReal
open Function
open BGW.RandomMaps PlanarMapsGrowthFragmentations
open PlanarMapsGrowthFragmentations.Counting

namespace GrowthFragmentationMartingales.P61

/-- An isomorphism of rooted maps preserves the number of darts incident to each face. -/
theorem faceDeg_mapIso {M N : BMap} (e : MapIso M.toRootedMap N.toRootedMap) (f : M.Face) :
    M.faceDeg f = N.faceDeg (e.faces f) := by
  apply Nat.card_congr (e.darts.subtypeEquiv _)
  intro d
  change RootedMap.leftFace d = f ↔ RootedMap.leftFace (e.darts d) = e.faces f
  rw [← e.faces_leftFace, e.faces.apply_eq_iff_eq]

/-- The nonexternal-face weight is independent of the chosen representative. -/
theorem weight_eq_of_iso (q : ℕ → ℝ≥0) {M N : BMap} (h : M.Iso N) :
    M.weight q = N.weight q := by
  obtain ⟨f, hroot, hf⟩ := h
  let e : MapIso M.toRootedMap N.toRootedMap := ⟨f, hroot, fun d => (hf d).1, fun d => (hf d).2⟩
  let e' : {u : M.Face // u ≠ M.externalFace} ≃ {v : N.Face // v ≠ N.externalFace} :=
    e.faces.subtypeEquiv fun u => by rw [← e.faces_externalFace, e.faces.injective.ne_iff]
  classical
  simp only [BMap.weight, ← finprod_subtype_eq_finprod_cond]
  rw [← finprod_comp_equiv e']
  exact finprod_congr fun u => by
    change ((q (M.faceDeg u / 2) : ℝ≥0) : ℝ≥0∞) =
      (q (N.faceDeg (e.faces u) / 2) : ℝ≥0∞)
    rw [faceDeg_mapIso e]

/-- The size and perimeter constraints are preserved by rooted isomorphisms. -/
theorem mapClass_constraints_of_iso {M N : BMap} (h : M.Iso N) {ℓ n : ℕ}
    (hM : Finite M.Dart ∧ M.perimeter = 2 * ℓ ∧ Nat.card M.Vertex = n) :
    Finite N.Dart ∧ N.perimeter = 2 * ℓ ∧ Nat.card N.Vertex = n := by
  obtain ⟨f, hroot, hf⟩ := h
  let e : MapIso M.toRootedMap N.toRootedMap := ⟨f, hroot, fun d => (hf d).1, fun d => (hf d).2⟩
  exact ⟨haveI := hM.1; Finite.of_equiv _ e.darts, e.perimeter.symm.trans hM.2.1,
    (Nat.card_congr e.vertices).symm.trans hM.2.2⟩

theorem mapClass_out_constraints {ℓ n : ℕ} (x : mapClasses ℓ n) :
    let M := Quotient.out (x : Quotient BMap.isoSetoid)
    Finite M.Dart ∧ M.perimeter = 2 * ℓ ∧ Nat.card M.Vertex = n := by
  obtain ⟨M, hM, h⟩ := x.property
  exact mapClass_constraints_of_iso (Quotient.exact (h.trans (Quotient.out_eq _).symm)) hM

/-- The BDG/JS face permutation has the same convention as the project rotation. -/
theorem facePerm_eq_trans {m : ℕ} (R : BDGJSRotationSystem m) :
    facePerm R = R.edge.trans R.vertex := by
  let e := bipartitePlanarRotationEquiv m
  have he := bipartitePlanarRotationEquiv_apply_edge (e.symm R)
  have hv := bipartitePlanarRotationEquiv_apply_vertex (e.symm R)
  rw [e.apply_symm_apply] at he hv
  have hf := bipartitePlanarRotationEquiv_facePerm (e.symm R)
  rw [e.apply_symm_apply] at hf
  rw [hf, PlanarRotationSystem.facePerm, ← he, ← hv]

/-- View the underlying labelled rotation as a boundary map with the same root. -/
def rawBoundary {m : ℕ} (R : RawOrientedRootedMap m) : RawBoundaryMap m :=
  ⟨⟨R.rotation.edge, R.rotation.vertex, R.rotation.edge_involutive,
      R.rotation.edge_fixedPointFree, R.rotation.connected, R.rotation.genus_zero⟩, R.rootDart⟩

/-- In a vertex colouring that changes colour across edges, a face step changes colour as well. -/
private theorem even_face_period {m : ℕ} (R : BDGJSRotationSystem m) (d : Fin (2 * m)) :
    Even (Function.minimalPeriod (facePerm R) d) := by
  obtain ⟨colour, he, hv⟩ := R.bipartite
  have hface (x : Fin (2 * m)) : colour (facePerm R x) = !colour x := by
    rw [facePerm_eq_trans]
    change colour (R.vertex (R.edge x)) = _
    rw [hv, he]
  have hiter (n : ℕ) : colour ((facePerm R)^[n] d) =
      if Even n then colour d else !colour d := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', hface, ih]
      by_cases hn : Even n <;> simp [Nat.even_add_one, hn]
  have h := hiter (Function.minimalPeriod (facePerm R) d)
  have hperiod : (facePerm R)^[Function.minimalPeriod (facePerm R) d] d = d :=
    Function.isPeriodicPt_minimalPeriod (facePerm R) d
  rw [hperiod] at h
  by_contra hn
  rw [ite_eq_right hn] at h
  cases hc : colour d <;> simp [hc] at h

/-- A BGW rooted bipartite rotation system gives a project bipartite map. -/
def ofRawBipartite {m : ℕ} (R : RawOrientedRootedMap m) : BMap where
  toRootedMap := Enumeration.rawMap (rawBoundary R)
  planar r := ⟨_, Enumeration.rawMap_planar _, agreeUpTo_self _ r⟩
  face_finite d := by
    change {e : Fin (2 * m) | ((rawBoundary R).rotation.facePerm).SameCycle d e}.Finite
    exact Set.toFinite _
  even_degree d := by
    change Even (Function.minimalPeriod (R.rotation.edge.trans R.rotation.vertex) d)
    rw [← facePerm_eq_trans]
    exact even_face_period R.rotation d

/-- The weight of a raw bipartite map is BGW's filling weight, with the same external face. -/
theorem weight_ofRawBipartite {m : ℕ} (q : ℕ → ℝ≥0) (R : RawOrientedRootedMap m) :
    (ofRawBipartite R).weight q = (rawFillingWeight q (rawBoundary R) : ℝ≥0∞) := by
  classical
  change (∏ᶠ (f : OrbitClass (rawBoundary R).rotation.facePerm)
      (_ : f ≠ (rawBoundary R).externalFace),
      (q ((rawBoundary R).rotation.faceDegree f / 2) : ℝ≥0∞)) = _
  rw [finprod_cond_eq_prod_of_cond_iff _ (t := Finset.univ.erase (rawBoundary R).externalFace)]
  · rw [rawFillingWeight, ENNReal.ofNNReal_finsetProd]
    apply Finset.prod_congr rfl
    intro f _
    suffices Even ((rawBoundary R).rotation.faceDegree f) by simp [this]
    induction f using Quotient.inductionOn with
    | _ d =>
      change Even (Nat.card {e // orbit (R.rotation.edge.trans R.rotation.vertex) e =
        orbit (R.rotation.edge.trans R.rotation.vertex) d})
      rw [← facePerm_eq_trans]
      have he (e : Fin (2 * m)) : orbit (facePerm R.rotation) e =
          orbit (facePerm R.rotation) d ↔ (facePerm R.rotation).SameCycle d e :=
        ⟨fun h => (Quotient.exact h).symm, fun h => Quotient.sound h.symm⟩
      rw [Nat.card_congr (Equiv.subtypeEquivRight he), StageB.Corollary26.card_cycle]
      exact even_face_period R.rotation d
  · intro f
    simp

/-- The project carrier and BGW impose the same rooted dart isomorphism on raw bipartite maps. -/
theorem ofRawBipartite_iso_iff {m : ℕ} (R S : RawOrientedRootedMap m) :
    (ofRawBipartite R).Iso (ofRawBipartite S) ↔ RawOrientedRootedMapIso R S := by
  rw [OrientedRootedBipartiteMap.rawOrientedRootedMapIso_iff]
  constructor
  · rintro ⟨e, hr, h⟩
    exact ⟨e, fun d => (h d).1, fun d => (h d).2, hr⟩
  · rintro ⟨e, he, hv, hr⟩
    exact ⟨e, hr, fun d => ⟨he d, hv d⟩⟩

/-- The raw map represents the same perimeter and vertex count in the project quotient. -/
theorem rootedBipartiteClass_mem {m ℓ n : ℕ} (R : RawOrientedRootedMap m) :
    Quotient.mk BMap.isoSetoid (ofRawBipartite R) ∈ mapClasses ℓ n ↔
      (rawBoundary R).perimeter = 2 * ℓ ∧ Nat.card (OrbitClass R.rotation.vertex) = n := by
  let M := ofRawBipartite R
  have hp : M.perimeter = (rawBoundary R).perimeter :=
    Nat.card_congr (Equiv.subtypeEquivRight ((rawBoundary R).orbit_eq_externalFace_iff))
  have hv : Nat.card M.Vertex = Nat.card (OrbitClass R.rotation.vertex) := rfl
  change Quotient.mk BMap.isoSetoid M ∈ mapClasses ℓ n ↔ _
  constructor
  · rintro ⟨N, hN, h⟩
    have hM := mapClass_constraints_of_iso (Quotient.exact h) hN
    exact ⟨hp.symm.trans hM.2.1, hv.symm.trans hM.2.2⟩
  · rintro ⟨hperim, hvertices⟩
    refine ⟨M, ⟨?_, hp.trans hperim, hv.trans hvertices⟩, rfl⟩
    exact inferInstanceAs (Finite (Fin (2 * m)))

theorem rootedBipartiteClass_weight {m : ℕ} (q : ℕ → ℝ≥0)
    (R : RawOrientedRootedMap m) :
    (Quotient.out (Quotient.mk BMap.isoSetoid (ofRawBipartite R))).weight q =
      (rawFillingWeight q (rawBoundary R) : ℝ≥0∞) := by
  rw [← weight_ofRawBipartite]
  exact weight_eq_of_iso q (@Quotient.exact BMap BMap.isoSetoid _ _
    (Quotient.out_eq (Quotient.mk BMap.isoSetoid (ofRawBipartite R))))

/-- Pointing a size-`n` map multiplies its weight by `n`. Rooted isomorphism classes
are taken before choosing the vertex. -/
theorem sum_pointed_weights (q : ℕ → ℝ≥0) (ℓ n : ℕ) :
    (∑' v : Σ x : mapClasses ℓ n, (Quotient.out (x : Quotient BMap.isoSetoid)).Vertex,
      (Quotient.out (v.1 : Quotient BMap.isoSetoid)).weight q) =
      (n : ℝ≥0∞) * partW q ℓ n := by
  rw [ENNReal.tsum_sigma', partW, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro x
  let M := Quotient.out (x : Quotient BMap.isoSetoid)
  obtain ⟨hfinite, _, hcard⟩ := mapClass_out_constraints x
  let : Finite M.Dart := hfinite
  let : Finite M.Vertex := inferInstanceAs (Finite (Quotient _))
  let : Fintype M.Vertex := Fintype.ofFinite _
  rw [tsum_fintype]
  change ∑ _v : M.Vertex, M.weight q = (n : ℝ≥0∞) * M.weight q
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]

/-- Two rooted isomorphisms have the same action on darts. This allows fibre
counting with a fixed rooted representative. -/
theorem rooted_dartIso_unique {M N : RootedMap} (f g : MapIso M N) :
    f.darts = g.darts := by
  let e : Equiv.Perm M.Dart := f.darts.trans g.darts.symm
  have he (d : M.Dart) : g.darts (e d) = f.darts d := g.darts.apply_symm_apply _
  have hr : e M.root = M.root := by
    apply g.darts.injective
    rw [he, f.root, g.root]
  have hcomm (p : Equiv.Perm M.Dart) (hp : p ∈ Subgroup.closure {M.edge, M.vertex}) :
      Commute e p := by
    induction hp using Subgroup.closure_induction with
    | mem p hp =>
      rcases Set.mem_insert_iff.mp hp with rfl | hp
      · show e * M.edge = M.edge * e
        ext d
        apply g.darts.injective
        change g.darts (e (M.edge d)) = g.darts (M.edge (e d))
        rw [he, f.edge, g.edge, he]
      · have : p = M.vertex := Set.mem_singleton_iff.mp hp
        subst p
        show e * M.vertex = M.vertex * e
        ext d
        apply g.darts.injective
        change g.darts (e (M.vertex d)) = g.darts (M.vertex (e d))
        rw [he, f.vertex, g.vertex, he]
    | one => exact Commute.one_right e
    | mul x y _ _ hx hy => exact hx.mul_right hy
    | inv x _ hx => exact hx.inv_right
  ext d
  obtain ⟨p, hp, rfl⟩ := M.connected d
  have hd : e (p M.root) = p (e M.root) :=
    congrArg (fun σ : Equiv.Perm M.Dart => σ M.root) (hcomm p hp).eq
  rw [hr] at hd
  rw [← he, hd]

/-- Rotate to the chosen dart while keeping the distinguished vertex. -/
def rerootPointed {m : ℕ} (R : RawOrientedPointedMap m) (d : Fin (2 * m)) :
    RawOrientedPointedMap m := { R with rootDart := d }

/-- The degree of the face on the right of a dart of a raw pointed map. -/
noncomputable def rightDegree {m : ℕ} (R : RawOrientedPointedMap m) (d : Fin (2 * m)) : ℕ :=
  Nat.card {j : Fin (2 * m) //
    orbit (facePerm R.rotation) j = orbit (facePerm R.rotation) (R.rotation.edge d)}

/-- The selected corner becomes the new root, and the old root is retained as a marked dart.
The face constraint is on the selected corner before the swap and the root after the swap. -/
def rerootCornerEquiv (m ℓ : ℕ) :
    {x : RawOrientedPointedMap m × Fin (2 * m) // rightDegree x.1 x.2 = 2 * ℓ} ≃
      {x : RawOrientedPointedMap m × Fin (2 * m) // rightDegree x.1 x.1.rootDart = 2 * ℓ} where
  toFun x := ⟨(rerootPointed x.1.1 x.1.2, x.1.1.rootDart), x.2⟩
  invFun x := ⟨(rerootPointed x.1.1 x.1.2, x.1.1.rootDart), x.2⟩
  left_inv x := by rcases x with ⟨⟨⟨R, r, v⟩, d⟩, h⟩; rfl
  right_inv x := by rcases x with ⟨⟨⟨R, r, v⟩, d⟩, h⟩; rfl

/-- Root exchange identifies the face degree with the new map's perimeter. -/
theorem rerootPointed_perimeter {m : ℕ} (R : RawOrientedPointedMap m) (d : Fin (2 * m)) :
    (rawBoundary ⟨R.rotation, d⟩).perimeter = rightDegree R d := by
  rw [RawBoundaryMap.perimeter_eq_faceDegree]
  change Nat.card {j : Fin (2 * m) //
    orbit (R.rotation.edge.trans R.rotation.vertex) j =
      orbit (R.rotation.edge.trans R.rotation.vertex) (R.rotation.edge d)} = _
  rw [← facePerm_eq_trans]
  rfl

/-- An isomorphism preserving a root, a vertex, and one additional dart. -/
def DartMarkedIso {m : ℕ} (R S : RawOrientedPointedMap m) (d e : Fin (2 * m)) : Prop :=
  ∃ (f : Equiv.Perm (Fin (2 * m))),
    (∀ j, f (R.rotation.edge j) = S.rotation.edge (f j)) ∧
    (∀ j, f (R.rotation.vertex j) = S.rotation.vertex (f j)) ∧
    f R.rootDart = S.rootDart ∧ f d = e ∧
    (∀ ⦃j⦄, orbit R.rotation.vertex j = R.point → orbit S.rotation.vertex (f j) = S.point)

/-- Exchanging the marked dart and the root preserves simultaneous dart isomorphisms. -/
theorem rerootPointed_iso_iff {m : ℕ} (R S : RawOrientedPointedMap m) (d e : Fin (2 * m)) :
    DartMarkedIso R S d e ↔ DartMarkedIso (rerootPointed R d) (rerootPointed S e) R.rootDart S.rootDart := by
  constructor <;> rintro ⟨f, he, hv, h₁, h₂, hp⟩ <;> exact ⟨f, he, hv, h₂, h₁, hp⟩

end GrowthFragmentationMartingales.P61
