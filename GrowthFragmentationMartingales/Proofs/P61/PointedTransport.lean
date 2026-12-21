/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P61.MarkedMaps

@[expose] public section

open BGW.RandomMaps PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.Counting
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P61

/-- Forget the point and view the result as a project isomorphism class. -/
noncomputable def projectClass {m : ℕ} (M : OrientedRootedPointedBipartiteMap m) :
    Quotient BMap.isoSetoid :=
  let R := pointedRep M
  Quotient.mk BMap.isoSetoid (ofRawBipartite ⟨R.rotation, R.rootDart⟩)

theorem projectClass_ofRaw {m : ℕ} (R : RawOrientedPointedMap m) :
    projectClass (OrientedRootedPointedBipartiteMap.ofRaw R) =
      Quotient.mk BMap.isoSetoid (ofRawBipartite ⟨R.rotation, R.rootDart⟩) := by
  obtain ⟨he, hv, hr, _⟩ := toPointedRep_spec R
  have h : (ofRawBipartite ⟨R.rotation, R.rootDart⟩).Iso
      (ofRawBipartite ⟨(pointedRep (OrientedRootedPointedBipartiteMap.ofRaw R)).rotation,
        (pointedRep (OrientedRootedPointedBipartiteMap.ofRaw R)).rootDart⟩) :=
    ⟨toPointedRep R, hr, fun d => ⟨he d, hv d⟩⟩
  exact (@Quotient.sound BMap BMap.isoSetoid _ _ h).symm

/-- The project vertex count is intrinsic to the pointed rotation. -/
theorem projectClass_vertices {m : ℕ} (M : OrientedRootedPointedBipartiteMap m) :
    Nat.card (Quotient.out (projectClass M)).Vertex = pointedVertices M := by
  let R := pointedRep M
  let P := ofRawBipartite ⟨R.rotation, R.rootDart⟩
  have h : (Quotient.out (projectClass M)).Iso P := Quotient.exact (Quotient.out_eq (projectClass M))
  obtain ⟨f, hr, hf⟩ := h
  exact Nat.card_congr (MapIso.vertices
    (T := (Quotient.out (projectClass M)).toRootedMap) (U := P.toRootedMap)
    ⟨f, hr, fun d => (hf d).1, fun d => (hf d).2⟩)

theorem projectClass_card_dart {m : ℕ} (M : OrientedRootedPointedBipartiteMap m) :
    Finite (Quotient.out (projectClass M)).Dart ∧ Nat.card (Quotient.out (projectClass M)).Dart = 2 * m := by
  let R := pointedRep M
  let P := ofRawBipartite ⟨R.rotation, R.rootDart⟩
  have h : (Quotient.out (projectClass M)).Iso P := Quotient.exact (Quotient.out_eq (projectClass M))
  obtain ⟨f, _, _⟩ := h
  exact ⟨Finite.of_equiv (Fin (2 * m)) f.symm, (Nat.card_congr f).trans (Nat.card_fin _)⟩

/-- The fibre for adding a distinguished vertex is equivalent to the vertex set.
Root preservation prevents different points on the same representative from coalescing. -/
noncomputable def projectClass_fiber {m : ℕ} (R : RawOrientedRootedMap m) :
    OrbitClass R.rotation.vertex ≃
      {M : OrientedRootedPointedBipartiteMap m //
        projectClass M = Quotient.mk BMap.isoSetoid (ofRawBipartite R)} := by
  let g (v : OrbitClass R.rotation.vertex) : OrientedRootedPointedBipartiteMap m :=
    OrientedRootedPointedBipartiteMap.ofRaw ⟨R.rotation, R.rootDart, v⟩
  let f (v : OrbitClass R.rotation.vertex) :
      {M : OrientedRootedPointedBipartiteMap m //
        projectClass M = Quotient.mk BMap.isoSetoid (ofRawBipartite R)} :=
    ⟨g v, projectClass_ofRaw ⟨R.rotation, R.rootDart, v⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro v w h
    have hg : g v = g w := congrArg Subtype.val h
    obtain ⟨e, he, hv, hr, hp⟩ := exists_pointedIso hg
    let T := (ofRawBipartite R).toRootedMap
    have heq : e = Equiv.refl _ :=
      rooted_dartIso_unique (M := T) (N := T) ⟨e, hr, he, hv⟩
        ⟨Equiv.refl _, rfl, fun _ => rfl, fun _ => rfl⟩
    rw [heq] at hp
    obtain ⟨d, rfl⟩ := Quotient.mk_surjective v
    exact hp rfl
  · rintro ⟨M, hM⟩
    let S := pointedRep M
    have h : (ofRawBipartite ⟨S.rotation, S.rootDart⟩).Iso (ofRawBipartite R) :=
      Quotient.exact hM
    obtain ⟨e, hr, he⟩ := h
    let v := MapIso.cycles e (fun d => (he d).2) S.point
    refine ⟨v, Subtype.ext ?_⟩
    have hMR : OrientedRootedPointedBipartiteMap.ofRaw S = g v := by
      apply OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mpr
      exact OrientedRootedPointedBipartiteMap.rawOrientedMapIso_iff.mpr
        ⟨e, fun d => (he d).1, fun d => (he d).2, hr, fun {_} h => by
          exact congrArg (MapIso.cycles e (fun d => (he d).2)) h⟩
    exact hMR.symm.trans (pointedRep_eq M)

/-- Finite project maps are in the range of the pointed transport at their edge count. -/
theorem projectClass_surjective_finite (M : BMap) [Finite M.Dart] :
    ∃ P : OrientedRootedPointedBipartiteMap (Nat.card M.Edge),
      projectClass P = Quotient.mk BMap.isoSetoid M := by
  obtain ⟨R, hR⟩ := finiteBMap_raw M
  refine ⟨OrientedRootedPointedBipartiteMap.ofRaw
    ⟨R.rotation, R.rootDart, orbit R.rotation.vertex R.rootDart⟩, ?_⟩
  rw [projectClass_ofRaw]
  exact (Quotient.sound hR).symm

/-- Perimeter in the project quotient agrees with the degree of the root face. -/
theorem projectClass_perimeter {m : ℕ} (M : OrientedRootedPointedBipartiteMap m) :
    (Quotient.out (projectClass M)).perimeter = faceDegree (rightFace (pointedRep M) (pointedRep M).rootDart) := by
  let R := pointedRep M
  let P := ofRawBipartite ⟨R.rotation, R.rootDart⟩
  have h : (Quotient.out (projectClass M)).Iso P := Quotient.exact (Quotient.out_eq (projectClass M))
  obtain ⟨f, hr, hf⟩ := h
  let e : MapIso (Quotient.out (projectClass M)).toRootedMap P.toRootedMap :=
    ⟨f, hr, fun d => (hf d).1, fun d => (hf d).2⟩
  have hp : P.perimeter = (rawBoundary ⟨R.rotation, R.rootDart⟩).perimeter :=
    Nat.card_congr (Equiv.subtypeEquivRight
      ((rawBoundary ⟨R.rotation, R.rootDart⟩).orbit_eq_externalFace_iff))
  rw [e.perimeter, hp, rerootPointed_perimeter, faceDegree_rightFace]

/-- Omitting the face on the right of the root is the original partition-function weight. -/
theorem projectClass_weight {m : ℕ} (M : OrientedRootedPointedBipartiteMap m) (q : ℕ → ℝ≥0) :
    (Quotient.out (projectClass M)).weight q =
      omittedFaceWeight q (pointedRep M) (rightFace (pointedRep M) (pointedRep M).rootDart) := by
  let R := pointedRep M
  let P := ofRawBipartite ⟨R.rotation, R.rootDart⟩
  have h : (Quotient.out (projectClass M)).Iso P := Quotient.exact (Quotient.out_eq (projectClass M))
  rw [weight_eq_of_iso q h, BMap.weight, ← finprod_subtype_eq_finprod_cond]
  change (∏ᶠ f : {f : OrbitClass (R.rotation.edge.trans R.rotation.vertex) //
      f ≠ orbit _ (R.rotation.edge R.rootDart)},
      (q (Nat.card {d : Fin (2 * m) // orbit (R.rotation.edge.trans R.rotation.vertex) d = f.1} / 2) :
        ℝ≥0∞)) = omittedFaceWeight q R (rightFace R R.rootDart)
  simp only [omittedFaceWeight, faceDegree_eq_natCard_orbit, rightFace]
  rw [facePerm_eq_trans]

/-- The portion of the partition function with a fixed number of edges. -/
noncomputable def partWEdges (q : ℕ → ℝ≥0) (ℓ n m : ℕ) : ℝ≥0∞ := by
  classical
  exact ∑' x : mapClasses ℓ n,
    let R := Quotient.out (x : Quotient BMap.isoSetoid)
    if Nat.card R.Dart = 2 * m then R.weight q else 0

theorem partWEdges_tsum (q : ℕ → ℝ≥0) (ℓ n : ℕ) :
    ∑' m : ℕ, partWEdges q ℓ n m = partW q ℓ n := by
  classical
  unfold partWEdges partW
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro x
  let R := Quotient.out (x : Quotient BMap.isoSetoid)
  have := (mapClass_out_constraints x).1
  have hc : Nat.card R.Dart = 2 * Nat.card R.Edge := PeelingD2.card_dart R.toRootedMap
  change (∑' m : ℕ, if Nat.card R.Dart = 2 * m then R.weight q else 0) = R.weight q
  rw [tsum_eq_single (Nat.card R.Edge)]
  · rw [ite_eq_left hc]
  · intro m hm
    exact ite_eq_right (by omega)

/-- At fixed edge count the pointed boundary cell contributes exactly the vertex
bias of the original project partition function. -/
theorem sum_prescribedFaceTerm (q : ℕ → ℝ≥0) (ℓ n m : ℕ) :
    (∑' M : OrientedRootedPointedBipartiteMap m,
      markedFaceTerm q ℓ n M (rightFace (pointedRep M) (pointedRep M).rootDart)) =
      (n : ℝ≥0∞) * partWEdges q ℓ n m := by
  classical
  let W (M : OrientedRootedPointedBipartiteMap m) :=
    markedFaceTerm q ℓ n M (rightFace (pointedRep M) (pointedRep M).rootDart)
  let C := Quotient BMap.isoSetoid
  let A (x : C) := Nat.card (Quotient.out x).Dart = 2 * m
  let U (x : C) := (Quotient.out x).weight q
  let proj := @projectClass m
  have hw (M : OrientedRootedPointedBipartiteMap m) :
      W M = if proj M ∈ mapClasses ℓ n then U (proj M) else 0 := by
    have hc (X : OrientedRootedPointedBipartiteMap m) :
        proj X ∈ mapClasses ℓ n ↔ (Quotient.out (proj X)).perimeter = 2 * ℓ ∧
          Nat.card (Quotient.out (proj X)).Vertex = n := by
      constructor
      · intro h
        exact (mapClass_out_constraints ⟨proj X, h⟩).2
      · intro h
        exact ⟨Quotient.out (proj X), ⟨(projectClass_card_dart X).1, h⟩, Quotient.out_eq _⟩
    rw [hc M, projectClass_perimeter, projectClass_vertices]
    unfold W markedFaceTerm U proj
    rw [projectClass_weight]
    split <;> split <;> tauto
  change (∑' M, W M) = _
  rw [← ENNReal.tsum_fiberwise W proj]
  unfold partWEdges
  change _ = (n : ℝ≥0∞) * ∑' x : mapClasses ℓ n, if A x.1 then U x.1 else 0
  let J (x : C) := if A x then U x else 0
  change _ = (n : ℝ≥0∞) * ∑' x : mapClasses ℓ n, J x.1
  rw [tsum_subtype (mapClasses ℓ n) J, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro x
  have hs (P : proj ⁻¹' {x}) : W P.1 = if x ∈ mapClasses ℓ n then U x else 0 := by
    have hx : proj P.1 = x := P.2
    rw [hw, hx]
  simp_rw [hs]
  by_cases hx : x ∈ mapClasses ℓ n
  · rw [Set.indicator_of_mem hx, ite_eq_left hx]
    by_cases ha : A x
    · rw [show J x = U x from ite_eq_left ha]
      let T := Quotient.out x
      obtain ⟨hfin, _, hv⟩ := mapClass_out_constraints ⟨x, hx⟩
      let : Finite T.Dart := hfin
      have hE : Nat.card T.Edge = m := by
        have h := PeelingD2.card_dart T.toRootedMap
        change Nat.card T.Dart = 2 * Nat.card T.Edge at h
        change Nat.card T.Dart = 2 * m at ha
        omega
      obtain ⟨R, hR⟩ := finiteBMap_raw T
      obtain rfl : m = Nat.card T.Edge := hE.symm
      have hx' : Quotient.mk BMap.isoSetoid (ofRawBipartite R) = x :=
        (@Quotient.sound BMap BMap.isoSetoid _ _ hR).symm.trans (Quotient.out_eq x)
      have hcard : Nat.card (proj ⁻¹' {x}) = n := by
        rw [← hx']
        change Nat.card {M : OrientedRootedPointedBipartiteMap (Nat.card T.Edge) //
          projectClass M = Quotient.mk BMap.isoSetoid (ofRawBipartite R)} = n
        rw [← Nat.card_congr (projectClass_fiber R)]
        obtain ⟨f, hr, hf⟩ := hR
        let e : MapIso T.toRootedMap (ofRawBipartite R).toRootedMap :=
          ⟨f, hr, fun d => (hf d).1, fun d => (hf d).2⟩
        exact (Nat.card_congr e.vertices).symm.trans hv
      have : Finite (proj ⁻¹' {x}) := by
        apply Nat.finite_of_card_ne_zero
        rw [hcard]
        have : Nonempty T.Vertex := ⟨T.origin T.root⟩
        let : Finite T.Vertex := inferInstanceAs (Finite (Quotient _))
        exact ((Nat.card_pos : 0 < Nat.card T.Vertex).trans_eq hv).ne'
      let : Fintype (proj ⁻¹' {x}) := Fintype.ofFinite _
      rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
    · let : IsEmpty (proj ⁻¹' {x}) := ⟨fun P => by
        have hP : proj P.1 = x := P.2
        apply ha
        rw [← hP]
        exact (projectClass_card_dart P.1).2⟩
      simp [J, ha]
  · simp [Set.indicator_of_notMem hx, ite_eq_right hx]

end GrowthFragmentationMartingales.P61
