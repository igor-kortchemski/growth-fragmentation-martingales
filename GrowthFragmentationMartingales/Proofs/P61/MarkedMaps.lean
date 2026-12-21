/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P61.FiniteBipartite
public import BGW.RandomMaps.LabelledMobile

@[expose] public section

open BGW.RandomMaps PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.Counting
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P61

/-- A raw representative chosen using the public pointed-quotient surjectivity theorem. -/
noncomputable def pointedRep {m : ℕ} (M : OrientedRootedPointedBipartiteMap m) :
    RawOrientedPointedMap m :=
  (OrientedRootedPointedBipartiteMap.ofRaw_surjective M).choose

theorem pointedRep_eq {m : ℕ} (M : OrientedRootedPointedBipartiteMap m) :
    OrientedRootedPointedBipartiteMap.ofRaw (pointedRep M) = M :=
  (OrientedRootedPointedBipartiteMap.ofRaw_surjective M).choose_spec

private theorem eq_rawDartIso {m : ℕ} {R S : RawOrientedPointedMap m}
    {f g : Equiv.Perm (Fin (2 * m))} (hfr : f R.rootDart = S.rootDart)
    (hfe : ∀ d, f (R.rotation.edge d) = S.rotation.edge (f d))
    (hfv : ∀ d, f (R.rotation.vertex d) = S.rotation.vertex (f d))
    (hgr : g R.rootDart = S.rootDart)
    (hge : ∀ d, g (R.rotation.edge d) = S.rotation.edge (g d))
    (hgv : ∀ d, g (R.rotation.vertex d) = S.rotation.vertex (g d)) : f = g := by
  let T := (ofRawBipartite ⟨R.rotation, R.rootDart⟩).toRootedMap
  let U := (ofRawBipartite ⟨S.rotation, S.rootDart⟩).toRootedMap
  exact rooted_dartIso_unique (M := T) (N := U) ⟨f, hfr, hfe, hfv⟩ ⟨g, hgr, hge, hgv⟩

theorem exists_pointedIso {m : ℕ} {R S : RawOrientedPointedMap m}
    (h : OrientedRootedPointedBipartiteMap.ofRaw R = OrientedRootedPointedBipartiteMap.ofRaw S) :
    ∃ f : Equiv.Perm (Fin (2 * m)),
      (∀ j, f (R.rotation.edge j) = S.rotation.edge (f j)) ∧
      (∀ j, f (R.rotation.vertex j) = S.rotation.vertex (f j)) ∧
      f R.rootDart = S.rootDart ∧
      (∀ ⦃j⦄, orbit R.rotation.vertex j = R.point → orbit S.rotation.vertex (f j) = S.point) :=
  OrientedRootedPointedBipartiteMap.rawOrientedMapIso_iff.mp
    (OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mp h)

/-- The unique rooted dart isomorphism to the chosen representative. -/
noncomputable def toPointedRep {m : ℕ} (R : RawOrientedPointedMap m) :
    Equiv.Perm (Fin (2 * m)) :=
  (exists_pointedIso (pointedRep_eq (OrientedRootedPointedBipartiteMap.ofRaw R)).symm).choose

theorem toPointedRep_spec {m : ℕ} (R : RawOrientedPointedMap m) :
    let S := pointedRep (OrientedRootedPointedBipartiteMap.ofRaw R)
    let f := toPointedRep R
    (∀ j, f (R.rotation.edge j) = S.rotation.edge (f j)) ∧
      (∀ j, f (R.rotation.vertex j) = S.rotation.vertex (f j)) ∧
      f R.rootDart = S.rootDart ∧
      (∀ ⦃j⦄, orbit R.rotation.vertex j = R.point → orbit S.rotation.vertex (f j) = S.point) :=
  (exists_pointedIso (pointedRep_eq (OrientedRootedPointedBipartiteMap.ofRaw R)).symm).choose_spec

/-- Exchange the two roots, expressing the retained dart in the new representative. -/
noncomputable def exchangeRoot {m : ℕ} (x : OrientedRootedPointedBipartiteMap m × Fin (2 * m)) :
    OrientedRootedPointedBipartiteMap m × Fin (2 * m) :=
  let R := pointedRep x.1
  let S := rerootPointed R x.2
  (OrientedRootedPointedBipartiteMap.ofRaw S, toPointedRep S R.rootDart)

theorem exchangeRoot_involutive (m : ℕ) : Function.Involutive (@exchangeRoot m) := by
  rintro ⟨M, d⟩
  let R := pointedRep M
  let S := rerootPointed R d
  let M' := OrientedRootedPointedBipartiteMap.ofRaw S
  let f := toPointedRep S
  let U := rerootPointed (pointedRep M') (f R.rootDart)
  obtain ⟨he, hv, hr, hp⟩ := toPointedRep_spec S
  have he' (j : Fin (2 * m)) : f (R.rotation.edge j) = U.rotation.edge (f j) := he j
  have hv' (j : Fin (2 * m)) : f (R.rotation.vertex j) = U.rotation.vertex (f j) := hv j
  have hRU : OrientedRootedPointedBipartiteMap.ofRaw R =
      OrientedRootedPointedBipartiteMap.ofRaw U := by
    apply OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mpr
    apply OrientedRootedPointedBipartiteMap.rawOrientedMapIso_iff.mpr
    exact ⟨f, he', hv', rfl, fun {_} h => hp h⟩
  have hUM : OrientedRootedPointedBipartiteMap.ofRaw U = M := hRU.symm.trans (pointedRep_eq M)
  let g := toPointedRep U
  have hg := toPointedRep_spec U
  rw [hUM] at hg
  obtain ⟨hge, hgv, hgr, _⟩ := hg
  have hcomp : f.trans g = Equiv.refl _ := by
    refine eq_rawDartIso (R := R) (S := R) (f := f.trans g) (g := Equiv.refl _)
      (show g (f R.rootDart) = R.rootDart from hgr) ?_ ?_ rfl (fun _ => rfl) (fun _ => rfl)
    · intro j
      exact (congrArg g (he' j)).trans (hge _)
    · intro j
      exact (congrArg g (hv' j)).trans (hgv _)
  have hgd : g (f d) = d := congrFun (congrArg DFunLike.coe hcomp) d
  change (OrientedRootedPointedBipartiteMap.ofRaw U, g (pointedRep M').rootDart) = (M, d)
  exact Prod.ext hUM (hr ▸ hgd)

/-- The face on the right of a dart in an oriented pointed rotation. -/
def rightFace {m : ℕ} (R : RawOrientedPointedMap m) (d : Fin (2 * m)) :
    OrbitClass (facePerm R.rotation) :=
  orbit _ (R.rotation.edge d)

theorem faceDegree_rightFace {m : ℕ} (R : RawOrientedPointedMap m) (d : Fin (2 * m)) :
    faceDegree (rightFace R d) = rightDegree R d := by
  rw [faceDegree_eq_natCard_orbit]
  rfl

/-- Dart isomorphisms induce a face equivalence preserving degrees. -/
theorem exists_faceEquiv {m : ℕ} {R S : RawOrientedPointedMap m}
    (f : Equiv.Perm (Fin (2 * m)))
    (he : ∀ j, f (R.rotation.edge j) = S.rotation.edge (f j))
    (hv : ∀ j, f (R.rotation.vertex j) = S.rotation.vertex (f j)) :
    ∃ e : OrbitClass (facePerm R.rotation) ≃ OrbitClass (facePerm S.rotation),
      (∀ d, e (rightFace R d) = rightFace S (f d)) ∧
      ∀ F, faceDegree (e F) = faceDegree F := by
  have hf (d : Fin (2 * m)) : f (facePerm R.rotation d) = facePerm S.rotation (f d) := by
    simp only [facePerm_eq_trans, Equiv.trans_apply, he, hv]
  let e := MapIso.cycles f hf
  refine ⟨e, ?_, ?_⟩
  · intro d
    change orbit _ (f (R.rotation.edge d)) = _
    rw [he]
    rfl
  · intro F
    simp only [faceDegree_eq_natCard_orbit]
    symm
    apply Nat.card_congr (f.subtypeEquiv _)
    intro d
    exact e.injective.eq_iff.symm

/-- The nonmarked face weight on a pointed rotation system. -/
noncomputable def omittedFaceWeight {m : ℕ} (q : ℕ → ℝ≥0) (R : RawOrientedPointedMap m)
    (F : OrbitClass (facePerm R.rotation)) : ℝ≥0∞ :=
  ∏ᶠ f : {f : OrbitClass (facePerm R.rotation) // f ≠ F}, (q (faceDegree f.1 / 2) : ℝ≥0∞)

theorem omittedFaceWeight_congr {m : ℕ} {R S : RawOrientedPointedMap m}
    (q : ℕ → ℝ≥0) (e : OrbitClass (facePerm R.rotation) ≃ OrbitClass (facePerm S.rotation))
    (he : ∀ F, faceDegree (e F) = faceDegree F) (F : OrbitClass (facePerm R.rotation)) :
    omittedFaceWeight q R F = omittedFaceWeight q S (e F) := by
  let e' : {f // f ≠ F} ≃ {f // f ≠ e F} :=
    e.subtypeEquiv (fun f => by rw [e.injective.ne_iff])
  unfold omittedFaceWeight
  rw [← finprod_comp_equiv e']
  exact finprod_congr fun f => by change _ = (q (faceDegree (e f.1) / 2) : ℝ≥0∞); rw [he]

/-- Number of vertex orbits, computed on a representative of the pointed quotient. -/
noncomputable def pointedVertices {m : ℕ} (M : OrientedRootedPointedBipartiteMap m) : ℕ :=
  Nat.card (OrbitClass (pointedRep M).rotation.vertex)

theorem pointedVertices_ofRaw {m : ℕ} (R : RawOrientedPointedMap m) :
    pointedVertices (OrientedRootedPointedBipartiteMap.ofRaw R) =
      Nat.card (OrbitClass R.rotation.vertex) := by
  let f := toPointedRep R
  exact (Nat.card_congr (MapIso.cycles f (toPointedRep_spec R).2.1)).symm

/-- Weight with the selected face omitted, zero outside the two counting constraints. -/
noncomputable def markedFaceTerm {m : ℕ} (q : ℕ → ℝ≥0) (ℓ n : ℕ)
    (M : OrientedRootedPointedBipartiteMap m)
    (F : OrbitClass (facePerm (pointedRep M).rotation)) : ℝ≥0∞ :=
  if pointedVertices M = n ∧ faceDegree F = 2 * ℓ then omittedFaceWeight q (pointedRep M) F else 0

/-- Moving a marked corner to the root transports the face constraint and its weight. -/
theorem markedFaceTerm_exchange {m : ℕ} (q : ℕ → ℝ≥0) (ℓ n : ℕ)
    (x : OrientedRootedPointedBipartiteMap m × Fin (2 * m)) :
    markedFaceTerm q ℓ n x.1 (rightFace (pointedRep x.1) x.2) =
      markedFaceTerm q ℓ n (exchangeRoot x).1
        (rightFace (pointedRep (exchangeRoot x).1) (pointedRep (exchangeRoot x).1).rootDart) := by
  obtain ⟨M, d⟩ := x
  let R := pointedRep M
  let S := rerootPointed R d
  let M' := OrientedRootedPointedBipartiteMap.ofRaw S
  let U := pointedRep M'
  let f := toPointedRep S
  obtain ⟨he, hv, hr, _⟩ := toPointedRep_spec S
  obtain ⟨e, hright, hdeg⟩ := exists_faceEquiv (R := R) (S := U) f he hv
  have he' : e (rightFace R d) = rightFace U U.rootDart := (hright d).trans (congrArg (rightFace U) hr)
  change markedFaceTerm q ℓ n M (rightFace R d) =
    markedFaceTerm q ℓ n M' (rightFace U U.rootDart)
  have hc : pointedVertices M = pointedVertices M' := (pointedVertices_ofRaw S).symm
  unfold markedFaceTerm
  rw [hc, ← he', hdeg, omittedFaceWeight_congr q e hdeg]

private theorem card_rightFace_fibre {m : ℕ} (R : RawOrientedPointedMap m)
    (F : OrbitClass (facePerm R.rotation)) :
    Nat.card {d // rightFace R d = F} = faceDegree F := by
  rw [faceDegree_eq_natCard_orbit]
  exact Nat.card_congr (R.rotation.edge.subtypeEquiv (fun _ => Iff.rfl))

/-- The factor on the face-marked side is its degree, and on the prescribed-root
side it is the number of darts. The chosen vertex and the face weights are retained. -/
theorem markedFace_doubleCount {m : ℕ} (q : ℕ → ℝ≥0) (ℓ n : ℕ) :
    ((2 * ℓ : ℕ) : ℝ≥0∞) *
        (∑' M : OrientedRootedPointedBipartiteMap m, ∑' F, markedFaceTerm q ℓ n M F) =
      ((2 * m : ℕ) : ℝ≥0∞) *
        (∑' M : OrientedRootedPointedBipartiteMap m,
          markedFaceTerm q ℓ n M (rightFace (pointedRep M) (pointedRep M).rootDart)) := by
  classical
  let X := OrientedRootedPointedBipartiteMap m × Fin (2 * m)
  let a (x : X) := markedFaceTerm q ℓ n x.1 (rightFace (pointedRep x.1) x.2)
  let b (x : X) := markedFaceTerm q ℓ n x.1 (rightFace (pointedRep x.1) (pointedRep x.1).rootDart)
  have hx : ∑' x : X, a x = ∑' x : X, b x := by
    let e : X ≃ X := ⟨exchangeRoot, exchangeRoot, exchangeRoot_involutive m, exchangeRoot_involutive m⟩
    change (∑' x : X, a x) = _
    rw [← e.tsum_eq b]
    exact tsum_congr fun x => markedFaceTerm_exchange q ℓ n x
  have hleft : ∑' x : X, a x = ((2 * ℓ : ℕ) : ℝ≥0∞) *
      (∑' M : OrientedRootedPointedBipartiteMap m, ∑' F, markedFaceTerm q ℓ n M F) := by
    rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro M
    rw [← ENNReal.tsum_mul_left,
      ← ENNReal.tsum_fiberwise (fun d => a (M, d)) (rightFace (pointedRep M))]
    apply tsum_congr
    intro F
    change (∑' d : {d // rightFace (pointedRep M) d = F},
      markedFaceTerm q ℓ n M (rightFace (pointedRep M) d.1)) =
      ((2 * ℓ : ℕ) : ℝ≥0∞) * markedFaceTerm q ℓ n M F
    have hh (d : {d // rightFace (pointedRep M) d = F}) :
        markedFaceTerm q ℓ n M (rightFace (pointedRep M) d.1) = markedFaceTerm q ℓ n M F := by rw [d.2]
    simp_rw [hh]
    have : Fintype {d // rightFace (pointedRep M) d = F} := Fintype.ofFinite _
    rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      ← Nat.card_eq_fintype_card, card_rightFace_fibre]
    by_cases h : pointedVertices M = n ∧ faceDegree F = 2 * ℓ
    · rw [h.2]
    · simp [markedFaceTerm, h]
  have hright : ∑' x : X, b x = ((2 * m : ℕ) : ℝ≥0∞) *
      (∑' M : OrientedRootedPointedBipartiteMap m,
        markedFaceTerm q ℓ n M (rightFace (pointedRep M) (pointedRep M).rootDart)) := by
    rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro M
    simp [b, tsum_fintype, nsmul_eq_mul]
  rw [← hleft, hx, hright]


open BGW.PlaneTree in
/-- Leaf addresses and zero outdegrees count the same vertices. -/
theorem leafVertex_card (t : BGW.PlaneTree) : Nat.card (LeafVertex t) = t.degreeCount 0 := by
  classical
  let E : LeafVertex t ≃ {u // u ∈ t.vertices.toFinset.filter (fun u => t.IsLeaf u)} :=
    { toFun := fun v => ⟨v.1.1, Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr ((mem_vertices_iff t v.1.1).mpr v.1.2), v.2⟩⟩
      invFun := fun u =>
        let h := Finset.mem_filter.mp u.2
        ⟨⟨u.1, (mem_vertices_iff t u.1).mp (List.mem_toFinset.mp h.1)⟩, h.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let degree (a : List ℕ) := ((t.fringe? a).map rootDegree).getD 0
  have hd : t.degrees = t.vertices.map degree := by
    have h := congrArg (List.map (fun d : Option ℕ => d.getD 0)) (map_fringe?_vertices_rootDegree t)
    simpa [degree, List.map_map, Function.comp_def] using h.symm
  calc
    Nat.card (LeafVertex t) = (t.vertices.toFinset.filter (fun u => t.IsLeaf u)).card := by
      rw [Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = List.countP (fun u => decide (t.IsLeaf u)) t.vertices :=
      (nodup_vertices t).card_eq_countP
    _ = t.degreeCount 0 := by
      rw [degreeCount, hd, List.count, List.countP_map]
      apply List.countP_congr
      intro a ha
      obtain ⟨r, hr⟩ := (mem_vertices_iff t a).mp ha
      have hleaf : t.IsLeaf a ↔ degree a = 0 := by
        change t.fringe? a = some leaf ↔ ((t.fringe? a).map rootDegree).getD 0 = 0
        rw [hr]
        cases r with
        | node ts => simp [leaf, node_inj]
      simp [hleaf]

/-- On each cell in the public bijection, the abstract vertex count agrees with
the actual number of rotation orbits. -/
theorem pointedVertices_bdgjsCell {n K : ℕ} (hn : 2 ≤ n) (M : OrientedPointedMapCell n K) :
    pointedVertices M.1 = K + 1 := by
  classical
  let T := bdgjsTree hn M
  let ε := bdgjsSign hn M
  have hM : OrientedRootedPointedBipartiteMap.ofRaw (pointedRep M.1) = (bdgjsMap hn T ε).1 :=
    (pointedRep_eq M.1).trans (congrArg Subtype.val (bdgjsMap_bdgjsTree hn M)).symm
  obtain ⟨_, v, _, _⟩ := bdgjs_faceDegree hn T ε (pointedRep M.1) hM
  have hc := Nat.card_congr v
  rw [leafVertex_card, T.2.2] at hc
  let V := OrbitClass (pointedRep M.1).rotation.vertex
  let p : V := (pointedRep M.1).point
  let : Fintype V := Fintype.ofFinite _
  let : Fintype {x : V // x ≠ p} := Fintype.ofFinite _
  change Nat.card V = K + 1
  have he := @Fintype.card_subtype_compl V _ (fun x => x = p) _ _
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at he
  have hOne : Nat.card {x : V // x = p} = 1 :=
    Nat.card_unique
  rw [hOne] at he
  change K = Nat.card {x : V // x ≠ p} at hc
  change Nat.card {x : V // x ≠ p} = Nat.card V - 1 at he
  rw [← hc] at he
  have hpos : 0 < Nat.card V := haveI : Nonempty V := ⟨p⟩; Nat.card_pos
  omega

/-- At fixed size the public BDG/JS face correspondence transports a face mark
to a mark on an internal vertex, and omits exactly the weight at that vertex. -/
theorem bdgjs_markedFaceSum {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K) (ε : Bool)
    (q : ℕ → ℝ≥0) (ℓ : ℕ) :
    let M := (bdgjsMap hn T ε).1
    (∑' F, markedFaceTerm q ℓ (K + 1) M F) =
      ∑' u : InternalVertex T.1.tree, if outdegree u.1 = ℓ then
        ∏ᶠ v : {v : InternalVertex T.1.tree // v ≠ u}, (q (outdegree v.1.1) : ℝ≥0∞)
      else 0 := by
  classical
  intro M
  let R := pointedRep M
  obtain ⟨e, _, hdeg, _⟩ := bdgjs_faceDegree hn T ε R (pointedRep_eq M)
  rw [← e.tsum_eq]
  apply tsum_congr
  intro u
  have hcount : pointedVertices M = K + 1 := pointedVertices_bdgjsCell hn (bdgjsMap hn T ε)
  unfold markedFaceTerm
  rw [hcount, hdeg]
  simp only [true_and, Nat.mul_right_inj (by decide : 2 ≠ 0)]
  congr 1
  unfold omittedFaceWeight
  let f : {v : InternalVertex T.1.tree // v ≠ u} ≃ {F // F ≠ e u} :=
    e.subtypeEquiv fun v => by rw [e.injective.ne_iff]
  rw [← finprod_comp_equiv f]
  apply finprod_congr
  intro v
  change (q (faceDegree (e v.1) / 2) : ℝ≥0∞) = _
  rw [hdeg, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- Reindex the entire marked-face sum in one BGW cell using its public inverse laws. -/
theorem sum_bdgjsCell_markedFace {n K : ℕ} (hn : 2 ≤ n) (q : ℕ → ℝ≥0) (ℓ : ℕ) :
    (∑' M : OrientedPointedMapCell n K, ∑' F, markedFaceTerm q ℓ (K + 1) M.1 F) =
      ∑' x : OrientedLabelledMobileCell n K,
        ∑' u : InternalVertex x.1.1.tree, if outdegree u.1 = ℓ then
          ∏ᶠ v : {v : InternalVertex x.1.1.tree // v ≠ u}, (q (outdegree v.1.1) : ℝ≥0∞)
        else 0 := by
  classical
  let e : OrientedLabelledMobileCell n K ≃ OrientedPointedMapCell n K :=
    { toFun := fun x => bdgjsMap hn x.1 x.2
      invFun := fun M => (bdgjsTree hn M, bdgjsSign hn M)
      left_inv := fun x => Prod.ext (bdgjsTree_bdgjsMap hn x.1 x.2) (bdgjsSign_bdgjsMap hn x.1 x.2)
      right_inv := bdgjsMap_bdgjsTree hn }
  rw [← e.tsum_eq]
  exact tsum_congr fun x => bdgjs_markedFaceSum hn x.1 x.2 q ℓ


end GrowthFragmentationMartingales.P61
