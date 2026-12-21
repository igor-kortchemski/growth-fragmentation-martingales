/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P61.MarkedMaps
public import GrowthFragmentationMartingales.Proofs.P61.MobileBijection

@[expose] public section

open scoped ENNReal NNReal
open BGW.RandomMaps

namespace GrowthFragmentationMartingales.P61

/-- Copy the public raw data to the local proof's carrier. -/
def mobileRaw {m : ℕ} (R : RawOrientedPointedMap m) : Mobile.RawOrientedPointedMap m where
  rotation :=
    ⟨R.rotation.edge, R.rotation.vertex, R.rotation.edge_involutive,
      R.rotation.edge_fixedPointFree, R.rotation.bipartite, R.rotation.connected, R.rotation.genus_zero⟩
  rootDart := R.rootDart
  point := R.point

def originalRaw {m : ℕ} (R : Mobile.RawOrientedPointedMap m) : RawOrientedPointedMap m where
  rotation :=
    ⟨R.rotation.edge, R.rotation.vertex, R.rotation.edge_involutive,
      R.rotation.edge_fixedPointFree, R.rotation.bipartite, R.rotation.connected, R.rotation.genus_zero⟩
  rootDart := R.rootDart
  point := R.point

theorem mobileRaw_iso_iff {m : ℕ} (R S : RawOrientedPointedMap m) :
    Mobile.RawOrientedMapIso (mobileRaw R) (mobileRaw S) ↔ RawOrientedMapIso R S := by
  rw [Mobile.OrientedRootedPointedBipartiteMap.rawOrientedMapIso_iff,
    OrientedRootedPointedBipartiteMap.rawOrientedMapIso_iff]
  rfl

/-- The project and local bijection use the same pointed isomorphism classes. -/
noncomputable def mobilePointedEquiv (m : ℕ) :
    OrientedRootedPointedBipartiteMap m ≃ Mobile.OrientedRootedPointedBipartiteMap m := by
  let f := OrientedRootedPointedBipartiteMap.elim
    (fun R : RawOrientedPointedMap m => Mobile.OrientedRootedPointedBipartiteMap.ofRaw (mobileRaw R))
    (fun R S h => Mobile.OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mpr ((mobileRaw_iso_iff R S).mpr h))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro M N h
    obtain ⟨R, rfl⟩ := OrientedRootedPointedBipartiteMap.ofRaw_surjective M
    obtain ⟨S, rfl⟩ := OrientedRootedPointedBipartiteMap.ofRaw_surjective N
    simp only [f, OrientedRootedPointedBipartiteMap.elim_ofRaw] at h
    exact OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mpr
      ((mobileRaw_iso_iff R S).mp (Mobile.OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mp h))
  · intro M
    obtain ⟨R, rfl⟩ := Mobile.OrientedRootedPointedBipartiteMap.ofRaw_surjective M
    refine ⟨OrientedRootedPointedBipartiteMap.ofRaw (originalRaw R), ?_⟩
    rw [show f (OrientedRootedPointedBipartiteMap.ofRaw (originalRaw R)) =
        Mobile.OrientedRootedPointedBipartiteMap.ofRaw (mobileRaw (originalRaw R)) by
      exact OrientedRootedPointedBipartiteMap.elim_ofRaw _ _ _]
    rfl

theorem mobilePointedEquiv_ofRaw {m : ℕ} (R : RawOrientedPointedMap m) :
    mobilePointedEquiv m (OrientedRootedPointedBipartiteMap.ofRaw R) =
      Mobile.OrientedRootedPointedBipartiteMap.ofRaw (mobileRaw R) :=
  OrientedRootedPointedBipartiteMap.elim_ofRaw _ _ _

-- The raw computation is the equation of BGW.RandomMaps.orientedVertexCount,
-- here applied to the locally adapted quotient eliminator.
theorem mobilePointedEquiv_vertexCount {m : ℕ} (M : OrientedRootedPointedBipartiteMap m) :
    Mobile.orientedVertexCount (mobilePointedEquiv m M) = pointedVertices M := by
  rw [← pointedRep_eq M, mobilePointedEquiv_ofRaw, pointedVertices_ofRaw]
  rfl

/-- The local size cell uses the actual vertex count in the project sum. -/
noncomputable def mobileCellEquiv (m j : ℕ) :
    {M : OrientedRootedPointedBipartiteMap m // pointedVertices M = j + 1} ≃
      Mobile.OrientedPointedMapCell (m + 1) j :=
  (mobilePointedEquiv m).subtypeEquiv fun M => by
    change pointedVertices M = j + 1 ↔ Mobile.orientedVertexCount (mobilePointedEquiv m M) = j + 1
    rw [mobilePointedEquiv_vertexCount]

/-- The face mark in the project sum is an internal vertex of the local mobile. -/
theorem sum_faces_mobile (q : ℕ → ℝ≥0) (ℓ m j : ℕ) (hm : 0 < m) :
    (∑' M : OrientedRootedPointedBipartiteMap m, ∑' F, markedFaceTerm q ℓ (j + 1) M F) =
      ∑' x : Mobile.OrientedLabelledMobileCell (m + 1) j,
        ∑' u : Mobile.InternalVertex x.1.1.tree, if Mobile.outdegree u.1 = ℓ then
          ∏ᶠ v : {v : Mobile.InternalVertex x.1.1.tree // v ≠ u},
            (q (Mobile.outdegree v.1.1) : ℝ≥0∞)
        else 0 := by
  classical
  let e := (mobileCellEquiv m j).trans (Mobile.bdgjs_orientedEquiv (by omega : 2 ≤ m + 1)).symm
  let S : Set (OrientedRootedPointedBipartiteMap m) := {M | pointedVertices M = j + 1}
  let W (M : OrientedRootedPointedBipartiteMap m) := ∑' F, markedFaceTerm q ℓ (j + 1) M F
  have hsum : ∑' M : S, W M.1 = ∑' M, W M := by
    rw [tsum_subtype S W]
    apply tsum_congr
    intro M
    by_cases h : M ∈ S
    · exact Set.indicator_of_mem h W
    · rw [Set.indicator_of_notMem h]
      symm
      exact ENNReal.tsum_eq_zero.mpr fun F => ite_eq_right (fun hf => h hf.1)
  change (∑' M, W M) = _
  rw [← hsum, ← e.tsum_eq]
  apply tsum_congr
  intro M
  let R := pointedRep M.1
  let x := e M
  have hn : 2 ≤ m + 1 := by omega
  have he : Mobile.bdgjsMap hn x.1 x.2 = mobileCellEquiv m j M :=
    (Mobile.bdgjs_orientedEquiv hn).apply_symm_apply _
  have hraw : Mobile.OrientedRootedPointedBipartiteMap.ofRaw (mobileRaw R) =
      (Mobile.bdgjsMap hn x.1 x.2).1 := by
    rw [he]
    change _ = mobilePointedEquiv m M.1
    rw [← mobilePointedEquiv_ofRaw, pointedRep_eq]
  obtain ⟨f, _, hf, _⟩ := Mobile.bdgjs_faceDegree hn x.1 x.2 (mobileRaw R) hraw
  have hface : ∃ f' : Mobile.InternalVertex x.1.1.tree ≃ OrbitClass (facePerm R.rotation),
      ∀ u, faceDegree (f' u) = 2 * Mobile.outdegree u.1 := by
    simp only [faceDegree_eq_natCard_orbit]
    rw [facePerm_eq_trans]
    exact ⟨f, hf⟩
  obtain ⟨f', hf'⟩ := hface
  change (∑' F, markedFaceTerm q ℓ (j + 1) M.1 F) = _
  rw [← f'.tsum_eq]
  apply tsum_congr
  intro u
  unfold markedFaceTerm
  have hM : pointedVertices M.1 = j + 1 := M.2
  rw [hM, hf']
  simp only [true_and, Nat.mul_right_inj (by decide : 2 ≠ 0)]
  congr 1
  unfold omittedFaceWeight
  let g : {v : Mobile.InternalVertex x.1.1.tree // v ≠ u} ≃ {F // F ≠ f' u} :=
    f'.subtypeEquiv fun v => by rw [f'.injective.ne_iff]
  rw [← finprod_comp_equiv g]
  apply finprod_congr
  intro v
  change (q (faceDegree (f' v.1) / 2) : ℝ≥0∞) = _
  rw [hf', Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

end GrowthFragmentationMartingales.P61
