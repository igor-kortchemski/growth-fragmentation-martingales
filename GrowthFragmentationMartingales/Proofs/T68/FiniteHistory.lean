/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.DualFinite
public import GrowthFragmentationMartingales.Proofs.P63.HistoryGeometry

public section

open Set Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles UIPT GrowthFragmentationMartingales.P63

namespace GrowthFragmentationMartingales.T68

private theorem finite_subset_near {m : RootedMap} {s : Set m.Dart} (hs : s.Finite) :
    ∃ R, s ⊆ near m R := by
  classical
  let R := hs.toFinset.sup (fun d => m.graph.dist (RootedMap.origin m.root) (RootedMap.origin d))
  exact ⟨R, fun d hd => Finset.le_sup (f := fun a =>
    m.graph.dist (RootedMap.origin m.root) (RootedMap.origin a)) (hs.mem_toFinset.mpr hd)⟩

private theorem ball_face {m v : RootedMap} {R : ℕ}
    (F : BallIso (R + 1) m v) {d : m.Dart} (hd : d ∈ near m R) :
    F.darts (m.face d) = v.face (F.darts d) := by
  have he := edge_near_succ hd
  change F.darts (m.vertex (m.edge d)) = v.vertex (v.edge (F.darts d))
  rw [F.vertex _ he, Proposition3Infinite.edge_map F (near_mono (Nat.le_succ R) hd) he]

private theorem faceFiber_image {m v : BMap} {R : ℕ} (F : BallIso (R + 1) m.toRootedMap v.toRootedMap)
    {d : m.Dart} (hd : {a | m.leftFace a = m.leftFace d} ⊆ near m.toRootedMap R) :
    {a | v.leftFace a = v.leftFace (F.darts d)} ⊆ near v.toRootedMap R := by
  have hp (n : ℕ) : F.darts ((m.face ^ n) d) = (v.face ^ n) (F.darts d) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ' v.face, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← ih]
      exact ball_face F (hd (Quotient.sound (Equiv.Perm.sameCycle_pow_right.mpr (.refl _ _)).symm))
  intro a ha
  obtain ⟨n, _, rfl⟩ := P63.exists_face_pow ha
  rw [← hp]
  exact F.mapsTo_near (Nat.le_succ R)
    (hd (Quotient.sound (Equiv.Perm.sameCycle_pow_right.mpr (.refl _ _)).symm))

private theorem sideEmbedding_of_ball {m v : BMap} [Finite m.Dart] {R : ℕ}
    (F : BallIso (R + 1) m.toRootedMap v.toRootedMap) {e : WithHoles m.toRootedMap}
    (_h : Frontier e) (hR : e.sides ⊆ near m.toRootedMap R) : SideEmbedding e F.darts := by
  refine ⟨F.bij.injOn.mono (hR.trans (near_mono (Nat.le_succ R))), ?_, ?_, ?_⟩
  · rw [← F.root]
    exact Proposition3Infinite.edge_map F (root_near _ _)
      (edge_near_succ (root_near _ R))
  · exact fun _ hd => ball_face F (hR hd)
  · intro d hd
    exact Proposition3Infinite.edge_map F (near_mono (Nat.le_succ R) (hR hd.1))
      (edge_near_succ (hR hd.1))

private theorem same_of_ball_containing_reference (A : EdgePeelingAlgorithm)
    {v u : BMap} [Finite v.Dart] {R n : ℕ}
    (F : BallIso (R + 1) u.toRootedMap v.toRootedMap)
    (hR : (A.explore v n).sides ⊆ near v.toRootedMap R) :
    (A.explore v n).Same (A.explore u n) := by
  have hp := P63.perimeter_pos v
  have hv := frontier_of_reachable hp (explore_reachable A v n)
  have he := sideEmbedding_of_ball F.symm hv hR
  have hu := replay_image A hp he n le_rfl
  exact ⟨F.symm.darts, hu.symm ▸ he.image_iso subset_rfl le_rfl hv⟩

/-- Each finite exploration history of a map with finite bipartite approximants
has a finite representative, for every isomorphism-invariant peeling rule. -/
theorem exists_finite_explore_same (A : EdgePeelingAlgorithm) (u : BMap)
    (hu : HasFiniteApproximants u) (n : ℕ) :
    ∃ v : BMap, Finite v.Dart ∧ (A.explore v n).Same (A.explore u n) := by
  induction n with
  | zero =>
    obtain ⟨R, hR⟩ := finite_subset_near (finite_face_fiber u u.externalFace)
    obtain ⟨v, hfin, hball⟩ := hu (R + 1)
    let : Finite v.Dart := hfin
    obtain ⟨F⟩ := BallIso.nonempty_iff.mpr hball
    have H := faceFiber_image F (d := u.edge u.root) hR
    rw [Proposition3Infinite.edge_map F (root_near _ _) (edge_near_succ (root_near _ R)), F.root] at H
    exact ⟨v, hfin, same_of_ball_containing_reference A F H⟩
  | succ n ih =>
    obtain ⟨m, hm, f, hf⟩ := ih
    let : Finite m.Dart := hm
    obtain ⟨R₀, hR₀⟩ := exists_explore_subset_near A m n
    cases hd : A.next u (A.explore u n) with
    | none =>
      have hn := A.next_eq m u _ _ f (explore_reachable A m n) (explore_reachable A u n) hf
      have he := Option.map_eq_none_iff.mp (hn.symm.trans hd)
      exact ⟨m, hm, by simpa only [EdgePeelingAlgorithm.explore, hd, he] using
        (show (A.explore m n).Same (A.explore u n) from ⟨f, hf⟩)⟩
    | some d =>
      obtain ⟨R₁, hR₁⟩ := finite_subset_near (finite_face_fiber u (u.leftFace d))
      let R := max R₀ R₁
      obtain ⟨v, hfin, hball⟩ := hu (R + 1)
      let : Finite v.Dart := hfin
      obtain ⟨F⟩ := BallIso.nonempty_iff.mpr hball
      have hR : (A.explore u n).sides ⊆ near u.toRootedMap R :=
        (hR₀ ⟨f, hf⟩).trans (near_mono (le_max_left ..))
      have hnew := faceFiber_image F (hR₁.trans (near_mono (le_max_right R₀ R₁)))
      have hv := frontier_of_reachable (P63.perimeter_pos m) (explore_reachable A m n)
      let g := F.darts ∘ f
      have hg : SideEmbedding (A.explore m n) g :=
        sideEmbedding_ballIso hv (sideEmbedding_of_isIso hf)
          (fun _ ha => near_mono (Nat.le_succ R) (hR (hf.bijOn.mapsTo ha))) F
      have hev := replay_image A (P63.perimeter_pos m) hg n le_rfl
      have hvIso : IsIso g (A.explore m n) (A.explore v n) :=
        hev.symm ▸ hg.image_iso subset_rfl le_rfl hv
      have hnextU := A.next_eq m u _ _ f (explore_reachable A m n) (explore_reachable A u n) hf
      have hnextV := A.next_eq m v _ _ g (explore_reachable A m n) (explore_reachable A v n) hvIso
      cases ha : A.next m (A.explore m n) with
      | none => simp [ha, hd] at hnextU
      | some a =>
        rw [ha, hd, Option.map_some, Option.some.injEq] at hnextU
        obtain ⟨c, hc, hac⟩ := A.mem_hole m _ _ ha
        have hRside : f (m.edge a) ∈ near u.toRootedMap R :=
          hR (hf.bijOn.mapsTo (hv.valid.right_side c hc a hac))
        have hacross : across g a = F.darts d := by
          rw [hnextU]
          exact (Proposition3Infinite.edge_map F (near_mono (Nat.le_succ R) hRside)
            (edge_near_succ hRside)).symm
        have hstate : A.explore v (n + 1) = edgePeel (A.explore v n) (F.darts d) := by
          rw [EdgePeelingAlgorithm.explore, hnextV, ha, Option.map_some, hacross]
        have hnear : (A.explore v (n + 1)).sides ⊆ near v.toRootedMap R := by
          rw [hstate]
          intro x hx
          rcases Set.mem_insert_iff.mp hx with hx | hx
          · exact hnew hx
          · obtain ⟨y, hy, rfl⟩ := hvIso.bijOn.surjOn hx
            exact F.mapsTo_near (Nat.le_succ R) (hR (hf.bijOn.mapsTo hy))
        exact ⟨v, hfin, same_of_ball_containing_reference A F hnear⟩

end GrowthFragmentationMartingales.T68
