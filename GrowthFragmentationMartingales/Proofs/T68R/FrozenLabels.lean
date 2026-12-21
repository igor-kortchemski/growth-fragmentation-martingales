/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.Ranking
public import GrowthFragmentationMartingales.Proofs.T68.SmallPieces

public section

open Set PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68R

/-- Mark the cycles in a full exploration by whether their ancestry has
visited a half-perimeter at or below the cutoff. The mark is inherited at
each split and remains on a cycle if it later grows above the cutoff. -/
@[expose] noncomputable def frozenAncestry (A : EdgePeelingAlgorithm) (m : BMap) (cutoff : ℕ) :
    ℕ → List (List m.Dart × Bool)
  | 0 => [(m.boundary, decide (m.boundary.length / 2 ≤ cutoff))]
  | n + 1 =>
    let e := A.explore m n
    match A.next m e with
    | none => frozenAncestry A m cutoff n
    | some d => (frozenAncestry A m cutoff n).flatMap fun (cy, frozen) =>
        if d ∈ cy then
          (peelHole e.faces d (WithHoles.after d cy)).map fun child =>
            (child, frozen || decide (child.length / 2 ≤ cutoff))
        else [(cy, frozen)]

/-- The initial tag records whether the root perimeter meets the cutoff. -/
theorem frozenAncestry_zero (A : EdgePeelingAlgorithm) (m : BMap) (cutoff : ℕ) :
    frozenAncestry A m cutoff 0 =
      [(m.boundary, decide (m.boundary.length / 2 ≤ cutoff))] := rfl

/-- At the next peel each daughter inherits its parent's tag and is
also marked if its own perimeter meets the cutoff. -/
theorem frozenAncestry_succ (A : EdgePeelingAlgorithm) (m : BMap) (cutoff n : ℕ) :
    frozenAncestry A m cutoff (n + 1) =
      let e := A.explore m n
      match A.next m e with
      | none => frozenAncestry A m cutoff n
      | some d => (frozenAncestry A m cutoff n).flatMap fun (cy, frozen) =>
          if d ∈ cy then
            (peelHole e.faces d (WithHoles.after d cy)).map fun child =>
              (child, frozen || decide (child.length / 2 ≤ cutoff))
          else [(cy, frozen)] := rfl

/-- Once the root is frozen, every future slot carries its tag. -/
theorem frozenAncestry_all_marked (A : EdgePeelingAlgorithm) (m : BMap) {cutoff : ℕ}
    (hcut : m.boundary.length / 2 ≤ cutoff) (n : ℕ) :
    ∀ a ∈ frozenAncestry A m cutoff n, a.2 = true := by
  induction n with
  | zero =>
    intro a ha
    rw [frozenAncestry_zero, List.mem_singleton] at ha
    simp [ha, hcut]
  | succ n ih =>
    cases hd : A.next m (A.explore m n) with
    | none => simpa only [frozenAncestry_succ, hd] using ih
    | some d =>
      intro a ha
      simp only [frozenAncestry_succ, hd] at ha
      obtain ⟨⟨c, tag⟩, hc, h⟩ := List.mem_flatMap.mp ha
      have htag : tag = true := ih _ hc
      by_cases hdc : d ∈ c
      · rw [ite_eq_left hdc] at h
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
        simp [htag]
      · rw [ite_eq_right hdc, List.mem_singleton] at h
        rwa [h]

/-- Forgetting the inherited marks recovers the actual ordered frontier. -/
theorem frozenAncestry_map_fst (A : EdgePeelingAlgorithm) (m : BMap) (cutoff n : ℕ) :
    (frozenAncestry A m cutoff n).map Prod.fst = (A.explore m n).holes := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases hd : A.next m (A.explore m n) with
    | none => simp [frozenAncestry, EdgePeelingAlgorithm.explore, hd, ih]
    | some d =>
      simp only [frozenAncestry, EdgePeelingAlgorithm.explore, hd, edgePeel,
        List.map_flatMap, ← ih, List.flatMap_map]
      apply congrArg ((frozenAncestry A m cutoff n).flatMap)
      funext a
      rcases a with ⟨cy, frozen⟩
      by_cases hm : d ∈ cy <;> simp [hm, List.map_map, Function.comp_def]

/-- At every step all currently small cycles carry the inherited mark. -/
theorem frozenAncestry_mark_of_small (A : EdgePeelingAlgorithm) (m : BMap) (cutoff n : ℕ) :
    ∀ a ∈ frozenAncestry A m cutoff n, a.1.length / 2 ≤ cutoff → a.2 = true := by
  induction n with
  | zero =>
    intro a ha hs
    have he := List.mem_singleton.mp ha
    subst a
    exact decide_eq_true hs
  | succ n ih =>
    intro a ha hs
    cases hd : A.next m (A.explore m n) with
    | none =>
      rw [frozenAncestry, hd] at ha
      exact ih a ha hs
    | some d =>
      rw [frozenAncestry, hd] at ha
      obtain ⟨⟨cy, frozen⟩, hcy, hmem⟩ := List.mem_flatMap.mp ha
      by_cases hdc : d ∈ cy
      · simp only [ite_eq_left hdc] at hmem
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hmem
        simp [show b.length / 2 ≤ cutoff from hs]
      · simp only [ite_eq_right hdc, List.mem_singleton] at hmem
        subst a
        exact ih (cy, frozen) hcy hs

/-- Removing the cycles with a frozen ancestor from any frontier costs at
most their total normalized power, including cycles that grew after freezing. -/
theorem ranked_frontier_frozen_error_le {p : ℝ} (hp : 1 ≤ p)
    (A : EdgePeelingAlgorithm) (m : BMap) (ℓ cutoff n : ℕ) :
    let H := frozenAncestry A m cutoff n
    let x (i : Fin H.length) := (H[i].1.length / 2 : ℝ) / ℓ
    let z (i : Fin H.length) := if H[i].2 then 0 else x i
    dist (rankFamily p x) (rankFamily p z) ^ p ≤
      ∑ i : Fin H.length, if H[i].2 then x i ^ p else 0 := by
  intro H x z
  have hx (i : Fin H.length) : 0 ≤ x i := by dsimp [x]; positivity
  have hz (i : Fin H.length) : 0 ≤ z i := by
    dsimp [z]
    split <;> simp [hx]
  have hle (i : Fin H.length) : z i ≤ x i := by
    dsimp [z]
    split <;> simp [hx]
  refine (T68.dist_rankFamily_rpow_le_of_le hp x z hz hle Summable.of_finite).trans_eq ?_
  rw [tsum_fintype, tsum_fintype, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change x i ^ p - (if H[i.val].2 then 0 else x i) ^ p = _
  by_cases h : H[i.val].2
  · simp [h, Real.zero_rpow (zero_lt_one.trans_le hp).ne']
  · simp [h]

theorem rankFamily_reindex {I J : Type*} (e : I ≃ J) (p : ℝ) (x : J → ℝ) :
    rankFamily p (fun i => x (e i)) = rankFamily p x := by
  have he (a : ℝ) : {i | a < x (e i)}.encard = {j | a < x j}.encard := by
    change ((e : I → J) ⁻¹' {j | a < x j}).encard = _
    exact encard_preimage_of_bijective e.bijective {j | a < x j}
  unfold rankFamily
  simp_rw [he]

/-- At every dual-ball radius of a finite map, the frozen-ancestry tags can
be read on an actual settled frontier. Erasing the marked entries there
incurs the power mass of those entries as the bound on ranked distance. -/
theorem exists_rankedDualBall_frozen_error_le {p : ℝ} (hp : 1 ≤ p)
    (m : BMap) [Finite m.Dart] (ℓ cutoff r : ℕ) :
    ∃ n, let H := frozenAncestry T68.layerAlgorithm m cutoff n
         let x (i : Fin H.length) := (H[i].1.length / 2 : ℝ) / ℓ
         let z (i : Fin H.length) := if H[i].2 then 0 else x i
         let L := rankFamily p (fun cy : dualBallCycles m.toRootedMap r =>
           (cy.val.ncard : ℝ) / 2 / ℓ)
         L = rankFamily p x ∧
           dist L (rankFamily p z) ^ p ≤
             ∑ i : Fin H.length, if H[i].2 then x i ^ p else 0 := by
  obtain ⟨n, e, he⟩ := T68.exists_dualBallCycles_equiv_holes m r
  let H := frozenAncestry T68.layerAlgorithm m cutoff n
  let holes := (T68.layerAlgorithm.explore m n).holes
  have hmap : H.map Prod.fst = holes := frozenAncestry_map_fst _ _ _ _
  have hlen : H.length = holes.length := by simpa using congrArg List.length hmap
  let f : Fin H.length ≃ dualBallCycles m.toRootedMap r := (finCongr hlen).trans e
  have hf (i : Fin H.length) : (f i).val.ncard = H[i].1.length := by
    change (e (finCongr hlen i)).val.ncard = _
    rw [he]
    congr 1
    have hh := congrArg (fun l : List (List m.Dart) => l[i.val]?) hmap
    rw [List.getElem?_map, List.getElem?_eq_getElem i.isLt, Option.map_some,
      List.getElem?_eq_getElem (show i.val < holes.length from hlen ▸ i.isLt)] at hh
    exact (Option.some.inj hh).symm
  have hL : rankFamily p (fun cy : dualBallCycles m.toRootedMap r => (cy.val.ncard : ℝ) / 2 / ℓ) =
      rankFamily p (fun i : Fin H.length => (H[i].1.length / 2 : ℝ) / ℓ) := by
    rw [← rankFamily_reindex f]
    simp only [hf]
  refine ⟨n, hL, ?_⟩
  rw [hL]
  exact ranked_frontier_frozen_error_le hp T68.layerAlgorithm m ℓ cutoff n

end GrowthFragmentationMartingales.T68R
