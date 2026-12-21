/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.FrozenDiscard
public import GrowthFragmentationMartingales.Proofs.T68R.AncestryHistory

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped Classical

namespace GrowthFragmentationMartingales.T68R

open T68

theorem frozenAncestryEquations (m : BMap) (cutoff : ℕ) :
    T68W.FrozenAncestryEquations m cutoff :=
  ⟨frozenAncestry_zero layerAlgorithm m cutoff, frozenAncestry_succ layerAlgorithm m cutoff⟩

theorem inCutHoleIntro (m : BMap) : T68W.InCutHoleIntro m := by
  rintro e D ⟨c, hc, hD⟩
  exact inCutHole_intro hc (fun d hd => hD d hd)

/-- The dual-ball cycles can be enumerated by the tagged full frontier,
with geometric membership in the stopped holes identified by the tags. -/
theorem exists_dualBallCycles_equiv_frozenAtHalt {m : BMap} [Finite m.Dart]
    {cutoff k : ℕ} (hk : FirstHalt (cutoffLayerAlgorithm cutoff) m k) (r : ℕ) :
    ∃ n, let H := frozenAncestry layerAlgorithm m cutoff n
         ∃ f : Fin H.length ≃ dualBallCycles m.toRootedMap r,
           ∀ i, (f i).val.ncard = H[i].1.length ∧
             (InCutHole ((cutoffLayerAlgorithm cutoff).explore m k) (f i).val ↔
               H[i].2 = true) :=
  T68W.exists_dualBallCycles_equiv_frozenAncestry
    (frozenAncestryEquations m cutoff) (inCutHoleIntro m) hk r

/-- At every dual-ball radius of a finite map, the inherited ancestry
readout and the geometric discard give the same ranked population. -/
theorem frozenRankAt_eq_cutHoleRank (θ : ℝ) (ℓ cutoff r : ℕ)
    (m : BMap) [Finite m.Dart] :
    frozenRankAt (θ + 3 / 2) ℓ cutoff r m = cutHoleRank θ ℓ cutoff m r := by
  let C := cutoffLayerAlgorithm cutoff
  obtain ⟨k, hk, _⟩ := cutoffLayerAlgorithm_stops m cutoff
  have hex : ∃ j, C.next m (C.explore m j) = none := ⟨k, hk⟩
  let j := Nat.find hex
  have hj : FirstHalt C m j := ⟨Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  have hm := P63.finite_hasFiniteApproximants m
  obtain ⟨n, hn⟩ := exists_firstSettled m hm r
  obtain ⟨g, hg⟩ := firstSettled_cycles_equiv hm hn
  let H := frozenAncestry layerAlgorithm m cutoff n
  let holes := (layerAlgorithm.explore m n).holes
  have hmap : H.map Prod.fst = holes := frozenAncestry_map_fst _ _ _ _
  have hlen : H.length = holes.length := by simpa using congrArg List.length hmap
  let f : Fin H.length ≃ dualBallCycles m.toRootedMap r := (finCongr hlen).trans g
  rw [frozenRankAt_of_firstSettled hn, cutHoleRank_of_firstHalt hj, ← rankFamily_reindex f]
  change rankFamily _ (fun i : Fin H.length => if H[i].2 then 0 else
      (H[i].1.length : ℝ) / 2 / ℓ) = _
  congr 1
  funext i
  have helem : holes[finCongr hlen i] = H[i].1 := by
    have hh := congrArg (fun l : List (List m.Dart) => l[i.val]?) hmap
    rw [List.getElem?_map, List.getElem?_eq_getElem i.isLt, Option.map_some,
      List.getElem?_eq_getElem (show i.val < holes.length from hlen ▸ i.isLt)] at hh
    exact (Option.some.inj hh).symm
  obtain ⟨hs, hc⟩ := hg (finCongr hlen i)
  change (f i).val = {d | d ∈ holes[finCongr hlen i]} at hs
  change (f i).val.ncard = holes[finCongr hlen i].length at hc
  rw [helem] at hs hc
  have htag : InCutHole (C.explore m j) (f i).val ↔ H[i].2 = true := by
    rw [hs]
    exact T68W.inCutHole_iff_frozenAncestry
      (frozenAncestryEquations m cutoff) (inCutHoleIntro m) hj (List.getElem_mem i.isLt)
  rw [htag, hc]
  by_cases hb : H[i].2 = true <;> simp_all

end GrowthFragmentationMartingales.T68R
