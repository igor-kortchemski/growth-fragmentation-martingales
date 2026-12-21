/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.MarkedDaughterStop
public import GrowthFragmentationMartingales.Proofs.T68R.SettledLayer
public import GrowthFragmentationMartingales.Proofs.T68R.RetainedLabels

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.T68W

open T68 T68R

/-- A daughter already at its uniform continuation height keeps the
same cycle and retained address until the common settled layer. -/
theorem retainedAddress_mem_firstSettled_of_approximants
    {m : BMap} (hm : HasFiniteApproximants m)
    {start n cutoff r : ℕ} {a : List Bool} {c : List m.Dart}
    (hstart : start ≤ n) (hn : FirstSettled m r n)
    (hc : (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff start)
    (hh : ∀ d ∈ c, r ≤ boundarySideHeight m d) :
    (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff n := by
  let A := layerAlgorithm
  have H (j : ℕ) (hj : start ≤ j) (hjn : j ≤ n) :
      (c, some a) ∈ retainedAddresses A m cutoff j := by
    induction j, hj using Nat.le_induction with
    | base => exact hc
    | succ j hs ih =>
      have hret := ih (Nat.le_of_succ_le hjn)
      cases hd : layerAlgorithm.next m (layerAlgorithm.explore m j) with
      | none => simpa only [A, retainedAddresses, hd] using hret
      | some d =>
        have hdc : d ∉ c := by
          intro hdc
          have hmin := layerAlgorithm_next_min_height_of_approximants m hm j hd
          have hsettled : LayerSettled r (A.explore m j) := by
            intro b hb x hx
            have V := valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m j)
            rw [exploredHeight_eq (layerAlgorithm_exploredPath_of_approximants m hm j _
              (V.right_side b hb x hx))]
            exact WithTop.coe_le_coe.mpr ((hh d hdc).trans (hmin b hb x hx))
          exact hn.2 j (Nat.lt_of_succ_le hjn) hsettled
        change (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff (j + 1)
        rw [retainedAddresses, hd]
        exact List.mem_flatMap.mpr ⟨(c, some a), hret, by simp only [ite_eq_right hdc, List.mem_singleton]⟩
  exact H n hstart le_rfl

/-- At the common settled layer, a marked slot can restart immediately.
It may have reached its own continuation height at an earlier peel. -/
theorem markedDaughterStop_of_settled {m : BMap} {mark : List m.Dart → Prop}
    {r n j : ℕ} (T : P66.FrontierMark layerAlgorithm m mark n)
    (hT : (layerAlgorithm.explore m n).holes[j]? = some (T.hole n))
    (hsettled : LayerSettled (r+1) (layerAlgorithm.explore m n)) :
    MarkedDaughterStop mark n j r n j := by
  refine ⟨le_rfl, T, hT, hT, ?_, fun _ h₁ h₂ => (not_lt_of_ge h₁ h₂).elim⟩
  intro d hd
  exact (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self r)).trans_le
    (hsettled _ (List.mem_of_getElem? hT) d hd)

/-- The immediate restart is valid in the infinite slot at a common settled layer. -/
theorem infinite_markedDaughterStop_of_settled {m : BMap} (hm : InfiniteLayerSupport m)
    {r n j : ℕ} (hslot : infiniteSlot layerAlgorithm m n j)
    (hsettled : LayerSettled (r+1) (layerAlgorithm.explore m n)) :
    MarkedDaughterStop (fun d => (m.inside d).Infinite) n j r n j := by
  let T := P66.infiniteFrontierMark layerAlgorithm hm.1 hm.2 n
  have hd := List.getElem?_eq_getElem hslot.1
  have he := T.unique n le_rfl _ (List.mem_of_getElem? hd) (hslot.2 _ hd)
  exact markedDaughterStop_of_settled T (hd.trans (congrArg some he)) hsettled

/-- The immediate restart is valid in the pointed slot at a common settled layer. -/
theorem pointed_markedDaughterStop_of_settled {m : PMap} [Finite m.map.Dart]
    {r n j : ℕ} (hslot : pointedSlot layerAlgorithm m n j)
    (hsettled : LayerSettled (r+1) (layerAlgorithm.explore m.map n)) :
    MarkedDaughterStop (fun d => m.pt ∈ fillingVertices d) n j r n j := by
  have hd := List.getElem?_eq_getElem hslot.1
  have hp := (hslot.2 _ hd).1
  let T := P66.pointedFrontierMark layerAlgorithm m (List.mem_of_getElem? hd) hp
  have he := T.unique n le_rfl _ (List.mem_of_getElem? hd) hp
  exact markedDaughterStop_of_settled T (hd.trans (congrArg some he)) hsettled

end GrowthFragmentationMartingales.T68W
