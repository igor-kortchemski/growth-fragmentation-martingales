/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.LostPower

public section

open MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

open T68 T68R

/-- Filtering the candidate holes leaves the height function on the full
explored map. The selected side minimizes that function on its own hole. -/
theorem cutoffLayerAlgorithm_hole_min {m : BMap} [Finite m.Dart]
    {e : WithHoles m.toRootedMap} (he : EdgeReachable e) {cutoff : ℕ} {d : m.Dart}
    (hd : (cutoffLayerAlgorithm cutoff).next m e = some d) :
    ∀ c ∈ e.holes, d ∈ c → ∀ a ∈ c, exploredHeight e (m.edge d) ≤ exploredHeight e (m.edge a) := by
  let h (a : m.Dart) := exploredHeight e (m.edge a)
  let l := e.holes.filter (fun c => decide (cutoff < c.length / 2))
  have hs : firstMin h (layerCandidates h l) = some d := by
    simpa only [cutoffLayerAlgorithm_next_eq_firstMin] using hd
  have H := firstMin_spec h (layerCandidates h l)
  rw [hs] at H
  obtain ⟨b,hb,hdb,hlarge⟩ := cutoffLayerAlgorithm_peels_large hd
  let F := frontier_of_reachable (perimeter_pos m) he
  intro c hc hdc a ha
  have hcb := P66.frontier_hole_eq_of_common_dart F hc hb hdc hdb
  subst c
  exact H.2 a ((mem_layerCandidates ..).mpr (List.mem_flatten.mpr
    ⟨b,List.mem_filter.mpr ⟨hb,decide_eq_true hlarge⟩,ha⟩))

/-- Every explored side of the cutoff run has an ambient shortest-height witness. -/
theorem cutoffLayerAlgorithm_exploredPath (m : BMap) [Finite m.Dart] (cutoff n : ℕ) :
    ∀ d ∈ ((cutoffLayerAlgorithm cutoff).explore m n).sides,
      ExploredPath ((cutoffLayerAlgorithm cutoff).explore m n)
        (faceHeight m.toRootedMap (m.leftFace d)) d := by
  induction n with
  | zero =>
    intro d hd
    change m.leftFace d = m.externalFace at hd
    rw [hd, faceHeight, SimpleGraph.dist_self]
    exact (ExploredPath.root (e := WithHoles.start m.toRootedMap)).rotate hd
  | succ n ih =>
    let A := cutoffLayerAlgorithm cutoff
    let e := A.explore m n
    have hr := explore_reachable A m n
    let F := frontier_of_reachable (perimeter_pos m) hr
    rw [EdgePeelingAlgorithm.explore]
    change ∀ a ∈ (match A.next m e with | some d => edgePeel e d | none => e).sides,
      ExploredPath (match A.next m e with | some d => edgePeel e d | none => e) _ a
    cases hd : A.next m e with
    | none => exact ih
    | some d =>
      intro a ha
      by_cases hold : a ∈ e.sides
      · exact (ih a hold).peel F d
      · have hface := (Set.mem_insert_iff.mp ha).resolve_right hold
        have hnew : m.leftFace d ∉ e.faces := fun h =>
          hold (show m.leftFace a ∈ e.faces by rwa [hface])
        obtain ⟨c,hc,hdc⟩ := A.mem_hole m e d hd
        have hright := F.valid.right_side c hc d hdc
        have hmin (b : m.Dart) (hb : b ∈ c) :
            faceHeight m.toRootedMap (m.leftFace (m.edge d)) ≤
              faceHeight m.toRootedMap (m.leftFace (m.edge b)) := by
          have H := cutoffLayerAlgorithm_hole_min hr hd c hc hdc b hb
          rw [exploredHeight_eq (ih _ hright),
            exploredHeight_eq (ih _ (F.valid.right_side c hc b hb))] at H
          exact WithTop.coe_le_coe.mp H
        rw [hface, faceHeight_discovery_of_hole_min F hc hdc hnew hmin]
        exact ((ih _ hright).peel F d |>.cross
          (by simpa only [m.edge_edge] using (F.peeled_glued ⟨c,hc,hdc⟩).2.2)).rotate
          (by rwa [m.edge_edge])

/-- The ambient-height input for the ordinary and pointed discard bounds. -/
theorem ae_cutoff_firstHalt_exploredPath (q : ℕ → NNReal) (ℓ cutoff : ℕ) :
    ∀ᵐ m ∂boltzmannLaw q ℓ, ∀ k, FirstHalt (cutoffLayerAlgorithm cutoff) m k →
      ∀ d ∈ ((cutoffLayerAlgorithm cutoff).explore m k).sides,
        ExploredPath ((cutoffLayerAlgorithm cutoff).explore m k)
          (faceHeight m.toRootedMap (m.leftFace d)) d := by
  filter_upwards [P64.ae_finiteDart_boltzmannLaw q ℓ] with m hm k _
  let : Finite m.Dart := hm
  exact cutoffLayerAlgorithm_exploredPath m cutoff k

end GrowthFragmentationMartingales.T68W
