/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.LayerAlgorithm
public import GrowthFragmentationMartingales.Proofs.T68.FiniteHistory

public section

open MeasureTheory Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped NNReal
open WithHoles GrowthFragmentationMartingales.P63

namespace GrowthFragmentationMartingales.T68

theorem explore_faces_mono (A : EdgePeelingAlgorithm) (m : BMap) :
    Monotone fun n => (A.explore m n).faces := by
  apply monotone_nat_of_le_succ
  intro n
  rw [EdgePeelingAlgorithm.explore]
  split
  · exact fun _ hx => Or.inr hx
  · exact le_rfl

/-- An isomorphism at a finite reference time restricts to every earlier
exploration state with the same dart map. -/
theorem finite_history_prefix_iso (A : EdgePeelingAlgorithm) {m u : BMap} [Finite m.Dart]
    {i n : ℕ} (hi : i ≤ n) {f : m.Dart → u.Dart}
    (hf : IsIso f (A.explore m n) (A.explore u n)) :
    IsIso f (A.explore m i) (A.explore u i) := by
  have hp := P63.perimeter_pos m
  have he := sideEmbedding_of_isIso hf
  have h := he.image_iso (explore_faces_mono A m hi) (explore_isGlued_mono hp A hi)
    (frontier_of_reachable hp (explore_reachable A m i))
  exact (replay_image A hp he i hi).symm ▸ h

private theorem glued_map_iff {m u : RootedMap} {e : WithHoles m} {s : WithHoles u}
    {f : m.Dart → u.Dart} (hf : IsIso f e s) (hv : Valid e) {d : m.Dart} (hd : d ∈ e.sides) :
    IsGlued s (f d) ↔ IsGlued e d := by
  have same_frontier (hn : m.edge d ∉ e.holes.flatten) :
      f d ∈ s.holes.flatten ↔ d ∈ e.holes.flatten := by
    have hc : across f d = f d := by
      unfold across
      rw [map_cross hf hd hn, u.edge_edge]
    rw [across_flatten hf]
    constructor
    · intro hm
      obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
      obtain ⟨c, hc', hac⟩ := List.mem_flatten.mp ha
      have hs := hv.edge_mem_of_no_hole hd (fun c hc hm =>
        hn (List.mem_flatten.mpr ⟨c, hc, hm⟩))
      rw [← hc] at he
      have heq := hf.bijOn.injOn (hv.right_side c hc' a hac) hs (u.edge.injective he)
      exact m.edge.injective heq ▸ ha
    · exact fun hm => List.mem_map.mpr ⟨d, hm, hc⟩
  have hcross := cross_allowed_iff hf hv hd
  exact ⟨fun h => ⟨hd, fun hm => h.2.1 ((same_frontier (hcross.mp h.2.2)).mpr hm),
      hcross.mp h.2.2⟩,
    fun h => ⟨hf.bijOn.mapsTo hd, fun hm => h.2.1 ((same_frontier h.2.2).mp hm), hcross.mpr h.2.2⟩⟩

private theorem glued_iff_of_finite_representative {u m : BMap} [Finite m.Dart]
    {s : WithHoles u.toRootedMap} {e : WithHoles m.toRootedMap} {f : m.Dart → u.Dart}
    (he : EdgeReachable e) (hf : IsIso f e s) {d : u.Dart} (hd : d ∈ s.sides) :
    IsGlued s d ↔ u.edge d ∉ s.holes.flatten := by
  obtain ⟨b, hb, rfl⟩ := hf.bijOn.surjOn hd
  have hF := frontier_of_reachable (P63.perimeter_pos m) he
  rw [glued_map_iff hf hF.valid hb, isGlued_iff hF hb, cross_allowed_iff hf hF.valid hb]

/-- Glued edges persist across an exploration step, and the selected side is
glued at the next time. The finite map is only used to verify this local claim. -/
theorem explore_glued_step (A : EdgePeelingAlgorithm) {u : BMap} (hu : HasFiniteApproximants u)
    (n : ℕ) {d : u.Dart} (hd : A.next u (A.explore u n) = some d) :
    IsGlued (A.explore u n) ≤ IsGlued (A.explore u (n + 1)) ∧
      IsGlued (A.explore u (n + 1)) (u.edge d) := by
  obtain ⟨m, hm, f, hf⟩ := exists_finite_explore_same A u hu (n + 1)
  let : Finite m.Dart := hm
  have hi := finite_history_prefix_iso A (Nat.le_succ n) hf
  have hv := valid_of_edgeReachable (P63.perimeter_pos m) (explore_reachable A m n)
  have hv' := valid_of_edgeReachable (P63.perimeter_pos m) (explore_reachable A m (n + 1))
  have hs : (A.explore m n).sides ⊆ (A.explore m (n + 1)).sides :=
    fun _ hb => explore_faces_mono A m (Nat.le_succ n) hb
  constructor
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := hi.bijOn.surjOn ha.1
    exact (glued_map_iff hf hv' (hs hb)).mpr
      (explore_isGlued_mono (P63.perimeter_pos m) A (Nat.le_succ n) b
        ((glued_map_iff hi hv hb).mp ha))
  · have H := A.next_eq m u _ _ f (explore_reachable A m n) (explore_reachable A u n) hi
    rw [hd] at H
    cases hb : A.next m (A.explore m n) with
    | none => simp [hb] at H
    | some b =>
      rw [hb, Option.map_some, Option.some.injEq] at H
      obtain ⟨c, hc, hbc⟩ := A.mem_hole m _ _ hb
      have hg := (frontier_of_reachable (P63.perimeter_pos m) (explore_reachable A m n)).peeled_glued
        ⟨c, hc, hbc⟩
      have hg' : IsGlued (A.explore m (n + 1)) (m.edge b) := by
        simpa only [EdgePeelingAlgorithm.explore, hb] using hg
      rw [H]
      simpa only [across, u.edge_edge] using (glued_map_iff hf hv' hg'.1).mpr hg'

theorem exploredPath_step (A : EdgePeelingAlgorithm) {u : BMap}
    (hu : HasFiniteApproximants u) (n : ℕ) {d : u.Dart}
    (hd : A.next u (A.explore u n) = some d) {a : u.Dart} {k : ℕ}
    (h : ExploredPath (A.explore u n) k a) :
    ExploredPath (A.explore u (n + 1)) k a := by
  obtain ⟨m, hm, f, hf⟩ := exists_finite_explore_same A u hu n
  let : Finite m.Dart := hm
  have hv := valid_of_edgeReachable (P63.perimeter_pos u) (explore_reachable A u n)
  have hmono := (explore_glued_step A hu n hd).1
  induction h with
  | root => exact .root
  | face _ ih => exact ih.face
  | cross h hc ih =>
    exact ih.cross (hmono _
      ((glued_iff_of_finite_representative (explore_reachable A m n) hf
        (h.mem_sides hv)).mpr hc)).2.2

/-- On every map with finite bipartite approximants, the state-based heights
agree with the ambient heights throughout layer exploration. -/
theorem layerAlgorithm_exploredPath_of_approximants (u : BMap) (hu : HasFiniteApproximants u)
    (n : ℕ) : ∀ a ∈ (layerAlgorithm.explore u n).sides,
      ExploredPath (layerAlgorithm.explore u n) (faceHeight u.toRootedMap (u.leftFace a)) a := by
  induction n with
  | zero =>
    intro a ha
    have he : u.leftFace a = u.externalFace := ha
    rw [he, (faceHeight_eq_zero _ _).mpr rfl]
    exact (ExploredPath.root (e := WithHoles.start u.toRootedMap)).rotate he
  | succ n ih =>
    let e := layerAlgorithm.explore u n
    have hv := valid_of_edgeReachable (P63.perimeter_pos u) (explore_reachable layerAlgorithm u n)
    cases hd : layerAlgorithm.next u e with
    | none =>
      have he : layerAlgorithm.explore u (n + 1) = e := by
        rw [EdgePeelingAlgorithm.explore, show layerAlgorithm.next u (layerAlgorithm.explore u n) =
          none from hd]
      rw [he]
      exact ih
    | some d =>
      intro a ha
      by_cases hold : a ∈ e.sides
      · exact exploredPath_step layerAlgorithm hu n hd (ih a hold)
      · have ha' : u.leftFace a ∈ insert (u.leftFace d) e.faces := by
          have he : layerAlgorithm.explore u (n + 1) = edgePeel e d := by
            rw [EdgePeelingAlgorithm.explore, show layerAlgorithm.next u (layerAlgorithm.explore u n) =
              some d from hd]
          rw [he] at ha
          exact ha
        have hface := (Set.mem_insert_iff.mp ha').resolve_right hold
        have hnew : u.leftFace d ∉ e.faces := fun h =>
          hold (show u.leftFace a ∈ e.faces by rwa [hface])
        obtain ⟨c, hc, hdc⟩ := layerAlgorithm.mem_hole u e d hd
        have hright := hv.right_side c hc d hdc
        have hmin (b : List u.Dart) (hb : b ∈ e.holes) (v : u.Dart) (hvb : v ∈ b) :
            faceHeight u.toRootedMap (u.leftFace (u.edge d)) ≤
              faceHeight u.toRootedMap (u.leftFace (u.edge v)) := by
          have H := layerAlgorithm_min hd b hb v hvb
          rw [exploredHeight_eq (ih _ hright),
            exploredHeight_eq (ih _ (hv.right_side b hb v hvb))] at H
          exact WithTop.coe_le_coe.mp H
        have hheight := faceHeight_discovery (explore_reachable layerAlgorithm u n) hnew hmin
        rw [hface, hheight]
        have hpath := exploredPath_step layerAlgorithm hu n hd (ih _ hright)
        have hnot := (explore_glued_step layerAlgorithm hu n hd).2.2.2
        have hstep := hpath.cross hnot
        rw [u.edge_edge] at hstep
        exact hstep.rotate hface

theorem layerAlgorithm_next_min_height_of_approximants (u : BMap) (hu : HasFiniteApproximants u)
    (n : ℕ) {d : u.Dart} (hd : layerAlgorithm.next u (layerAlgorithm.explore u n) = some d) :
    ∀ c ∈ (layerAlgorithm.explore u n).holes, ∀ b ∈ c,
    faceHeight u.toRootedMap (u.leftFace (u.edge d)) ≤
      faceHeight u.toRootedMap (u.leftFace (u.edge b)) := by
  let e := layerAlgorithm.explore u n
  have hv := valid_of_edgeReachable (P63.perimeter_pos u) (explore_reachable layerAlgorithm u n)
  obtain ⟨c, hc, hdc⟩ := layerAlgorithm.mem_hole u e d hd
  intro b hb a ha
  have H := layerAlgorithm_min hd b hb a ha
  have hP := layerAlgorithm_exploredPath_of_approximants u hu n
  rw [exploredHeight_eq (hP _ (hv.right_side c hc d hdc)),
    exploredHeight_eq (hP _ (hv.right_side b hb a ha))] at H
  exact WithTop.coe_le_coe.mp H

/-- Only finitely many sites can be peeled below a fixed dual height. Hence the
state-based exploration of any map with finite bipartite approximants reaches
each settled level. -/
theorem layerAlgorithm_attains_dualBall_of_approximants (u : BMap)
    (hu : HasFiniteApproximants u) (r : ℕ) :
    ∃ n : ℕ, (layerAlgorithm.explore u n).faces = {f | faceHeight u.toRootedMap f ≤ r} ∧
      dualBallCycles u.toRootedMap r =
        {s | ∃ c ∈ (layerAlgorithm.explore u n).holes, s = {d | d ∈ c}} := by
  classical
  let E := layerAlgorithm.explore u
  let candidates := (finite_right_faces_below u r).toFinset
  let pending (n : ℕ) := candidates.filter fun d => ¬ IsGlued (E n) (u.edge d)
  have go (k n : ℕ) (hk : (pending n).card = k) (hn : LayerReachable u r (E n)) :
      ∃ j : ℕ, (E j).faces = {f | faceHeight u.toRootedMap f ≤ r} ∧
        dualBallCycles u.toRootedMap r = {s | ∃ c ∈ (E j).holes, s = {d | d ∈ c}} := by
    induction k using Nat.strong_induction_on generalizing n with
    | h k ih =>
      by_cases hstop : ∀ c ∈ (E n).holes, ∀ a ∈ c,
          r ≤ faceHeight u.toRootedMap (u.leftFace (u.edge a))
      · obtain ⟨m, hm, f, hf⟩ := exists_finite_explore_same layerAlgorithm u hu n
        let : Finite m.Dart := hm
        exact ⟨n, hn.faces_eq hstop, hn.cycles_eq_of_finite_representative
          (explore_reachable layerAlgorithm m n) hf hstop⟩
      · simp only [not_forall, not_le, exists_prop] at hstop
        obtain ⟨c, hc, a, ha, hlow⟩ := hstop
        obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp
          (layerAlgorithm_exhaustive u (E n) hn.edgeReachable (List.ne_nil_of_mem hc))
        have hd' := layerAlgorithm.mem_hole u (E n) d hd
        have hmin := layerAlgorithm_next_min_height_of_approximants u hu n hd
        have hlow' := (hmin c hc a ha).trans_lt hlow
        have hstep := explore_glued_step layerAlgorithm hu n hd
        have hnext : E (n + 1) = edgePeel (E n) d := by
          exact (by simp only [E, EdgePeelingAlgorithm.explore, hd])
        have hcard : (pending (n + 1)).card < (pending n).card := by
          apply Finset.card_lt_card
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨?_, ?_⟩
          · intro b hb
            obtain ⟨hbc, hbg⟩ := Finset.mem_filter.mp hb
            exact Finset.mem_filter.mpr ⟨hbc, hbg ∘ hstep.1 _⟩
          · intro heq
            have hdm : d ∈ pending n := by
              refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hlow'.le, ?_⟩
              intro hg
              exact hg.2.2 (by simpa only [u.edge_edge] using List.mem_flatten.mpr hd')
            rw [← heq] at hdm
            exact (Finset.mem_filter.mp hdm).2 hstep.2
        rw [hk] at hcard
        exact ih _ hcard _ rfl (hnext ▸ LayerReachable.peel hn hd' hlow' hmin)
  exact go _ 0 rfl .start

theorem ae_layerAlgorithm_attains_dualBall {q : ℕ → ℝ≥0} {ℓ : ℕ} {μ : MeasureTheory.Measure BMap}
    (hμ : IsInfiniteBoltzmann q ℓ μ) :
    ∀ᵐ u ∂μ, ∀ r : ℕ, ∃ n : ℕ,
      (layerAlgorithm.explore u n).faces = {f | faceHeight u.toRootedMap f ≤ r} ∧
      dualBallCycles u.toRootedMap r =
        {s | ∃ c ∈ (layerAlgorithm.explore u n).holes, s = {d | d ∈ c}} :=
  (ae_hasFiniteApproximants hμ).mono (fun u hu => layerAlgorithm_attains_dualBall_of_approximants u hu)

end GrowthFragmentationMartingales.T68
