/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.InfiniteLayers
public import GrowthFragmentationMartingales.Proofs.T68R.FrozenLabels

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical ENNReal NNReal

namespace GrowthFragmentationMartingales.T68R

open T68

/-- All frontier sides have reached radius r according to the explored
height, which is an observable of the revealed map. -/
@[expose] def LayerSettled (r : ℕ) {m : BMap} (e : WithHoles m.toRootedMap) : Prop :=
  ∀ c ∈ e.holes, ∀ a ∈ c, (r : WithTop ℕ) ≤ exploredHeight e (m.edge a)

/-- The first exploration state settled at radius r. -/
@[expose] def FirstSettled (m : BMap) (r n : ℕ) : Prop :=
  LayerSettled r (layerAlgorithm.explore m n) ∧
    ∀ j < n, ¬ LayerSettled r (layerAlgorithm.explore m j)

theorem layerSettled_iff_of_iso {m u : BMap} {r : ℕ} {e : WithHoles m.toRootedMap}
    {s : WithHoles u.toRootedMap} {f : m.Dart → u.Dart} (he : EdgeReachable e)
    (hf : IsIso f e s) : LayerSettled r e ↔ LayerSettled r s := by
  let V := valid_of_edgeReachable (perimeter_pos m) he
  constructor
  · intro h c hc a ha
    rw [hf.holes] at hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
    rw [exploredHeight_across hf V (V.right_side b hb d hd)]
    exact h b hb d hd
  · intro h c hc a ha
    have H := h (c.map (across f))
      (hf.holes.symm ▸ List.mem_map_of_mem hc) (across f a) (List.mem_map_of_mem ha)
    rwa [exploredHeight_across hf V (V.right_side c hc a ha)] at H

theorem firstSettled_iff_of_same {m u : BMap} [Finite m.Dart] {r n : ℕ}
    (h : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u n)) :
    FirstSettled m r n ↔ FirstSettled u r n := by
  obtain ⟨f, hf⟩ := h
  have H (j : ℕ) (hj : j ≤ n) :=
    layerSettled_iff_of_iso (r := r) (explore_reachable layerAlgorithm m j)
      (finite_history_prefix_iso layerAlgorithm hj hf)
  exact (H n le_rfl).and (forall_congr' fun j =>
    forall_congr' fun hj : j < n => (H j hj.le).not)

theorem firstSettled_unique {m : BMap} {r n k : ℕ}
    (hn : FirstSettled m r n) (hk : FirstSettled m r k) : n = k := by
  rcases lt_trichotomy n k with h | h | h
  · exact (hk.2 n h hn.1).elim
  · exact h
  · exact (hn.2 k h hk.1).elim

private theorem layerSettled_iff_ambient (m : BMap) (hm : HasFiniteApproximants m)
    (r n : ℕ) :
    LayerSettled r (layerAlgorithm.explore m n) ↔
      ∀ c ∈ (layerAlgorithm.explore m n).holes, ∀ a ∈ c,
        r ≤ faceHeight m.toRootedMap (m.leftFace (m.edge a)) := by
  let V := valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m n)
  unfold LayerSettled
  apply forall_congr' fun c => forall_congr' fun hc => forall_congr' fun a => forall_congr' fun ha => ?_
  rw [exploredHeight_eq (layerAlgorithm_exploredPath_of_approximants m hm n _
    (V.right_side c hc a ha))]
  exact WithTop.coe_le_coe

theorem exists_firstSettled (m : BMap) (hm : HasFiniteApproximants m) (r : ℕ) :
    ∃ n, FirstSettled m r n := by
  let E := layerAlgorithm.explore m
  let D := (finite_right_faces_below m r).toFinset
  let pending (n : ℕ) := D.filter (fun d => ¬ IsGlued (E n) (m.edge d))
  have go (k n : ℕ) (hk : (pending n).card = k) :
      ∃ j, LayerSettled r (E j) := by
    induction k using Nat.strong_induction_on generalizing n with
    | h k ih =>
      by_cases hstop : LayerSettled r (E n)
      · exact ⟨n, hstop⟩
      · rw [layerSettled_iff_ambient m hm r n] at hstop
        push Not at hstop
        obtain ⟨c, hc, a, ha, hlow⟩ := hstop
        obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp
          (layerAlgorithm_exhaustive m (E n) (explore_reachable layerAlgorithm m n)
            (List.ne_nil_of_mem hc))
        have hd' := layerAlgorithm.mem_hole m (E n) d hd
        have hmin := layerAlgorithm_next_min_height_of_approximants m hm n hd
        have hstep := explore_glued_step layerAlgorithm hm n hd
        have hcard : (pending (n + 1)).card < (pending n).card := by
          apply Finset.card_lt_card
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨?_, ?_⟩
          · intro b hb
            obtain ⟨hbc, hbg⟩ := Finset.mem_filter.mp hb
            exact Finset.mem_filter.mpr ⟨hbc, hbg ∘ hstep.1 _⟩
          · intro heq
            have hdm : d ∈ pending n := by
              refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
                ((hmin c hc a ha).trans hlow.le), ?_⟩
              intro hg
              exact hg.2.2 (by simpa only [m.edge_edge] using List.mem_flatten.mpr hd')
            rw [← heq] at hdm
            exact (Finset.mem_filter.mp hdm).2 hstep.2
        rw [hk] at hcard
        exact ih _ hcard _ rfl
  have hex := go _ 0 rfl
  exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩

private theorem layerReachable_of_unsettled_prefix (m : BMap) (hm : HasFiniteApproximants m)
    (r n : ℕ) (hn : ∀ j < n, ¬ LayerSettled r (layerAlgorithm.explore m j)) :
    LayerReachable m r (layerAlgorithm.explore m n) := by
  induction n with
  | zero => exact .start
  | succ n ih =>
    have h := hn n (Nat.lt_succ_self _)
    rw [layerSettled_iff_ambient m hm r n] at h
    push Not at h
    obtain ⟨c, hc, a, ha, hlow⟩ := h
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp
      (layerAlgorithm_exhaustive m _ (explore_reachable layerAlgorithm m n) (List.ne_nil_of_mem hc))
    have hmin := layerAlgorithm_next_min_height_of_approximants m hm n hd
    simpa only [EdgePeelingAlgorithm.explore, hd] using
      LayerReachable.peel (ih fun j hj => hn j (hj.trans (Nat.lt_succ_self _)))
        (layerAlgorithm.mem_hole m _ _ hd) ((hmin c hc a ha).trans_lt hlow) hmin

/-- At the observable first settled history the ordered holes enumerate
the dual-ball cycles, also for maps admitting finite approximants. -/
theorem firstSettled_cycles (m : BMap) (hm : HasFiniteApproximants m) {r n : ℕ}
    (hn : FirstSettled m r n) :
    dualBallCycles m.toRootedMap r =
      {s | ∃ c ∈ (layerAlgorithm.explore m n).holes, s = {d | d ∈ c}} := by
  obtain ⟨u, hu, f, hf⟩ := exists_finite_explore_same layerAlgorithm m hm n
  let : Finite u.Dart := hu
  exact (layerReachable_of_unsettled_prefix m hm r n hn.2).cycles_eq_of_finite_representative
    (explore_reachable layerAlgorithm u n) hf ((layerSettled_iff_ambient m hm r n).mp hn.1)

end GrowthFragmentationMartingales.T68R
