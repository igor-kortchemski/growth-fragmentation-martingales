/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.InfiniteLayers
public import GrowthFragmentationMartingales.Proofs.T68.TurnSelection
public import GrowthFragmentationMartingales.Proofs.T68.PeelingCylinder
public import GrowthFragmentationMartingales.Proofs.T68.Reference

public section

open PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles GrowthFragmentationMartingales.P63

namespace GrowthFragmentationMartingales.T68

/-- A boundary has one lower and one upper block at level `r`, with the origin
of the stored cyclic list allowed to lie inside either block. -/
@[expose] def CycleLayerBlocks {D : Type*} (h : D → ℕ) (r : ℕ) (c : List D) : Prop :=
  ∃ upper lower, c ~r upper ++ lower ∧
    (∀ a ∈ upper, h a = r + 1) ∧ (∀ a ∈ lower, h a = r)

private theorem CycleLayerBlocks.height {D : Type*} {h : D → ℕ} {r : ℕ} {c : List D}
    (hc : CycleLayerBlocks h r c) {a : D} (ha : a ∈ c) : h a = r ∨ h a = r + 1 := by
  obtain ⟨upper, lower, hrot, hu, hl⟩ := hc
  exact ((List.mem_append.mp (hrot.mem_iff.mp ha)).imp (hu a) (hl a)).symm

private theorem CycleLayerBlocks.of_turnArc {D : Type*} {h : D → ℕ} {r : ℕ} {c : List D}
    (hc : TurnArc (fun a => decide (h a = r)) c)
    (hh : ∀ a ∈ c, h a = r ∨ h a = r + 1) : CycleLayerBlocks h r c := by
  obtain ⟨upper, lower, rfl, hu, hl⟩ := hc
  exact ⟨upper, lower, .refl _, fun a ha =>
    (hh a (List.mem_append_left _ ha)).resolve_left (decide_eq_false_iff_not.mp (hu a ha)),
    fun a ha => of_decide_eq_true (hl a ha)⟩

private theorem arc_of_cycleLayerBlocks {m : BMap} {n r : ℕ} (hm : HasFiniteApproximants m)
    {d : m.Dart} (hd : layerAlgorithm.next m (layerAlgorithm.explore m n) = some d)
    {c : List m.Dart} (hc : c ∈ (layerAlgorithm.explore m n).holes) (hdc : d ∈ c)
    (hf : Frontier (layerAlgorithm.explore m n))
    (hblock : CycleLayerBlocks (fun a => faceHeight m.toRootedMap (m.leftFace (m.edge a))) r c)
    (hlo : faceHeight m.toRootedMap (m.leftFace (m.edge d)) = r) :
    TurnArc (fun a => decide (faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)) (after d c) := by
  let e := layerAlgorithm.explore m n
  let h (a : m.Dart) := faceHeight m.toRootedMap (m.leftFace (m.edge a))
  have he (a : m.Dart) (ha : a ∈ c) : exploredHeight e (m.edge a) = (h a : WithTop ℕ) :=
    exploredHeight_eq (layerAlgorithm_exploredPath_of_approximants m hm n _
      (hf.valid.right_side c hc a ha))
  obtain ⟨upper, lower, hrot, hu, hl⟩ := hblock
  have hn : lower ≠ [] := by
    intro he
    have H := hrot.mem_iff.mp hdc
    rw [he, List.append_nil] at H
    exact (Nat.ne_of_lt (Nat.lt_succ_self r)) (hlo.symm.trans (hu d H))
  let a := lower.getLast hn
  have hsplit : lower.dropLast ++ [a] = lower := List.dropLast_concat_getLast hn
  have hrot' : c ~r a :: (upper ++ lower.dropLast) := by
    calc
      c ~r upper ++ lower := hrot
      _ = (upper ++ lower.dropLast) ++ [a] := by rw [List.append_assoc, hsplit]
      _ ~r a :: (upper ++ lower.dropLast) := List.isRotated_concat _ _
  have H := layerAlgorithm_turnArc hf hd hc hdc hrot' r
    ((he a (hrot.mem_iff.mpr (List.mem_append_right _ (List.getLast_mem hn)))).trans
      (congrArg (fun x : ℕ => (x : WithTop ℕ)) (hl a (List.getLast_mem hn))))
    (fun x hx => (he x (hrot.mem_iff.mpr (List.mem_append_left _ hx))).trans
      (congrArg (fun x : ℕ => (x : WithTop ℕ)) (hu x hx)))
    (fun x hx => (he x (hrot.mem_iff.mpr (List.mem_append_right _ (List.dropLast_subset _ hx)))).trans
      (congrArg (fun x : ℕ => (x : WithTop ℕ)) (hl x (List.dropLast_subset _ hx))))
    ((he d hdc).trans (congrArg (fun x : ℕ => (x : WithTop ℕ)) hlo))
  obtain ⟨u, v, hs, hu', hv'⟩ := H
  have hmem {x : m.Dart} (hx : x ∈ after d c) : x ∈ c := by
    have H := List.mem_cons_of_mem d hx
    rwa [cons_after hdc, List.mem_rotate] at H
  refine ⟨u, v, hs, ?_, ?_⟩
  · intro x hx
    apply decide_eq_false
    intro heq
    exact (decide_eq_false_iff_not.mp (hu' x hx))
      ((he x (hmem (hs ▸ List.mem_append_left v hx))).trans
        (congrArg (fun x : ℕ => (x : WithTop ℕ)) heq))
  · intro x hx
    exact decide_eq_true (WithTop.coe_inj.mp
      ((he x (hmem (hs ▸ List.mem_append_right u hx))).symm.trans (of_decide_eq_true (hv' x hx))))

/-- For a finite map, the clockwise algorithm preserves the lower and upper
blocks on every boundary as long as it peels at the fixed height `r`. -/
theorem layerAlgorithm_preserves_cycleLayerBlocks {m : BMap} [Finite m.Dart]
    {n r : ℕ} {d : m.Dart}
    (hd : layerAlgorithm.next m (layerAlgorithm.explore m n) = some d)
    (hlo : faceHeight m.toRootedMap (m.leftFace (m.edge d)) = r)
    (h : ∀ c ∈ (layerAlgorithm.explore m n).holes,
      CycleLayerBlocks (fun a => faceHeight m.toRootedMap (m.leftFace (m.edge a))) r c) :
    ∀ c ∈ (layerAlgorithm.explore m (n + 1)).holes,
      CycleLayerBlocks (fun a => faceHeight m.toRootedMap (m.leftFace (m.edge a))) r c := by
  classical
  have hm := finite_hasFiniteApproximants m
  let e := layerAlgorithm.explore m n
  let H (a : m.Dart) := faceHeight m.toRootedMap (m.leftFace (m.edge a))
  let low (a : m.Dart) := decide (H a = r)
  have he := explore_reachable layerAlgorithm m n
  have hf := frontier_of_reachable (perimeter_pos m) he
  obtain ⟨cy, hc, hdc⟩ := layerAlgorithm.mem_hole m e d hd
  obtain ⟨l, s, hcy⟩ := List.append_of_mem hc
  have harc : TurnArc low (after d cy) := arc_of_cycleLayerBlocks hm hd hc hdc hf (h cy hc) hlo
  have hh (a : m.Dart) (ha : a ∈ (edgePeel e d).holes.flatten) : H a = r ∨ H a = r + 1 := by
    rcases hf.peel_frontier_support ha with ha | ⟨hnew, ha⟩
    · obtain ⟨c, hc, hm⟩ := List.mem_flatten.mp ha
      exact (h c hc).height hm
    · right
      change m.leftFace d ∉ e.faces at hnew
      unfold H
      rw [ha, faceHeight_discovery he hnew (layerAlgorithm_next_min_height_of_approximants m hm n hd), hlo]
  have hnext : layerAlgorithm.explore m (n + 1) = edgePeel e d := by
    rw [EdgePeelingAlgorithm.explore, hd]
  have hr := holes_peel_at hf hcy hdc
  intro c hc'
  have hc' : c ∈ (edgePeel e d).holes := hnext ▸ hc'
  rw [hr, List.mem_append, List.mem_append] at hc'
  rcases hc' with (hl | hc') | hs
  · exact h c (hcy.symm ▸ List.mem_append_left _ hl)
  · apply CycleLayerBlocks.of_turnArc (h := H)
    · by_cases hface : m.leftFace d ∈ e.faces
      · have ho := hf.opposite_mem hc hdc hface
        have ha : m.edge d ∈ after d cy := by
          have HH : m.edge d ∈ d :: after d cy := by rwa [cons_after hdc, List.mem_rotate]
          exact (List.mem_cons.mp HH).resolve_left (m.edge_ne _)
        obtain ⟨front, back, hs, _, _, _, hfront, hback⟩ :=
          peelHole_gluing_turn low (decide_eq_true hlo) harc hface ha
        rw [hs] at hc'
        have HC := (List.mem_filter.mp hc').1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at HC
        exact HC.elim (fun h => h.symm ▸ hfront) (fun h => h.symm ▸ hback)
      · obtain ⟨out, hout, _, ht⟩ := peelHole_discovery_turn he hface
          (layerAlgorithm_next_min_height_of_approximants m hm n hd) low
          (fun a => by
            change decide (H a = r) = true ↔ H a = _
            rw [hlo, decide_eq_true_eq]) harc
        rw [hout, List.mem_singleton] at hc'
        exact hc'.symm ▸ ht
    · intro a ha
      have hmem : c ∈ (edgePeel e d).holes := by
        rw [hr]
        exact List.mem_append_left _ (List.mem_append_right _ hc')
      exact hh a (List.mem_flatten.mpr ⟨c, hmem, ha⟩)
  · exact h c (hcy.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hs))

private theorem CycleLayerBlocks.of_uniform {D : Type*} {h : D → ℕ} {r : ℕ} {c : List D}
    (hc : ∀ a ∈ c, h a = r) : CycleLayerBlocks h r c :=
  ⟨[], c, by simpa only [List.nil_append] using List.IsRotated.refl c, by simp, hc⟩

/-- At every finite-map exploration time there are at most two successive
ambient heights along the frontier, and each cycle has its two height blocks. -/
theorem layerAlgorithm_cycleLayerBlocks {m : BMap} [Finite m.Dart] (n : ℕ) :
    ∃ r : ℕ, ∀ c ∈ (layerAlgorithm.explore m n).holes,
      CycleLayerBlocks (fun a => faceHeight m.toRootedMap (m.leftFace (m.edge a))) r c := by
  let H (a : m.Dart) := faceHeight m.toRootedMap (m.leftFace (m.edge a))
  induction n with
  | zero =>
    refine ⟨0, fun c hc => CycleLayerBlocks.of_uniform ?_⟩
    intro a ha
    have hv := valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m 0)
    exact (faceHeight_eq_zero _ _).mpr (hv.right_side c hc a ha)
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    cases hd : layerAlgorithm.next m (layerAlgorithm.explore m n) with
    | none =>
      refine ⟨r, ?_⟩
      rw [EdgePeelingAlgorithm.explore, hd]
      exact hr
    | some d =>
      obtain ⟨c, hc, hdc⟩ := layerAlgorithm.mem_hole m _ d hd
      rcases (hr c hc).height hdc with hmin | hmin
      · exact ⟨r, layerAlgorithm_preserves_cycleLayerBlocks hd hmin hr⟩
      · have hb := layerAlgorithm_next_min_height_of_approximants m (finite_hasFiniteApproximants m) n hd
        refine ⟨r + 1, layerAlgorithm_preserves_cycleLayerBlocks hd hmin ?_⟩
        intro c hc
        apply CycleLayerBlocks.of_uniform
        intro a ha
        rcases (hr c hc).height ha with hl | hu
        · have hh : r + 1 ≤ H a := hmin ▸ hb c hc a ha
          change H a = r at hl
          omega
        · exact hu

/-- The two-block invariant transports from finite histories to every
exploration of a map with finite bipartite approximants. -/
theorem layerAlgorithm_cycleLayerBlocks_of_approximants (m : BMap) (hm : HasFiniteApproximants m)
    (n : ℕ) :
    ∃ r : ℕ, ∀ c ∈ (layerAlgorithm.explore m n).holes,
      CycleLayerBlocks (fun a => faceHeight m.toRootedMap (m.leftFace (m.edge a))) r c := by
  obtain ⟨u, hfin, f, hf⟩ := exists_finite_explore_same layerAlgorithm m hm n
  let : Finite u.Dart := hfin
  have huv := valid_of_edgeReachable (perimeter_pos u) (explore_reachable layerAlgorithm u n)
  have hmv := valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m n)
  obtain ⟨r, hr⟩ := layerAlgorithm_cycleLayerBlocks (m := u) n
  refine ⟨r, ?_⟩
  intro c hc
  rw [hf.holes] at hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
  obtain ⟨v, w, hrot, hv, hw⟩ := hr b hb
  have hh (a : u.Dart) (ha : a ∈ b) :
      faceHeight m.toRootedMap (m.leftFace (m.edge (across f a))) =
        faceHeight u.toRootedMap (u.leftFace (u.edge a)) := by
    have H := exploredHeight_across hf huv (huv.right_side b hb a ha)
    have hbm : b.map (across f) ∈ (layerAlgorithm.explore m n).holes := by
      rw [hf.holes]
      exact List.mem_map_of_mem hb
    rw [exploredHeight_eq (layerAlgorithm_exploredPath_of_approximants m hm n _
      (hmv.right_side _ hbm _ (List.mem_map_of_mem ha))),
      exploredHeight_eq (layerAlgorithm_exploredPath_of_approximants u
        (finite_hasFiniteApproximants u) n _ (huv.right_side b hb a ha))] at H
    exact WithTop.coe_inj.mp H
  refine ⟨v.map (across f), w.map (across f), ?_, ?_, ?_⟩
  · rw [← List.map_append]
    exact hrot.map _
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact (hh x (hrot.mem_iff.mpr (List.mem_append_left _ hx))).trans (hv x hx)
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact (hh x (hrot.mem_iff.mpr (List.mem_append_right _ hx))).trans (hw x hx)

/-- The dart actually selected leaves an upper-then-lower arc, so the local
one-turn discovery and gluing formulas apply at that dart. -/
theorem layerAlgorithm_selected_turnArc (m : BMap) (hm : HasFiniteApproximants m)
    {n : ℕ} {d : m.Dart} (hd : layerAlgorithm.next m (layerAlgorithm.explore m n) = some d)
    {c : List m.Dart} (hc : c ∈ (layerAlgorithm.explore m n).holes) (hdc : d ∈ c) :
    TurnArc (fun a => decide (faceHeight m.toRootedMap (m.leftFace (m.edge a)) =
      faceHeight m.toRootedMap (m.leftFace (m.edge d)))) (after d c) := by
  obtain ⟨u, hfin, f, hf⟩ := exists_finite_explore_same layerAlgorithm m hm n
  let : Finite u.Dart := hfin
  have hreach := explore_reachable layerAlgorithm u n
  have hF := frontier_of_same hf (frontier_of_reachable (perimeter_pos u) hreach)
    (valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m n))
    (frontier_chain_of_reachable hreach)
  obtain ⟨r, hr⟩ := layerAlgorithm_cycleLayerBlocks_of_approximants m hm n
  have hsel := layerAlgorithm_next_min_height_of_approximants m hm n hd
  refine arc_of_cycleLayerBlocks hm hd hc hdc hF ?_ rfl
  rcases (hr c hc).height hdc with hl | hu
  · rw [hl]
    exact hr c hc
  · apply CycleLayerBlocks.of_uniform
    intro a ha
    rcases (hr c hc).height ha with hl | hh
    · have h := hsel c hc a ha
      omega
    · exact hh.trans hu.symm

private theorem cast_sub_eq_max (a b : ℕ) : ((a - b : ℕ) : ℝ) = max 0 ((a : ℝ) - b) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h, max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_left (sub_nonpos.mpr (by exact_mod_cast h))]

/-- At the actual clockwise selection, keeping the back of a gluing uses
orientation `false` and keeping the front uses orientation `true`. When the
discarded length is `2j`, the signed increment is `-j-1`. -/
theorem layerAlgorithm_gluing_consumption (m : BMap) (hm : HasFiniteApproximants m)
    {n : ℕ} {d : m.Dart} (hd : layerAlgorithm.next m (layerAlgorithm.explore m n) = some d)
    {c : List m.Dart} (hc : c ∈ (layerAlgorithm.explore m n).holes) (hdc : d ∈ c)
    (hf : m.leftFace d ∈ (layerAlgorithm.explore m n).faces) (ha : m.edge d ∈ after d c) :
    let low : m.Dart → Bool := fun a => decide (faceHeight m.toRootedMap (m.leftFace (m.edge a)) =
      faceHeight m.toRootedMap (m.leftFace (m.edge d)))
    ∃ front back : List m.Dart,
      peelHole (layerAlgorithm.explore m n).faces d (after d c) = [front, back].filter (· ≠ []) ∧
      (∀ j : ℕ, front.length = 2 * j → (back.countP low : ℝ) =
        min (back.length : ℝ) (max 0 ((c.countP low : ℝ) - orientedConsumption (Int.negSucc j) false))) ∧
      (∀ j : ℕ, back.length = 2 * j → (front.countP low : ℝ) =
        min (front.length : ℝ) (max 0 ((c.countP low : ℝ) - orientedConsumption (Int.negSucc j) true))) := by
  classical
  dsimp only
  let low : m.Dart → Bool := fun a => decide (faceHeight m.toRootedMap (m.leftFace (m.edge a)) =
    faceHeight m.toRootedMap (m.leftFace (m.edge d)))
  have ht := layerAlgorithm_selected_turnArc m hm hd hc hdc
  obtain ⟨front, back, hs, hb, hp, _, _, _⟩ :=
    peelHole_gluing_turn low (decide_eq_true rfl) ht hf ha
  have he : (d :: after d c).countP low = c.countP low := by
    rw [cons_after hdc]
    exact (List.rotate_perm _ _).countP_eq _
  rw [he] at hb hp
  refine ⟨front, back, hs, ?_, ?_⟩
  · intro j _
    rw [hb, Nat.cast_min, cast_sub_eq_max]
    simp [orientedConsumption, low]
  · intro j hj
    rw [show c.countP low - 1 - (back.length + 1) = c.countP low - (back.length + 2) by omega] at hp
    rw [hp, Nat.cast_min, cast_sub_eq_max, hj, Nat.cast_add, Nat.cast_mul]
    have hj' : Int.negSucc j < 0 := by omega
    simp only [orientedConsumption, true_and, ite_eq_left hj', Int.cast_negSucc, Nat.cast_ofNat,
      low]
    push_cast
    ring_nf

/-- On a discovery the actual clockwise selection consumes exactly one
lower edge. All fresh edges are at the next height. -/
theorem layerAlgorithm_discovery_consumption (m : BMap) (hm : HasFiniteApproximants m)
    {n : ℕ} {d : m.Dart} (hd : layerAlgorithm.next m (layerAlgorithm.explore m n) = some d)
    {c : List m.Dart} (hc : c ∈ (layerAlgorithm.explore m n).holes) (hdc : d ∈ c)
    (hf : m.leftFace d ∉ (layerAlgorithm.explore m n).faces) :
    let low : m.Dart → Bool := fun a => decide (faceHeight m.toRootedMap (m.leftFace (m.edge a)) =
      faceHeight m.toRootedMap (m.leftFace (m.edge d)))
    ∃ out : List m.Dart, peelHole (layerAlgorithm.explore m n).faces d (after d c) = [out] ∧
      ∀ k : ℕ, ∀ b : Bool, (out.countP low : ℝ) =
        min (out.length : ℝ) (max 0 ((c.countP low : ℝ) - orientedConsumption k b)) := by
  dsimp only
  let low : m.Dart → Bool := fun a => decide (faceHeight m.toRootedMap (m.leftFace (m.edge a)) =
    faceHeight m.toRootedMap (m.leftFace (m.edge d)))
  obtain ⟨out, hout, hcount, _⟩ := peelHole_discovery_turn (explore_reachable layerAlgorithm m n) hf
    (layerAlgorithm_next_min_height_of_approximants m hm n hd) low (fun _ => decide_eq_true_iff)
    (layerAlgorithm_selected_turnArc m hm hd hc hdc)
  have he : (d :: after d c).countP low = c.countP low := by
    rw [cons_after hdc]
    exact (List.rotate_perm _ _).countP_eq _
  have hn : (out.countP low : ℝ) ≤ out.length := by exact_mod_cast List.countP_le_length
  refine ⟨out, hout, fun k b => ?_⟩
  have hnonneg : ¬ (k : ℤ) < 0 := by omega
  simp only [orientedConsumption, hnonneg, and_false, ite_false]
  rw [← Nat.cast_one, ← cast_sub_eq_max, ← he, ← hcount, min_eq_right hn]

end GrowthFragmentationMartingales.T68
