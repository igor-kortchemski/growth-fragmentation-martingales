/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.DualBall

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63

namespace GrowthFragmentationMartingales.T68

private theorem reverse_glued_steps {m : RootedMap} {e : WithHoles m} {x y : m.Dart}
    (h : Relation.ReflTransGen (GluedVertexStep e) x y) :
    ∃ n : ℕ, (m.vertex.symm ^ n) y = x ∧
      ∀ k, 0 < k → k ≤ n → IsGlued e ((m.vertex.symm ^ k) y) := by
  induction h with
  | refl => exact ⟨0, by simp, fun k hk hk' => False.elim (by omega)⟩
  | @tail z y _ hz ih =>
    obtain ⟨n, hn, hng⟩ := ih
    obtain ⟨hg, rfl⟩ := hz
    have hback : m.vertex.symm (m.face (m.edge z)) = z := by
      simp [RootedMap.face, m.edge_edge]
    refine ⟨n + 1, ?_, ?_⟩
    · simpa only [pow_succ, Equiv.Perm.mul_apply, hback] using hn
    · intro k hk hk'
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [pow_succ, Equiv.Perm.mul_apply, hback]
      by_cases hj : j = 0
      · simpa only [hj, pow_zero, Equiv.Perm.one_apply] using hg
      · exact hng j (by omega) (by omega)

private theorem next_of_link {m : RootedMap} {e : WithHoles m} {r : ℕ}
    (hf : ∀ a, a ∈ e.holes.flatten ↔ IsDualBallDart m r a)
    {a b : m.Dart} (hb : b ∈ e.holes.flatten) (hab : FrontierLink e a b) :
    dualBallNext m r a = b := by
  classical
  obtain ⟨n, hn, hg⟩ := reverse_glued_steps hab
  have hs : (m.vertex.symm ^ (n + 1)) (m.edge a) = b := by
    rw [pow_succ', Equiv.Perm.mul_apply, hn]
    simp [RootedMap.face, m.edge_edge]
  have hex : ∃ k, 1 ≤ k ∧ IsDualBallDart m r ((m.vertex.symm ^ k) (m.edge a)) :=
    ⟨n + 1, by omega, hs ▸ (hf b).1 hb⟩
  have hk : Nat.find hex = n + 1 := by
    apply le_antisymm (Nat.find_min' hex ⟨by omega, hs ▸ (hf b).1 hb⟩)
    by_contra! hsmall
    have hfound := Nat.find_spec hex
    exact (hg _ (by omega) (by omega)).2.1 ((hf _).2 hfound.2)
  unfold dualBallNext
  rw [dite_eq_left hex, hk, hs]

private theorem orbit_of_cycle {m : RootedMap} (f : m.Dart → m.Dart)
    (c : List m.Dart) {d : m.Dart}
    (hd : d ∈ c) (hc : Cycle.Chain (fun a b => f a = b) c) :
    {a | ∃ k : ℕ, f^[k] d = a} = {a | a ∈ c} := by
  classical
  let l := WithHoles.after (T := m) d c
  have hrot : d :: l = c.rotate (c.idxOf d) := cons_after hd
  have hmem (a : m.Dart) : a ∈ d :: l ↔ a ∈ c := by rw [hrot, List.mem_rotate]
  have hcyc : Cycle.Chain (fun a b => f a = b) (d :: l) := by
    rw [hrot, ← Cycle.coe_eq_coe.mpr ⟨_, rfl⟩]
    exact hc
  let t := d :: (l ++ [d])
  have ht : t.IsChain (fun a b => f a = b) := (Cycle.chain_coe_cons ..).mp hcyc
  have hi (n : ℕ) (hn : n < t.length) : f^[n] d = t[n] := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      exact ht.getElem n hn
  have hper : f^[(d :: l).length] d = d := by
    have hn : (d :: l).length < t.length := by simp [t]
    rw [hi _ hn]
    simp [t, List.getElem_append_right]
  have hget (j : ℕ) (hj : j < (d :: l).length) :
      t[j]'(by simpa [t] using Nat.lt_succ_of_lt hj) = (d :: l)[j] := by
    change ((d :: l) ++ [d])[j]'(by rw [List.length_append]; omega) = (d :: l)[j]
    exact List.getElem_append_left hj
  ext a
  constructor
  · rintro ⟨n, rfl⟩
    apply (hmem _).1
    let j := n % (d :: l).length
    have hj : j < (d :: l).length := Nat.mod_lt _ (by simp)
    have hmod : f^[n] d = f^[j] d := by
      have hperiod : Function.IsPeriodicPt f (d :: l).length d := hper
      exact (hperiod.iterate_mod_apply n).symm
    rw [hmod, hi j (by simpa [t] using Nat.lt_succ_of_lt hj)]
    rw [hget j hj]
    exact List.getElem_mem hj
  · intro ha
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp ((hmem a).2 ha)
    exact ⟨j, (hi j _).trans ((hget j hj).trans he)⟩

/-- At the end of a layer, the frozen cycles agree with the
peeling cycles as sets of darts. The frontier order agrees with the frozen successor. -/
theorem LayerReachable.cycles_eq_of_links {m : BMap} {r : ℕ}
    {e : WithHoles m.toRootedMap} (h : LayerReachable m r e)
    (hstop : ∀ c ∈ e.holes, ∀ d ∈ c, r ≤ faceHeight m.toRootedMap (m.leftFace (m.edge d)))
    (hrev : ∀ a ∈ e.holes.flatten, a ∈ e.sides → m.edge a ∈ e.holes.flatten)
    (hlinks : ∀ c ∈ e.holes, Cycle.Chain (FrontierLink e) c) :
    dualBallCycles m.toRootedMap r = {s | ∃ c ∈ e.holes, s = {d | d ∈ c}} := by
  let next := dualBallNext m.toRootedMap r
  have hchain (c : List m.Dart) (hc : c ∈ e.holes) :
      Cycle.Chain (fun a b => next a = b) c := by
    have H := hlinks c hc
    have H' : Cycle.Chain (fun a b => FrontierLink e a b ∧ b ∈ c) c := by
      cases c with
      | nil => trivial
      | cons x xs =>
        rw [Cycle.chain_coe_cons] at H ⊢
        apply List.isChain_iff_getElem.mpr
        intro j hj
        refine ⟨H.getElem j hj, ?_⟩
        have hm := List.getElem_mem hj
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm ⊢
        exact hm.elim Or.inl (fun h => h.elim Or.inr Or.inl)
    have himp : (fun a b => FrontierLink e a b ∧ b ∈ c) ≤ (fun a b => next a = b) :=
      fun a b hh => next_of_link (h.frontier_eq_of_reverse hstop hrev)
        (List.mem_flatten.mpr ⟨c, hc, hh.2⟩) hh.1
    exact Cycle.chain_mono himp (c : Cycle m.Dart) H'
  ext s
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨c, hc, hdc⟩ := List.mem_flatten.mp ((h.frontier_eq_of_reverse hstop hrev d).2 hd)
    exact ⟨c, hc, orbit_of_cycle next c hdc (hchain c hc)⟩
  · rintro ⟨c, hc, rfl⟩
    have hne := (valid_of_edgeReachable (perimeter_pos m) h.edgeReachable).nonempty c hc
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil c hne
    exact ⟨d, (h.frontier_eq_of_reverse hstop hrev d).1 (List.mem_flatten.mpr ⟨c, hc, hd⟩),
      (orbit_of_cycle next c hd (hchain c hc)).symm⟩

theorem LayerReachable.cycles_eq {m : BMap} [Finite m.Dart] {r : ℕ}
    {e : WithHoles m.toRootedMap} (h : LayerReachable m r e)
    (hstop : ∀ c ∈ e.holes, ∀ d ∈ c, r ≤ faceHeight m.toRootedMap (m.leftFace (m.edge d))) :
    dualBallCycles m.toRootedMap r = {s | ∃ c ∈ e.holes, s = {d | d ∈ c}} := by
  refine h.cycles_eq_of_links hstop ?_ (frontier_chain_of_reachable h.edgeReachable)
  intro b hb hs
  obtain ⟨c, hc, hbc⟩ := List.mem_flatten.mp hb
  exact List.mem_flatten.mpr ⟨c, hc,
    (frontier_of_reachable (perimeter_pos m) h.edgeReachable).opposite_mem hc hbc hs⟩

/-- The perimeter of a frozen cycle is the length of its peeling list. -/
theorem LayerReachable.cycle_ncard {m : BMap} [Finite m.Dart] {r : ℕ}
    {e : WithHoles m.toRootedMap} (h : LayerReachable m r e) {c : List m.Dart}
    (hc : c ∈ e.holes) : {d | d ∈ c}.ncard = c.length := by
  classical
  have hn := (List.nodup_flatten.mp
    (frontier_of_reachable (perimeter_pos m) h.edgeReachable).nodup).1 c hc
  have hcoe : {d | d ∈ c} = (c.toFinset : Set m.Dart) := by ext; simp
  rw [hcoe, Set.ncard_coe_finset, List.toFinset_card_of_nodup hn]

/-- The finite layer exploration realizes the frozen ball at each integer radius. -/
theorem exists_dualBall_layer (m : BMap) [Finite m.Dart] (r : ℕ) :
    ∃ e : WithHoles m.toRootedMap, LayerReachable m r e ∧
      (∀ c ∈ e.holes, ∀ d ∈ c, r ≤ faceHeight m.toRootedMap (m.leftFace (m.edge d))) ∧
      e.faces = {f | faceHeight m.toRootedMap f ≤ r} ∧
      dualBallCycles m.toRootedMap r = {s | ∃ c ∈ e.holes, s = {d | d ∈ c}} := by
  obtain ⟨e, he, hstop⟩ := exists_layer_state m r
  exact ⟨e, he, hstop, he.faces_eq hstop, he.cycles_eq hstop⟩

end GrowthFragmentationMartingales.T68
