/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.ResumeLevel
public import GrowthFragmentationMartingales.Proofs.T68.LayerCycles

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.T68R

open T68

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

private noncomputable def frontierNext {m : RootedMap} (e : WithHoles m) (a : m.Dart) : m.Dart :=
  if h : ∃ k, 1 ≤ k ∧ (m.vertex.symm ^ k) (m.edge a) ∈ e.holes.flatten
  then (m.vertex.symm ^ Nat.find h) (m.edge a) else a

private theorem frontierNext_of_link {m : RootedMap} {e : WithHoles m}
    {a b : m.Dart} (hb : b ∈ e.holes.flatten) (hab : FrontierLink e a b) :
    frontierNext e a = b := by
  obtain ⟨n, hn, hg⟩ := reverse_glued_steps hab
  have hs : (m.vertex.symm ^ (n + 1)) (m.edge a) = b := by
    rw [pow_succ', Equiv.Perm.mul_apply, hn]
    simp [RootedMap.face, m.edge_edge]
  have hex : ∃ k, 1 ≤ k ∧ (m.vertex.symm ^ k) (m.edge a) ∈ e.holes.flatten :=
    ⟨n + 1, by omega, hs ▸ hb⟩
  have hk : Nat.find hex = n + 1 := by
    apply le_antisymm (Nat.find_min' hex ⟨by omega, hs ▸ hb⟩)
    by_contra! hsmall
    have hfound := Nat.find_spec hex
    exact (hg _ (by omega) (by omega)).2.1 hfound.2
  rw [frontierNext, dite_eq_left hex, hk, hs]

private theorem orbit_of_cycle {m : RootedMap} (f : m.Dart → m.Dart)
    (c : List m.Dart) {d : m.Dart}
    (hd : d ∈ c) (hc : Cycle.Chain (fun a b => f a = b) c) :
    {a | ∃ k : ℕ, f^[k] d = a} = {a | a ∈ c} := by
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
    rw [hmod, hi j (by simpa [t] using Nat.lt_succ_of_lt hj), hget j hj]
    exact List.getElem_mem hj
  · intro ha
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp ((hmem a).2 ha)
    exact ⟨j, (hi j _).trans ((hget j hj).trans he)⟩

private theorem chain_imp_of_mem {D : Type*} {c : List D} {R S : D → D → Prop}
    (h : Cycle.Chain R c) (hs : ∀ a ∈ c, ∀ b ∈ c, R a b → S a b) : Cycle.Chain S c := by
  cases c with
  | nil => exact Cycle.Chain.nil _
  | cons a l =>
    rw [Cycle.chain_coe_cons] at h ⊢
    have hsub : ∀ x ∈ a :: (l ++ [a]), x ∈ a :: l := by
      intro x hx
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl h
    exact h.imp_of_mem_imp fun u v hu hv huv => hs u (hsub u hu) v (hsub v hv) huv

private theorem retained_cycle_of_glued_mono {m : BMap} [Finite m.Dart]
    {K J : WithHoles m.toRootedMap} (hJ : EdgeReachable J)
    (hg : IsGlued K ≤ IsGlued J) {c : List m.Dart}
    (hc : c ≠ []) (hs : Cycle.Chain (FrontierLink K) c)
    (hmem : ∀ d ∈ c, d ∈ J.holes.flatten) :
    ∃ d ∈ J.holes, {a | a ∈ c} = {a | a ∈ d} := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil c hc
  obtain ⟨b, hb, hab⟩ := List.mem_flatten.mp (hmem a ha)
  have hc' : Cycle.Chain (fun x y => frontierNext J x = y) c :=
    chain_imp_of_mem hs fun x _ y hy hxy => frontierNext_of_link (hmem y hy)
      (Relation.ReflTransGen.mono (fun u _ h => ⟨hg u h.1, h.2⟩) _ _ hxy)
  have hb' : Cycle.Chain (fun x y => frontierNext J x = y) b :=
    chain_imp_of_mem (frontier_chain_of_reachable hJ b hb) fun _ _ y hy hxy =>
      frontierNext_of_link (List.mem_flatten.mpr ⟨b, hb, hy⟩) hxy
  exact ⟨b, hb, (orbit_of_cycle _ _ ha hc').symm.trans (orbit_of_cycle _ _ hab hb')⟩

/-- A ball cycle none of whose darts was glued at the cutoff is present
at the resumed level crossing. The condition uses the original cutoff
frontier, and allows the continuation to start with faces above radius r. -/
theorem resumed_level_contains_cycle {m : BMap} [Finite m.Dart] {r : ℕ}
    {H J : WithHoles m.toRootedMap} (hJ : EdgeReachable J)
    (hball : {f | faceHeight m.toRootedMap f ≤ r} ⊆ J.faces)
    (hnew : ∀ d, IsGlued J d → IsGlued H d ∨
      faceHeight m.toRootedMap (m.leftFace d) < r ∨
      faceHeight m.toRootedMap (m.leftFace (m.edge d)) < r)
    (hhigh : ∀ c ∈ J.holes, ∀ d ∈ c, r ≤ faceHeight m.toRootedMap (m.leftFace (m.edge d)))
    (D : dualBallCycles m.toRootedMap r) (hD : ∀ d ∈ D.val, ¬ IsGlued H d) :
    ∃ c ∈ J.holes, D.val = {a | a ∈ c} := by
  obtain ⟨K, hK, hstop, hfaces, hcy⟩ := exists_dualBall_layer m r
  let VK := frontier_of_reachable (perimeter_pos m) hK.edgeReachable
  let VJ := frontier_of_reachable (perimeter_pos m) hJ
  have hg : IsGlued K ≤ IsGlued J := by
    intro d hd
    have ha := hd.1
    have ha' := ((isGlued_edge VK _).mpr hd).1
    have hl := hK.faces_subset ha
    have hr := hK.faces_subset ha'
    change faceHeight m.toRootedMap (m.leftFace d) ≤ r at hl
    change faceHeight m.toRootedMap (m.leftFace (m.edge d)) ≤ r at hr
    by_cases hlt : faceHeight m.toRootedMap (m.leftFace d) < r
    · apply (isGlued_iff VJ (hball hl)).mpr
      intro h
      obtain ⟨c, hc, hdc⟩ := List.mem_flatten.mp h
      have hh := hhigh c hc _ hdc
      rw [m.edge_edge] at hh
      omega
    · by_cases hlt' : faceHeight m.toRootedMap (m.leftFace (m.edge d)) < r
      · apply (isGlued_edge VJ _).mp
        apply (isGlued_iff VJ (hball hr)).mpr
        rw [m.edge_edge]
        intro h
        obtain ⟨c, hc, hdc⟩ := List.mem_flatten.mp h
        exact hlt'.not_ge (hhigh c hc _ hdc)
      · exact (hd.2.1 ((hK.frontier_eq hstop d).mpr ⟨by omega, by omega⟩)).elim
  have hD' : D.val ∈ {s | ∃ c ∈ K.holes, s = {d | d ∈ c}} := by
    rw [← hcy]
    exact D.property
  obtain ⟨c, hc, he⟩ := hD'
  rw [he]
  refine retained_cycle_of_glued_mono hJ hg (VK.valid.nonempty _ hc)
    (frontier_chain_of_reachable hK.edgeReachable c hc) fun d hd => ?_
  have hballD := (hK.frontier_eq hstop d).mp (List.mem_flatten.mpr ⟨c, hc, hd⟩)
  have hJside : m.edge d ∈ J.sides := hball hballD.1.le
  by_contra hno
  have hgl := (isGlued_edge VJ d).mp ((isGlued_iff VJ hJside).mpr
    (by simpa only [m.edge_edge] using hno))
  rcases hnew d hgl with h | h | h
  · exact hD d (show d ∈ D.val by rwa [he]) h
  · exact h.not_ge hballD.2
  · exact h.not_ge hballD.1.ge

end GrowthFragmentationMartingales.T68R
