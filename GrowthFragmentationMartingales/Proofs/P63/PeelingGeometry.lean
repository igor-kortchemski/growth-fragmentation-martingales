/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.Filling

@[expose] public section

open Function Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.P63

variable {m : BMap}

private theorem split_arc {l : List m.Dart} {a b : m.Dart} (hb : b ≠ a) :
    b ∈ [l.takeWhile (fun x => decide (x ≠ a)), (l.dropWhile (fun x => decide (x ≠ a))).drop 1].flatten ↔ b ∈ l := by
  classical
  let p : m.Dart → Bool := fun x => decide (x ≠ a)
  change b ∈ [l.takeWhile p, (l.dropWhile p).drop 1].flatten ↔ b ∈ l
  have h := List.takeWhile_append_dropWhile (p := p) (l := l)
  have he (r : List m.Dart) : b ∈ (r.dropWhile p).drop 1 ↔ b ∈ r.dropWhile p := by
    induction r with
    | nil => simp
    | cons x xs ih =>
      by_cases hx : x = a
      · subst x
        rw [List.dropWhile_cons_of_neg (by simp [p])]
        simp [hb]
      · rw [List.dropWhile_cons_of_pos (by simp [p, hx])]
        exact ih
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, he l]
  rw [← List.mem_append, h]

private theorem split_arc_subset {l : List m.Dart} {a b : m.Dart} :
    b ∈ [l.takeWhile (fun x => decide (x ≠ a)), (l.dropWhile (fun x => decide (x ≠ a))).drop 1].flatten → b ∈ l := by
  classical
  let p : m.Dart → Bool := fun x => decide (x ≠ a)
  change b ∈ [l.takeWhile p, (l.dropWhile p).drop 1].flatten → b ∈ l
  have h := List.takeWhile_append_dropWhile (p := p) (l := l)
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append]
  intro hb
  rw [← h, List.mem_append]
  exact hb.imp_right List.mem_of_mem_drop

private theorem leftFace_pow (d : m.Dart) (n : ℕ) :
    m.leftFace ((m.face ^ n) d) = m.leftFace d :=
  Quotient.sound (Equiv.Perm.sameCycle_pow_right.mpr (.refl _ _)).symm

theorem exists_face_pow {d b : m.Dart} (h : m.leftFace b = m.leftFace d) :
    ∃ n < minimalPeriod m.face d, (m.face ^ n) d = b := by
  let t := {a | m.face.SameCycle d a}
  have ht := m.face_finite d
  have hcyc : m.face.IsCycleOn t := by
    refine ⟨m.face.bijOn (fun a => Equiv.Perm.sameCycle_apply_right), ?_⟩
    exact fun a ha b hb => (show m.face.SameCycle d a from ha).symm.trans hb
  obtain ⟨n, hn⟩ := hcyc.exists_pow_eq' ht (Equiv.Perm.SameCycle.refl _ _) ((Quotient.exact h).symm)
  obtain ⟨k, hk⟩ := hcyc.exists_pow_eq' ht (Equiv.Perm.SameCycle.refl _ _)
    (Equiv.Perm.sameCycle_symm_apply_right.mpr (.refl _ _))
  have hperiod : IsPeriodicPt m.face (k + 1) d := by
    rw [IsPeriodicPt, IsFixedPt, ← Equiv.Perm.coe_pow, pow_succ', Equiv.Perm.mul_apply, hk,
      Equiv.apply_symm_apply]
  have hp := hperiod.minimalPeriod_pos (Nat.succ_pos k)
  exact ⟨n % _, Nat.mod_lt _ hp, by
    rw [Equiv.Perm.coe_pow, iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow, hn]⟩

private theorem mem_peelHole_of_old {e : WithHoles m.toRootedMap} {d b : m.Dart}
    {l : List m.Dart} (hb : b ∈ l) (hbe : b ≠ m.edge d) :
    b ∈ (peelHole e.faces d l).flatten := by
  classical
  unfold peelHole
  split
  · obtain ⟨q, hq, hbq⟩ := List.mem_flatten.mp ((split_arc hbe).mpr hb)
    exact List.mem_flatten.mpr ⟨q, List.mem_filter.mpr ⟨hq, by
      simpa using List.ne_nil_of_mem hbq⟩, hbq⟩
  · simp [hb]

/-- Every dart crossing from an explored face to an unexplored face occurs
on a hole boundary, and every hole dart has an explored side on its right. -/
theorem valid_edgePeel {e : WithHoles m.toRootedMap} (hv : Valid e)
    {d : m.Dart} (hd : ∃ c ∈ e.holes, d ∈ c) : Valid (edgePeel e d) := by
  classical
  have hold {a : m.Dart} (ha : a ∈ e.sides) : a ∈ (edgePeel e d).sides := Or.inr ha
  have hnew {a : m.Dart} (ha : m.leftFace a = m.leftFace d) :
      a ∈ (edgePeel e d).sides := Or.inl ha
  have hflat {a : m.Dart} {c : List m.Dart} (hc : c ∈ e.holes) (hdc : d ∈ c)
      (ha : a ∈ (peelHole e.faces d (after d c)).flatten) :
      ∃ q ∈ (edgePeel e d).holes, a ∈ q := by
    obtain ⟨q, hq, haq⟩ := List.mem_flatten.mp ha
    exact ⟨q, List.mem_flatMap.mpr ⟨c, hc, by simpa only [ite_eq_left hdc] using hq⟩, haq⟩
  refine ⟨Or.inr hv.external, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨c, hc, hq⟩ := List.mem_flatMap.mp hq
    by_cases hdc : d ∈ c
    · rw [ite_eq_left hdc] at hq
      unfold peelHole at hq
      split at hq
      · simpa using (List.mem_filter.mp hq).2
      · rw [List.mem_singleton] at hq
        obtain ⟨k, hk⟩ := m.even_degree d
        obtain ⟨n, hn, _⟩ := exists_face_pow (m := m) (d := d) rfl
        rw [hq]
        intro hnil
        have hz := congrArg List.length ((List.append_eq_nil_iff.mp hnil).1)
        simp only [List.length_map, List.length_range, List.length_nil] at hz
        omega
    · rw [ite_eq_right hdc, List.mem_singleton] at hq
      exact hq ▸ hv.nonempty _ hc
  · intro q hq a ha
    obtain ⟨c, hc, hq⟩ := List.mem_flatMap.mp hq
    by_cases hdc : d ∈ c
    · rw [ite_eq_left hdc] at hq
      unfold peelHole at hq
      have hafter {b : m.Dart} (hb : b ∈ after d c) : b ∈ c := by
        have hm : b ∈ d :: after d c := List.mem_cons_of_mem _ hb
        rwa [cons_after hdc, List.mem_rotate] at hm
      split at hq
      · have hb : a ∈ [List.takeWhile (fun x => decide (x ≠ m.edge d)) (after d c),
            (List.dropWhile (fun x => decide (x ≠ m.edge d)) (after d c)).drop 1].flatten :=
          List.mem_flatten.mpr ⟨q, (List.mem_filter.mp hq).1, ha⟩
        exact hold (hv.right_side _ hc _ (hafter (split_arc_subset hb)))
      · rw [List.mem_singleton] at hq
        rw [hq, List.mem_append] at ha
        rcases ha with ha | ha
        · obtain ⟨n, _, rfl⟩ := List.mem_map.mp ha
          rw [m.edge_edge]
          exact hnew (leftFace_pow d _)
        · exact hold (hv.right_side _ hc _ (hafter ha))
    · rw [ite_eq_right hdc, List.mem_singleton] at hq
      exact hold (hv.right_side _ hc _ (hq ▸ ha))
  · intro a ha hmiss
    have had : a ≠ d := fun h => hmiss (h ▸ hnew rfl)
    have hae : a ≠ m.edge d := by
      obtain ⟨c, hc, hd⟩ := hd
      exact fun he => hmiss (he ▸ hold (hv.right_side _ hc _ hd))
    by_cases hprev : m.edge a ∈ e.sides
    · obtain ⟨c, hc, hac⟩ := hv.frontier _ hprev (hmiss ∘ hold)
      by_cases hdc : d ∈ c
      · have hb : a ∈ d :: after d c := by rwa [cons_after hdc, List.mem_rotate]
        exact hflat hc hdc (mem_peelHole_of_old ((List.mem_cons.mp hb).resolve_left had) hae)
      · exact ⟨c, List.mem_flatMap.mpr ⟨c, hc, by simp only [ite_eq_right hdc, List.mem_singleton]⟩, hac⟩
    · obtain ⟨c, hc, hd⟩ := hd
      have hfa : m.leftFace (m.edge a) = m.leftFace d := (Set.mem_insert_iff.mp ha).resolve_right hprev
      have hf : m.leftFace d ∉ e.faces := by
        intro h
        apply hprev
        change m.leftFace (m.edge a) ∈ e.faces
        rwa [hfa]
      obtain ⟨k, hk, hka⟩ := exists_face_pow hfa
      have hk₀ : k ≠ 0 := by
        intro he
        subst k
        exact hae (by simpa only [pow_zero, Equiv.Perm.one_apply, m.edge_edge] using
          (congrArg m.edge hka).symm)
      apply hflat hc hd
      unfold peelHole
      rw [ite_eq_right hf]
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append]
      left
      refine List.mem_map.mpr ⟨minimalPeriod m.face d - 1 - k, List.mem_range.mpr (by omega), ?_⟩
      rw [show minimalPeriod m.face d - 1 - (minimalPeriod m.face d - 1 - k) = k by omega,
        hka, m.edge_edge]

/-- Each deterministic exploration state is reachable by edge peeling. -/
theorem explore_reachable (A : EdgePeelingAlgorithm) (m : BMap) (n : ℕ) :
    EdgeReachable (A.explore m n) := by
  induction n with
  | zero => exact EdgeReachable.start
  | succ n ih =>
    rw [EdgePeelingAlgorithm.explore]
    split
    · rename_i d hd
      exact EdgeReachable.peel _ _ ih (A.mem_hole _ _ _ hd)
    · exact ih

/-- Reachable exploration states have the incidence properties of the initial state. -/
theorem valid_of_edgeReachable {e : WithHoles m.toRootedMap} (hp : 0 < m.perimeter)
    (he : EdgeReachable e) : Valid e := by
  induction he with
  | start => exact Valid.start hp
  | peel _ _ _ hd ih => exact valid_edgePeel ih hd

/-- Every unexplored face lies inside at least one of the hole cycles. -/
theorem face_covered {e : WithHoles m.toRootedMap} (hv : Valid e) (f : m.Face) :
    f ∈ e.faces ∨ ∃ c ∈ e.holes, f ∈ m.toRootedMap.inside c := by
  let P (d : m.Dart) := m.leftFace d ∈ e.faces ∨
    ∃ c ∈ e.holes, m.leftFace d ∈ m.toRootedMap.inside c
  have hr : P (m.edge m.root) := Or.inl hv.external
  have he (d : m.Dart) (hd : P d) : P (m.edge d) := by
    by_cases h : m.edge d ∈ e.sides
    · exact Or.inl h
    · refine Or.inr ?_
      by_cases hd' : d ∈ e.sides
      · obtain ⟨c, hc, hcd⟩ := hv.frontier (m.edge d) (by rwa [m.edge_edge]) h
        have hdc : d ∉ c := fun hd => h (hv.right_side _ hc _ hd)
        exact ⟨c, hc, m.edge d, hcd, by simpa only [m.edge_edge] using hdc, .refl⟩
      · obtain ⟨c, hc, a, ha, he, hpath⟩ := hd.resolve_left hd'
        have hd₁ : d ∉ c := fun hdc => h (hv.right_side _ hc _ hdc)
        have hd₂ : m.edge d ∉ c := fun hdc =>
          hd' (by simpa only [m.edge_edge] using hv.right_side _ hc _ hdc)
        exact ⟨c, hc, a, ha, he, hpath.tail ⟨d, rfl, rfl, hd₁, hd₂⟩⟩
  have hf (d : m.Dart) (hd : P d) : P (m.face d) := by
    simpa only [P, leftFace_face] using hd
  have H := dart_induction hr he hf f.out
  have hout : m.leftFace f.out = f := Quotient.out_eq f
  simpa only [P, hout] using H

end GrowthFragmentationMartingales.P63
