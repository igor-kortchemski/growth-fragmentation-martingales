/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.Regions

@[expose] public section

open Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.P63

variable {m : BMap} {T : RootedMap}

private theorem walk_cons_iff {d : T.Dart} {l : List T.Dart} {x y : T.Vertex} :
    Walk x (d :: l) y ↔ x = T.origin d ∧ Walk (T.target d) l y := by
  constructor
  · intro h
    cases h with
    | cons _ h => exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact .cons _ h

private theorem walk_append {x y : T.Vertex} {l r : List T.Dart} :
    Walk x (l ++ r) y ↔ ∃ z, Walk x l z ∧ Walk z r y := by
  induction l generalizing x with
  | nil =>
    simp only [List.nil_append]
    exact ⟨fun h => ⟨x, .nil _, h⟩, fun ⟨_, hx, hy⟩ => by cases hx; exact hy⟩
  | cons d l ih =>
    simp only [List.cons_append, walk_cons_iff, ih]
    aesop

private theorem closed_after {c : List T.Dart} {d : T.Dart} (hd : d ∈ c)
    (hc : ∃ x, Walk x c x) : Walk (T.target d) (after d c) (T.origin d) := by
  obtain ⟨x, hx⟩ := hc
  rw [← List.take_append_drop (c.idxOf d) c] at hx
  obtain ⟨v, hv₁, hv₂⟩ := walk_append.mp hx
  have hw : Walk v (d :: after d c) v := by
    rw [cons_after hd, List.rotate_eq_drop_append_take (List.idxOf_lt_length_of_mem hd).le]
    exact walk_append.mpr ⟨x, hv₂, hv₁⟩
  obtain ⟨rfl, hw⟩ := walk_cons_iff.mp hw
  exact hw

/-- The newly exposed sides in a face discovery, in their boundary order. -/
noncomputable def faceArc (T : RootedMap) (d : T.Dart) (n : ℕ) : List T.Dart :=
  (List.range n).map fun i => T.edge ((T.face ^ (n - i)) d)

private theorem origin_face (d : T.Dart) : T.origin (T.face d) = T.target d :=
  K5Potential.origin_vertex (T.edge d)

private theorem target_opposite (d : T.Dart) : T.target (T.edge d) = T.origin d :=
  congrArg T.origin (T.edge_edge d)

theorem faceArc_succ (d : T.Dart) (n : ℕ) :
    faceArc T d (n + 1) = T.edge ((T.face ^ (n + 1)) d) :: faceArc T d n := by
  simp only [faceArc, List.range_succ_eq_map, List.map_cons, Nat.sub_zero]
  congr 1
  simp only [List.map_map, comp_def, Nat.succ_sub_succ_eq_sub]

theorem faceArc_walk (d : T.Dart) (n : ℕ) :
    Walk (T.origin ((T.face ^ (n + 1)) d)) (faceArc T d n) (T.target d) := by
  induction n with
  | zero => simpa [faceArc, origin_face] using Walk.nil (T.target d)
  | succ n ih =>
    rw [faceArc_succ, pow_succ' T.face (n + 1), Equiv.Perm.mul_apply, origin_face]
    exact .cons _ (by simpa only [target_opposite] using ih)

/-- The old boundary splits exactly at the opposite dart of the peeled side. -/
theorem split_arc_at {l : List T.Dart} {a : T.Dart} (ha : a ∈ l) :
    l = l.takeWhile (fun x => decide (x ≠ a)) ++
      a :: (l.dropWhile (fun x => decide (x ≠ a))).drop 1 := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    by_cases hx : x = a
    · subst x
      rw [List.takeWhile_cons_of_neg (by simp), List.dropWhile_cons_of_neg (by simp)]
      rfl
    · have htail := (List.mem_cons.mp ha).resolve_left (Ne.symm hx)
      have hp : (fun y => decide (y ≠ a)) x = true := by simp [hx]
      rw [List.takeWhile_cons_of_pos (p := fun y => decide (y ≠ a)) hp,
        List.dropWhile_cons_of_pos (p := fun y => decide (y ≠ a)) hp, List.cons_append]
      exact congrArg (x :: ·) (ih htail)

/-- Splitting a closed frontier along a paired edge leaves two closed walks. -/
theorem split_walk {d : T.Dart} {l : List T.Dart} (hd : T.edge d ∈ l)
    (hw : Walk (T.target d) l (T.origin d)) :
    Walk (T.target d) (l.takeWhile (fun x => decide (x ≠ T.edge d))) (T.target d) ∧
      Walk (T.origin d) ((l.dropWhile (fun x => decide (x ≠ T.edge d))).drop 1) (T.origin d) := by
  have hw'' :
      Walk (T.target d)
        (l.takeWhile (fun x => decide (x ≠ T.edge d)) ++
          T.edge d :: (l.dropWhile (fun x => decide (x ≠ T.edge d))).drop 1) (T.origin d) :=
    (split_arc_at hd) ▸ hw
  obtain ⟨v, hv, hv'⟩ := walk_append.mp hw''
  obtain ⟨rfl, ht⟩ := walk_cons_iff.mp hv'
  exact ⟨hv, by simpa only [target_opposite] using ht⟩

theorem mem_faceArc {d a : T.Dart} {n : ℕ} (h : a ∈ faceArc T d n) :
    ∃ k, 0 < k ∧ k ≤ n ∧ a = T.edge ((T.face ^ k) d) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  have hil := List.mem_range.mp hi
  exact ⟨n - i, by omega, Nat.sub_le _ _, rfl⟩

theorem faceArc_leftFace {d a : T.Dart} {n : ℕ} (h : a ∈ faceArc T d n) :
    T.leftFace (T.edge a) = T.leftFace d := by
  obtain ⟨k, _, _, rfl⟩ := mem_faceArc h
  rw [T.edge_edge]
  exact Quotient.sound (Equiv.Perm.sameCycle_pow_right.mpr (.refl _ _)).symm

theorem faceArc_nodup (d : T.Dart) {n : ℕ} (hn : n < minimalPeriod T.face d) :
    (faceArc T d n).Nodup := by
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj he
  rw [List.mem_range] at hi hj
  have h := T.edge.injective he
  simp only [Equiv.Perm.coe_pow] at h
  have h' := (iterate_eq_iterate_iff_of_lt_minimalPeriod
    (show n - i < minimalPeriod T.face d by omega)
    (show n - j < minimalPeriod T.face d by omega)).mp h
  omega

theorem faceArc_avoids_pair {d : m.Dart} {e : WithHoles m.toRootedMap}
    (hprev : m.edge d ∈ e.sides) (hnew : d ∉ e.sides) (n : ℕ)
    (hn : n < minimalPeriod m.face d) :
    d ∉ faceArc m.toRootedMap d n ∧ m.edge d ∉ faceArc m.toRootedMap d n := by
  constructor
  · intro hm
    have hh := faceArc_leftFace hm
    exact hnew (show m.leftFace d ∈ e.faces by rw [← hh]; exact hprev)
  · intro hm
    obtain ⟨k, hk, hkn, he⟩ := mem_faceArc hm
    have he' := m.edge.injective he
    have hi : (m.face^[0]) d = m.face^[k] d := by simpa only [iterate_zero_apply, Equiv.Perm.coe_pow] using he'
    have h := (iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega) (by omega)).mp hi
    omega

/-- Replacing one side by the other sides of its left face preserves closure. -/
theorem discover_walk {d : m.Dart} {c : List m.Dart} (hd : d ∈ c)
    (hw : ∃ v, Walk v c v) :
    ∃ v, Walk v (faceArc m.toRootedMap d (minimalPeriod m.face d - 1) ++ after d c) v := by
  obtain ⟨n, hn, _⟩ := exists_face_pow (m := m) (d := d) rfl
  have harc := faceArc_walk d (minimalPeriod m.face d - 1)
  have he : minimalPeriod m.face d - 1 + 1 = minimalPeriod m.face d := by omega
  rw [he, Equiv.Perm.coe_pow, iterate_minimalPeriod] at harc
  exact ⟨m.origin d, walk_append.mpr ⟨_, harc, closed_after hd hw⟩⟩

/-- Each replacement boundary in a split inherits the closure of the old one. -/
theorem split_closed {d : T.Dart} {c : List T.Dart} (hd : d ∈ c) (he : T.edge d ∈ c)
    (hw : ∃ v, Walk v c v) :
    ∀ q ∈ [(after d c).takeWhile (fun x => decide (x ≠ T.edge d)),
        ((after d c).dropWhile (fun x => decide (x ≠ T.edge d))).drop 1],
      ∃ v, Walk v q v := by
  have hm : T.edge d ∈ d :: after d c := by rwa [cons_after hd, List.mem_rotate]
  have hw' := split_walk ((List.mem_cons.mp hm).resolve_left (T.edge_ne d)) (closed_after hd hw)
  intro q hq
  rcases List.mem_pair.mp hq with rfl | rfl
  · exact ⟨_, hw'.1⟩
  · exact ⟨_, hw'.2⟩

/-- The initial ordered boundary is a closed walk, allowing repeated vertices. -/
theorem boundary_closed (T : RootedMap) (hp : 0 < T.perimeter) :
    ∃ v, Walk v T.boundary v := by
  let s (d : T.Dart) := T.vertex.symm (T.edge d)
  have hs (d : T.Dart) : T.origin (s d) = T.target d :=
    Quotient.sound (Equiv.Perm.sameCycle_symm_apply_left.mpr (.refl _ _))
  have hw (d : T.Dart) (n : ℕ) :
      Walk (T.origin d) (List.iterate s d n) (T.origin (s^[n] d)) := by
    induction n generalizing d with
    | zero => exact Walk.nil _
    | succ n ih =>
      change Walk (T.origin d) (d :: List.iterate s (s d) n) (T.origin (s^[n + 1] d))
      rw [iterate_succ_apply]
      exact .cons _ (hs d ▸ ih (s d))
  refine ⟨T.origin T.root, ?_⟩
  have hwalk := hw T.root T.perimeter
  have hr : s^[T.perimeter] T.root = T.root := boundary_return hp
  rw [hr] at hwalk
  exact hwalk

end GrowthFragmentationMartingales.P63
