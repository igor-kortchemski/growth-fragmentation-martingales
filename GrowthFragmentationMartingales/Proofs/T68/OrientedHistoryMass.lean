/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.OrientedPath
public import GrowthFragmentationMartingales.Proofs.T68.MarkedPathMass
public import GrowthFragmentationMartingales.Proofs.T68.WalkMoments

public section

open PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.T68

/-- Geometric evidence for an oriented letter in a finite representative.
The old and new half-perimeters are those of the continued branch. -/
inductive RealizedLetter (A : EdgePeelingAlgorithm) {m : BMap} (n : ℕ) :
    ℕ → ℕ → OrientedStep → Prop
  | discovery {d : m.Dart} {l r : List (List m.Dart)} {cy : List m.Dart}
      (hd : A.next m (A.explore m n) = some d) (hc : (A.explore m n).holes = l ++ cy :: r)
      (hm : d ∈ cy) (hf : m.leftFace d ∉ (A.explore m n).faces) {p k : ℕ}
      (hcy : cy.length = 2 * p) (hface : m.faceDeg (m.leftFace d) = 2 * (k + 1)) :
      RealizedLetter A n p (p + k) (.discovery k)
  | front {d : m.Dart} {l r : List (List m.Dart)} {cy : List m.Dart}
      (hd : A.next m (A.explore m n) = some d) (hc : (A.explore m n).holes = l ++ cy :: r)
      (hm : d ∈ cy) (hf : m.leftFace d ∈ (A.explore m n).faces) (hop : m.edge d ∈ after d cy)
      {a b : ℕ} (ha : (gluingFront d cy).length = 2 * a) (hb : (gluingBack d cy).length = 2 * b) :
      RealizedLetter A n (a + b + 1) a (.gluing b true)
  | back {d : m.Dart} {l r : List (List m.Dart)} {cy : List m.Dart}
      (hd : A.next m (A.explore m n) = some d) (hc : (A.explore m n).holes = l ++ cy :: r)
      (hm : d ∈ cy) (hf : m.leftFace d ∈ (A.explore m n).faces) (hop : m.edge d ∈ after d cy)
      {a b : ℕ} (ha : (gluingFront d cy).length = 2 * a) (hb : (gluingBack d cy).length = 2 * b) :
      RealizedLetter A n (a + b + 1) b (.gluing a false)

theorem RealizedLetter.cylinder_ratio {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {m : BMap} [Finite m.Dart] (A : EdgePeelingAlgorithm) {ℓ n p p' : ℕ} (hp : m.perimeter = 2 * ℓ)
    {s : OrientedStep} (hs : RealizedLetter (m := m) A n p p' s) :
    cylinderMass q ℓ A m (n + 1) = cylinderMass q ℓ A m n *
      ENNReal.ofReal (s.rate q γ * (ordinaryWeight q γ p' / ordinaryWeight q γ p)) := by
  cases hs with
  | discovery hd hc hm hf hcy hface =>
    exact discovery_cylinder_ratio hq A hp hd hc hm hf hcy hface
  | front hd hc hm hf hop ha hb =>
    exact (gluing_cylinder_ratios hq A hp hd hc hm hf hop ha hb).1
  | back hd hc hm hf hop ha hb =>
    exact (gluing_cylinder_ratios hq A hp hd hc hm hf hop ha hb).2

/-- The probability of a realized oriented history cylinder is the reference
product times the ordinary endpoint ratio. Geometric realization is assumed,
with no transition-probability hypothesis. -/
theorem cylinderMass_of_realized_letters {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {m : BMap} [Finite m.Dart] (A : EdgePeelingAlgorithm)
    {ℓ n : ℕ} (hp : m.perimeter = 2 * ℓ) {P : ℕ → ℕ} (hP : P 0 = ℓ)
    (word : Fin n → OrientedStep)
    (hs : ∀ i : Fin n, RealizedLetter (m := m) A i.val (P i.val) (P (i.val + 1)) (word i)) :
    cylinderMass q ℓ A m n = (∏ i : Fin n, ENNReal.ofReal ((word i).rate q γ)) *
      ENNReal.ofReal (ordinaryWeight q γ (P n) / ordinaryWeight q γ ℓ) := by
  let rate (i : ℕ) := if hi : i < n then (word ⟨i, hi⟩).rate q γ else 0
  have hν := (stepLaw_normalized_centered hq hθ).1
  have hr (i : ℕ) (hi : i < n) : 0 ≤ rate i := by
    rw [show rate i = (word ⟨i, hi⟩).rate q γ by simp [rate, hi]]
    cases word ⟨i, hi⟩ with
    | discovery k => exact hν k
    | gluing j b => exact div_nonneg (hν (Int.negSucc j)) (by norm_num)
  have hc := cylinderMass_path_ratio hq ℓ A m 0 n P rate hr fun i hi => by
    simpa [rate, hi] using (hs ⟨i, hi⟩).cylinder_ratio hq A hp
  rw [Nat.zero_add, cylinderMass_zero hq A hp, one_mul, hP] at hc
  rw [hc, Finset.prod_range]
  simp [rate]

/-- A watched discovery in a finite representative is a realized geometric
letter, with its branch half-perimeter read from the retained boundary. -/
theorem WatchedPeel.realizes_discovery {m : BMap} [Finite m.Dart] {A : EdgePeelingAlgorithm}
    {pick : List (List m.Dart) → Option (List m.Dart)} {i : ℕ} (T : WatchedPeel A m pick i)
    (hc : T.cycle ∈ (A.explore m T.time).holes)
    (hf : m.leftFace T.dart ∉ (A.explore m T.time).faces)
    (hret : ∀ l, pick l = some T.daughter → T.daughter ∈ l) :
    RealizedLetter (m := m) A T.time (T.cycle.length / 2) (T.daughter.length / 2) T.letter := by
  let e := A.explore m T.time
  have hfront := P63.frontier_of_reachable (P63.perimeter_pos m) (P63.explore_reachable A m T.time)
  have he := P63.cutRootedMap_even_perimeter hfront hc
  rw [P63.cutRootedMap_perimeter] at he
  obtain ⟨p, hp⟩ := he
  obtain ⟨k, hk⟩ := m.even_degree T.dart
  obtain ⟨j, hj, _⟩ := P63.exists_face_pow (m := m) (d := T.dart) rfl
  have hdeg := faceDeg_eq_period m T.dart
  have hk' : m.faceDeg (m.leftFace T.dart) = 2 * ((k - 1) + 1) := by omega
  have hlen : (after T.dart T.cycle).length + 1 = T.cycle.length := by
    have H := congrArg List.length (cons_after T.dart_mem)
    simpa only [List.length_cons, List.length_rotate, Nat.add_comm] using H
  have hh := hret _ T.daughter_eq
  rw [peelHole, ite_eq_right hf, List.mem_singleton] at hh
  have hnew := congrArg List.length hh
  simp only [List.length_append, List.length_range, List.length_map] at hnew
  obtain ⟨l, r, hcr⟩ := List.append_of_mem hc
  have h₀ : T.cycle.length / 2 = p := by omega
  have h₁ : T.daughter.length / 2 = p + (k - 1) := by omega
  have hletter : T.letter = .discovery (k - 1) := by
    rw [WatchedPeel.letter, ite_eq_left hf]
    congr 1
    omega
  rw [h₀, h₁, hletter]
  exact .discovery T.next_eq hcr T.dart_mem hf (by omega) hk'

/-- The selected daughter of either orientation yields the geometric gluing
letter. Boundary lengths are read from the actual two new cycles. -/
theorem WatchedPeel.realizes_gluing {m : BMap} [Finite m.Dart] {A : EdgePeelingAlgorithm}
    {pick : List (List m.Dart) → Option (List m.Dart)} {i : ℕ} (T : WatchedPeel A m pick i)
    (hc : T.cycle ∈ (A.explore m T.time).holes)
    (hf : m.leftFace T.dart ∈ (A.explore m T.time).faces)
    (hret : ∀ l, pick l = some T.daughter → T.daughter ∈ l) :
    RealizedLetter (m := m) A T.time (T.cycle.length / 2) (T.daughter.length / 2) T.letter := by
  classical
  let e := A.explore m T.time
  let front := gluingFront T.dart T.cycle
  let back := gluingBack T.dart T.cycle
  have hfront := P63.frontier_of_reachable (P63.perimeter_pos m) (P63.explore_reachable A m T.time)
  have hop : m.edge T.dart ∈ after T.dart T.cycle := by
    have H : m.edge T.dart ∈ T.dart :: after T.dart T.cycle := by
      rw [cons_after T.dart_mem, List.mem_rotate]
      exact hfront.opposite_mem hc T.dart_mem hf
    exact (List.mem_cons.mp H).resolve_left (m.edge_ne _)
  have hsplit : after T.dart T.cycle = front ++ m.edge T.dart :: back := P63.split_arc_at hop
  have hl := congrArg List.length hsplit
  have hc' := congrArg List.length (cons_after T.dart_mem)
  simp only [List.length_append, List.length_cons] at hl
  simp only [List.length_cons, List.length_rotate] at hc'
  obtain ⟨l, r, hcr⟩ := List.append_of_mem hc
  have hholes := holes_peel_at hfront hcr T.dart_mem
  rw [peelHole_eq_gluingDaughters hf] at hholes
  have hnext : A.explore m (T.time + 1) = edgePeel e T.dart := by
    rw [EdgePeelingAlgorithm.explore, T.next_eq]
  have hEven (d : List m.Dart) (hd : d ∈ [front, back]) : ∃ k : ℕ, d.length = 2 * k := by
    by_cases h : d = []
    · exact ⟨0, by simp [h]⟩
    have hmem : d ∈ (A.explore m (T.time + 1)).holes := by
      rw [hnext, hholes]
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_filter.mpr ⟨hd, decide_eq_true h⟩))
    obtain ⟨j, hj⟩ := P63.cutRootedMap_even_perimeter
      (P63.frontier_of_reachable (P63.perimeter_pos m) (P63.explore_reachable A m _)) hmem
    rw [P63.cutRootedMap_perimeter] at hj
    exact ⟨j, by omega⟩
  obtain ⟨a, ha⟩ := hEven front (by simp)
  obtain ⟨b, hb⟩ := hEven back (by simp)
  have hcycle : T.cycle.length / 2 = a + b + 1 := by omega
  have hm := hret _ T.daughter_eq
  rw [peelHole_eq_gluingDaughters hf] at hm
  have hmember : T.daughter = front ∨ T.daughter = back := by simpa using (List.mem_filter.mp hm).1
  rw [hcycle, WatchedPeel.letter, ite_eq_right (not_not_intro hf)]
  change RealizedLetter A T.time (a + b + 1) (T.daughter.length / 2)
    (if T.daughter = front then OrientedStep.gluing (back.length / 2) true
      else OrientedStep.gluing (front.length / 2) false)
  by_cases he : T.daughter = front
  · rw [ite_eq_left he, he, show front.length / 2 = a by omega, show back.length / 2 = b by omega]
    exact .front T.next_eq hcr T.dart_mem hf hop ha hb
  · rw [ite_eq_right he, hmember.resolve_left he, show front.length / 2 = a by omega,
      show back.length / 2 = b by omega]
    exact .back T.next_eq hcr T.dart_mem hf hop ha hb

/-- When the watched path peels its continued branch at every exploration
time, its actual watched-peel witnesses supply all the geometric evidence for
the ordinary endpoint density. -/
theorem cylinderMass_of_consecutive_watched_peels
    {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {m : BMap} [Finite m.Dart] (A : EdgePeelingAlgorithm)
    (pick : List (List m.Dart) → Option (List m.Dart))
    {ℓ n : ℕ} (hp : m.perimeter = 2 * ℓ) {P : ℕ → ℕ} (hP : P 0 = ℓ)
    (word : Fin n → OrientedStep)
    (htrace : ∀ i : Fin n, ∃ T : WatchedPeel A m pick i.val,
      T.time = i.val ∧ T.cycle ∈ (A.explore m T.time).holes ∧
      T.cycle.length / 2 = P i.val ∧ T.daughter.length / 2 = P (i.val + 1) ∧
      T.letter = word i ∧ (∀ l, pick l = some T.daughter → T.daughter ∈ l)) :
    cylinderMass q ℓ A m n = (∏ i : Fin n, ENNReal.ofReal ((word i).rate q γ)) *
      ENNReal.ofReal (ordinaryWeight q γ (P n) / ordinaryWeight q γ ℓ) := by
  apply cylinderMass_of_realized_letters hq hθ A hp hP word
  intro i
  obtain ⟨T, ht, hc, hlen, hlen', hw, hret⟩ := htrace i
  by_cases hf : m.leftFace T.dart ∈ (A.explore m T.time).faces
  · simpa only [ht, hlen, hlen', hw] using T.realizes_gluing hc hf hret
  · simpa only [ht, hlen, hlen', hw] using T.realizes_discovery hc hf hret

end GrowthFragmentationMartingales.T68
