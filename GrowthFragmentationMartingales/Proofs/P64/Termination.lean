/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.Frontier
public import GrowthFragmentationMartingales.Proofs.P63.ReplayBase

public section

open Filter Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped Topology NNReal

namespace GrowthFragmentationMartingales.P64

/-- An exhaustive algorithm on a finite map reaches a state without holes. -/
theorem exists_explore_holes_nil (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive)
    (m : BMap) [Finite m.Dart] : ∃ n, (A.explore m n).holes = [] := by
  classical
  by_contra! h
  have hnext (n : ℕ) : ∃ d, A.next m (A.explore m n) = some d := by
    cases hn : A.next m (A.explore m n) with
    | none => exact (hA m _ (P63.explore_reachable A m n) (h n) hn).elim
    | some d => exact ⟨d, rfl⟩
  choose d hd using hnext
  have hmem (n : ℕ) := A.mem_hole _ _ _ (hd n)
  have hgl (n : ℕ) : P63.IsGlued (A.explore m (n + 1)) (m.edge (d n)) := by
    rw [EdgePeelingAlgorithm.explore, hd n]
    exact (P63.frontier_of_reachable (P63.perimeter_pos m)
      (P63.explore_reachable A m n)).peeled_glued (hmem n)
  have hne {i j : ℕ} (hij : i < j) : d i ≠ d j := by
    intro he
    have hg := P63.explore_isGlued_mono (P63.perimeter_pos m) A hij
      (m.edge (d i)) (hgl i)
    obtain ⟨c, hc, hdc⟩ := hmem j
    exact hg.2.2 (by simpa only [m.edge_edge, he] using List.mem_flatten.mpr ⟨c, hc, hdc⟩)
  have hinj : Function.Injective d := by
    intro i j he
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (hne hij he).elim
    · exact hij
    · exact (hne hij he.symm).elim
  have : Finite ℕ := Finite.of_injective d hinj
  exact not_finite ℕ

/-- With no holes, the next state is the same state. -/
theorem explore_succ_eq_of_holes_nil (A : EdgePeelingAlgorithm) {m : BMap} {n : ℕ}
    (hn : (A.explore m n).holes = []) : A.explore m (n + 1) = A.explore m n := by
  have hnext : A.next m (A.explore m n) = none := by
    cases h : A.next m (A.explore m n) with
    | none => rfl
    | some d =>
      obtain ⟨c, hc, _⟩ := A.mem_hole _ _ _ h
      simp [hn] at hc
  rw [EdgePeelingAlgorithm.explore, hnext]

/-- After an exhaustive exploration of a finite map has ended, its cycle value is zero. -/
theorem eventuallyEq_cycleMart_zero (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive)
    (q : ℕ → ℝ≥0) (γ : ℝ) (m : BMap) [Finite m.Dart] :
    (fun n => A.cycleMart q γ n m) =ᶠ[atTop] 0 := by
  obtain ⟨N, hN⟩ := exists_explore_holes_nil A hA m
  have hs (n : ℕ) (hn : N ≤ n) : A.explore m n = A.explore m N := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ k _ ih =>
      rw [explore_succ_eq_of_holes_nil A (by rw [ih, hN]), ih]
  filter_upwards [eventually_ge_atTop N] with n hn
  simp [EdgePeelingAlgorithm.cycleMart, hs n hn, hN]

end GrowthFragmentationMartingales.P64
