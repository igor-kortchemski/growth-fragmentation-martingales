/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.OrientedPath

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.T68

/-- While no side of a watched cycle is peeled, it stays on the frontier. -/
theorem hole_mem_until_watched_peel {m : BMap} {A : EdgePeelingAlgorithm}
    {start time : ℕ} (ht : start ≤ time) {c : List m.Dart}
    (hc : c ∈ (A.explore m start).holes)
    (hfirst : ∀ t, start ≤ t → t < time → ∀ a ∈ c, A.next m (A.explore m t) ≠ some a) :
    c ∈ (A.explore m time).holes := by
  induction time, ht using Nat.le_induction with
  | base => exact hc
  | succ t ht ih =>
    have hmem := ih (fun j hj hj' => hfirst j hj (hj'.trans (Nat.lt_succ_self _)))
    rw [EdgePeelingAlgorithm.explore]
    split
    · rename_i d hd
      have hdc : d ∉ c := fun h => hfirst t ht (Nat.lt_succ_self _) d h hd
      exact List.mem_flatMap.mpr ⟨c, hmem, by simp only [ite_eq_right hdc, List.mem_singleton]⟩
    · exact hmem

/-- Each non-cemetery distinguished cycle is present at the global time from
which it is watched. This applies to any selector returning a listed daughter. -/
theorem distSeq_mem_at_start (A : EdgePeelingAlgorithm) (m : BMap)
    (pick : List (List m.Dart) → Option (List m.Dart))
    (hmem : ∀ l c, pick l = some c → c ∈ l) (i : ℕ)
    {n : ℕ} {c : List m.Dart} (h : A.distSeq m pick i = (n, some c)) :
    c ∈ (A.explore m n).holes := by
  induction i generalizing n c with
  | zero =>
    change (0, some m.boundary) = (n, some c) at h
    obtain ⟨rfl, e⟩ := Prod.mk.inj h
    obtain rfl := Option.some.inj e
    exact List.mem_singleton_self _
  | succ i ih =>
    rcases hs : A.distSeq m pick i with ⟨j, _ | b⟩
    · simp [EdgePeelingAlgorithm.distSeq, hs, EdgePeelingAlgorithm.distStep] at h
    · have hb := ih hs
      by_cases hw : ∃ t, j ≤ t ∧ ∃ a ∈ b, A.next m (A.explore m t) = some a
      · let t := Nat.find hw
        obtain ⟨hjt, d, hdb, hd⟩ := Nat.find_spec hw
        have hfirst (k : ℕ) (hjk : j ≤ k) (hkt : k < t) (a : m.Dart) (ha : a ∈ b) :
            A.next m (A.explore m k) ≠ some a :=
          fun he => (Nat.find_min hw hkt) ⟨hjk, a, ha, he⟩
        have hbt := hole_mem_until_watched_peel hjt hb hfirst
        have hc := (distSeq_succ_of_first A m pick hs hjt hd hdb hfirst).symm.trans h
        obtain ⟨hn, hc'⟩ := Prod.mk.inj hc
        rw [← hn, EdgePeelingAlgorithm.explore, hd]
        exact List.mem_flatMap.mpr ⟨b, hbt, by
          rw [ite_eq_left hdb]
          exact hmem _ _ hc'⟩
      · have ht : A.distSeq m pick (i+1) = (j, some b) := by
          simp [EdgePeelingAlgorithm.distSeq, hs, EdgePeelingAlgorithm.distStep, hw]
        obtain ⟨rfl, he⟩ := Prod.mk.inj (ht.symm.trans h)
        exact (Option.some.inj he) ▸ hb

/-- The watched peel occurs in the current frontier, even if other holes
have been peeled between successive watched observations. -/
theorem WatchedPeel.cycle_mem {m : BMap} {A : EdgePeelingAlgorithm}
    {pick : List (List m.Dart) → Option (List m.Dart)}
    {i : ℕ} (T : WatchedPeel A m pick i)
    (hmem : ∀ l c, pick l = some c → c ∈ l) :
    T.cycle ∈ (A.explore m T.time).holes :=
  hole_mem_until_watched_peel T.start_le
    (distSeq_mem_at_start A m pick hmem i T.start_eq) T.first

end GrowthFragmentationMartingales.T68
