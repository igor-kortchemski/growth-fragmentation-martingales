/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.ChainBridge
public import GrowthFragmentationMartingales.Proofs.P64.Termination

public section

open PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles

namespace GrowthFragmentationMartingales.P66

/-- A hole remains on the frontier until a dart of it is peeled. -/
theorem mem_holes_of_unpeeled (A : EdgePeelingAlgorithm) (m : BMap) {c : List m.Dart}
    {s t : ℕ} (hst : s ≤ t) (hc : c ∈ (A.explore m s).holes)
    (hu : ∀ j, s ≤ j → j < t → ∀ d ∈ c, A.next m (A.explore m j) ≠ some d) :
    c ∈ (A.explore m t).holes := by
  classical
  induction t, hst using Nat.le_induction with
  | base => exact hc
  | succ t hst ih =>
    have hprev := ih (fun j hj hlt => hu j hj (hlt.trans (Nat.lt_succ_self _)))
    rw [EdgePeelingAlgorithm.explore]
    split
    · rename_i d hd
      have hdc : d ∉ c := fun hmem => hu t hst (Nat.lt_succ_self _) d hmem hd
      change c ∈ (A.explore m t).holes.flatMap _
      exact List.mem_flatMap.mpr ⟨c, hprev, by simp [hdc]⟩
    · exact hprev

/-- In a finite map an exhaustive algorithm eventually peels each hole
that is on the current frontier. -/
theorem exists_peel_on_hole_of_finite (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive)
    (m : BMap) [Finite m.Dart] {s : ℕ} {c : List m.Dart} (hc : c ∈ (A.explore m s).holes) :
    ∃ j, s ≤ j ∧ ∃ d ∈ c, A.next m (A.explore m j) = some d := by
  obtain ⟨t, ht⟩ := P64.exists_explore_holes_nil A hA m
  have hp (j : ℕ) (hj : t ≤ j) : (A.explore m j).holes = [] := by
    induction j, hj using Nat.le_induction with
    | base => exact ht
    | succ j _ ih =>
      rw [EdgePeelingAlgorithm.explore]
      split
      · rename_i d hd
        obtain ⟨u, hu, _⟩ := A.mem_hole _ _ _ hd
        simp [ih] at hu
      · exact ih
  by_contra h
  have hu (j : ℕ) (hj : s ≤ j) (d : m.Dart) (hd : d ∈ c) :
      A.next m (A.explore m j) ≠ some d := fun he => h ⟨j, hj, d, hd, he⟩
  have hmem := mem_holes_of_unpeeled A m (le_max_left s t) hc
    (fun j hj _ d hd => hu j hj d hd)
  rw [hp (max s t) (le_max_right s t)] at hmem
  simp at hmem

/-- Selecting only among replacement cycles keeps the distinguished cycle on
the frontier at its recorded exploration time. -/
theorem distSeq_some_mem_holes (A : EdgePeelingAlgorithm) (m : BMap)
    (pick : List (List m.Dart) → Option (List m.Dart))
    (hPick : ∀ {l c}, pick l = some c → c ∈ l) (i : ℕ) :
    ∀ {s c}, A.distSeq m pick i = (s, some c) → c ∈ (A.explore m s).holes := by
  classical
  induction i with
  | zero =>
    intro s c hh
    simp [EdgePeelingAlgorithm.distSeq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    simp [EdgePeelingAlgorithm.explore, WithHoles.start]
  | succ i ih =>
    intro s c hh
    rw [EdgePeelingAlgorithm.distSeq] at hh
    cases he : A.distSeq m pick i with
    | mk r o =>
      cases o with
      | none =>
        rw [he, EdgePeelingAlgorithm.distStep] at hh
        simp at hh
      | some b =>
        have hb := ih he
        rw [he, EdgePeelingAlgorithm.distStep] at hh
        split at hh
        · rename_i hex
          obtain ⟨hj, d, hd, hnext⟩ := Nat.find_spec hex
          rw [hnext] at hh
          obtain ⟨hs, hc⟩ := Prod.mk.inj hh
          subst s
          have hmem : b ∈ (A.explore m (Nat.find hex)).holes :=
            mem_holes_of_unpeeled A m hj hb (fun j hj₁ hj₂ a ha hn =>
              (not_lt_of_ge (Nat.find_min' hex ⟨hj₁, a, ha, hn⟩)) hj₂)
          rw [EdgePeelingAlgorithm.explore, hnext]
          change c ∈ (A.explore m (Nat.find hex)).holes.flatMap _
          exact List.mem_flatMap.mpr ⟨b, hmem, by
            rw [ite_eq_left hd]
            exact hPick hc⟩
        · obtain ⟨hs, hc⟩ := Prod.mk.inj hh
          cases hs
          cases Option.some.inj hc
          exact hb

end GrowthFragmentationMartingales.P66
