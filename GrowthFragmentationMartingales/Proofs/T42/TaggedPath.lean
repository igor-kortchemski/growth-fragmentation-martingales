/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Defs.Spine

public section

open Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

@[simp] theorem leafAncestor_zero (ℓ : ℕ → ℕ) : leafAncestor ℓ 0 = [] := rfl

theorem leafAncestor_succ (ℓ : ℕ → ℕ) (n : ℕ) :
    leafAncestor ℓ (n + 1) = ℓ n :: leafAncestor ℓ n := by
  unfold leafAncestor
  rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append]
  rfl

@[simp] theorem length_leafAncestor (ℓ : ℕ → ℕ) (n : ℕ) :
    (leafAncestor ℓ n).length = n := by simp [leafAncestor]

variable {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞} {ℓ : ℕ → ℕ}
    {t : ℝ≥0} {n : ℕ}

/-- An infinite leaf has nondecreasing ancestral birth times, including missing cells. -/
theorem monotone_leafAncestor_birthTime :
    Monotone (fun k => birthTime α x y ζ (leafAncestor ℓ k)) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [leafAncestor_succ, birthTime]
  exact le_add_right le_rfl

/-- On a half-open ancestral birth interval, the tagged generation is its index. -/
theorem taggedGen_eq_of_birthInterval
    (hb : birthTime α x y ζ (leafAncestor ℓ n) ≤ t)
    (ht : (t : ℝ≥0∞) < birthTime α x y ζ (leafAncestor ℓ (n + 1))) :
    taggedGen α x y ζ ℓ t = n := by
  have hle (k : ℕ) (hk : k ∈ {j | birthTime α x y ζ (leafAncestor ℓ j) ≤ t}) :
      k ≤ n := by
    by_contra! h
    exact (not_le_of_gt (ht.trans_le (monotone_leafAncestor_birthTime h))) hk
  exact le_antisymm (csSup_le ⟨n, hb⟩ hle) (le_csSup ⟨n, hle⟩ hb)

/-- The frozen tagged path is the corresponding ancestral cell on each half-open interval. -/
theorem taggedPath_eq_of_birthInterval
    (hb : birthTime α x y ζ (leafAncestor ℓ n) ≤ t)
    (ht : (t : ℝ≥0∞) < birthTime α x y ζ (leafAncestor ℓ (n + 1))) :
    taggedPath α x y ζ ℓ t = (cellAt α x y ζ (leafAncestor ℓ n) t, n) := by
  have hlt : (t : ℝ≥0∞) < leafBirthTime α x y ζ ℓ :=
    ht.trans_le (le_iSup (fun k => birthTime α x y ζ (leafAncestor ℓ k)) (n + 1))
  simp [taggedPath, hlt, taggedGen_eq_of_birthInterval hb ht]

/-- Every time before the leaf lifetime lies in an ancestral birth interval. -/
theorem exists_birthInterval_of_lt_leafBirthTime
    (ht : (t : ℝ≥0∞) < leafBirthTime α x y ζ ℓ) :
    ∃ k, birthTime α x y ζ (leafAncestor ℓ k) ≤ t ∧
      (t : ℝ≥0∞) < birthTime α x y ζ (leafAncestor ℓ (k + 1)) := by
  classical
  have hex : ∃ k, (t : ℝ≥0∞) < birthTime α x y ζ (leafAncestor ℓ k) := lt_iSup_iff.mp ht
  have hFirst := Nat.find_spec hex
  cases h : Nat.find hex with
  | zero => simp [h, birthTime] at hFirst
  | succ k =>
    refine ⟨k, le_of_not_gt (Nat.find_min hex ?_), h ▸ hFirst⟩
    rw [h]
    exact Nat.lt_succ_self k

end GrowthFragmentationMartingales.N21
