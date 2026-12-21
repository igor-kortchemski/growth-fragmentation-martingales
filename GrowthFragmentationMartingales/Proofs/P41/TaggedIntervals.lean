/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P41.Cylinders

public section

open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N20

variable {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞} {ℓ : ℕ → ℕ} {t : ℝ≥0}

/-- Birth times along a leaf are nondecreasing, including missing daughters. -/
theorem monotone_leafAncestor_birthTime :
    Monotone (fun n => birthTime α x y ζ (leafAncestor ℓ n)) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [leafAncestor_succ, birthTime]
  exact le_self_add

/-- Before the leaf lifetime, a unique consecutive pair of ancestral births straddles the cut. -/
theorem existsUnique_taggedInterval (ht : (t : ℝ≥0∞) < leafBirthTime α x y ζ ℓ) :
    ∃! n, birthTime α x y ζ (leafAncestor ℓ n) ≤ t ∧
      (t : ℝ≥0∞) < birthTime α x y ζ (leafAncestor ℓ (n + 1)) := by
  let b (n : ℕ) := birthTime α x y ζ (leafAncestor ℓ n)
  have hm : Monotone b := monotone_leafAncestor_birthTime
  have h : ∃ n, (t : ℝ≥0∞) < b n := lt_iSup_iff.mp ht
  generalize he : Nat.find h = k
  have hk : (t : ℝ≥0∞) < b k := he ▸ Nat.find_spec h
  cases k with
  | zero => simp [b, leafAncestor, birthTime] at hk
  | succ n =>
    refine ⟨n, ⟨?_, hk⟩, ?_⟩
    · apply le_of_not_gt
      exact Nat.find_min h (he.symm ▸ Nat.lt_succ_self n)
    · rintro m ⟨hm₀, hm₁⟩
      apply le_antisymm
      · by_contra! hmn
        exact (hk.trans_le (hm hmn)).not_ge hm₀
      · by_contra! hmn
        exact Nat.find_min h (he.symm ▸ Nat.succ_lt_succ hmn) hm₁

/-- On a consecutive birth interval the tagged path is the corresponding cell. -/
theorem taggedPath_eq_of_interval {n : ℕ}
    (hn : birthTime α x y ζ (leafAncestor ℓ n) ≤ t)
    (hn' : (t : ℝ≥0∞) < birthTime α x y ζ (leafAncestor ℓ (n + 1))) :
    taggedPath α x y ζ ℓ t = (cellAt α x y ζ (leafAncestor ℓ n) t, n) := by
  classical
  have ht : (t : ℝ≥0∞) < leafBirthTime α x y ζ ℓ :=
    hn'.trans_le (le_iSup (fun k => birthTime α x y ζ (leafAncestor ℓ k)) (n + 1))
  have hg : taggedGen α x y ζ ℓ t = n := by
    have hb : ∀ k ∈ {k | birthTime α x y ζ (leafAncestor ℓ k) ≤ t}, k ≤ n := by
      intro k hk
      by_contra! hnk
      exact (hn'.trans_le (monotone_leafAncestor_birthTime hnk)).not_ge hk
    exact le_antisymm (csSup_le ⟨n, hn⟩ hb) (le_csSup ⟨n, hb⟩ hn)
  simp only [taggedPath, ht, ite_true, hg]

end GrowthFragmentationMartingales.N20
