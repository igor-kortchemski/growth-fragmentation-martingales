/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.FiniteEquiv
public import GrowthFragmentationMartingales.Proofs.P61.Enumeration

@[expose] public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.P63

/-- At positive perimeter, the unpointed partition function is bounded by
the pointed one, since a rooted map always has a vertex. -/
theorem partWfull_le_partWpt (q : ℕ → ℝ≥0) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    partWfull q ℓ ≤ partWpt q ℓ := by
  rw [partWfull, partWpt, ite_eq_right hℓ.ne', ite_eq_right hℓ.ne']
  apply ENNReal.tsum_le_tsum
  intro k
  cases k with
  | zero =>
    have hz : partW q ℓ 0 = 0 := by
      rw [partW, ENNReal.tsum_eq_zero]
      intro x
      obtain ⟨hf, _, hc⟩ := P61.mapClass_out_constraints x
      let m := Quotient.out x.val
      let : Finite m.Dart := hf
      let : Finite m.Vertex := inferInstanceAs (Finite (Quotient _))
      let : Nonempty m.Vertex := ⟨m.origin m.root⟩
      exact False.elim ((Nat.ne_of_gt (Nat.card_pos (α := m.Vertex))) hc)
    simp [hz]
  | succ k =>
    calc
      partW q ℓ (k + 1) = 1 * partW q ℓ (k + 1) := (one_mul _).symm
      _ ≤ ((k + 1 : ℕ) : ℝ≥0∞) * partW q ℓ (k + 1) := by
        gcongr
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)

/-- The unpointed partition function is finite in the weight class of
Proposition 6.3. -/
theorem partWfull_ne_top {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) : partWfull q ℓ ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [P61.pointedTotal hq hℓ]; exact ENNReal.ofReal_ne_top)
    (partWfull_le_partWpt q hℓ)

/-- A finite filling rectangle has the exploration mass times the product
of the individual Boltzmann probabilities. -/
theorem boltzmannLaw_explore_fillings {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart] (n ℓ : ℕ)
    (hp : m.perimeter = 2 * ℓ) (B : ℕ → Set BMap) (hB : ∀ i, MeasurableSet (B i)) :
    boltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u n) ∧
      HolesFilledIn (A.explore u n) B ∅} =
      boltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u n)} *
        ∏ i : Fin (A.explore m n).holes.length,
          boltzmannLaw q ((A.explore m n).holes[i].length / 2) (B i) := by
  let e := A.explore m n
  let L (i : Fin e.holes.length) := e.holes[i].length / 2
  have h := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
  have hL (i : Fin e.holes.length) : 0 < L i := hole_halfPerimeter_pos h (List.getElem_mem i.isLt)
  rw [boltzmannLaw_explore_fillings_weight A n ℓ q hp B hB, boltzmannLaw_explore A n ℓ q hp,
    mul_assoc, ← Finset.prod_mul_distrib]
  apply congrArg (tildeWeight q e / partWfull q ℓ * ·)
  apply Finset.prod_congr rfl
  intro i _
  rw [boltzmannLaw_apply q (L i) (hB i)]
  let W := partWfull q (L i)
  let N := ∑' x : {x : allMapClasses (L i) // Quotient.out x.val ∈ B i},
    (Quotient.out x.val.val).weight q
  change N = W * (N / W)
  by_cases hz : W = 0
  · have hzero := (partWfull_eq_tsum q (hL i)).symm.trans hz
    have hN : N = 0 := ENNReal.tsum_eq_zero.mpr
      fun x => ENNReal.tsum_eq_zero.mp hzero x.val
    simp [hz, hN]
  · exact (ENNReal.mul_div_cancel hz (partWfull_ne_top hq (hL i))).symm

end GrowthFragmentationMartingales.P63
