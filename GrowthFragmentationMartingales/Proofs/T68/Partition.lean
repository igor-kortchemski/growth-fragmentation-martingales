/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P61.Enumeration

public section

open Set PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.T68

private theorem partW_no_vertices (q : ℕ → ℝ≥0) (ℓ : ℕ) : partW q ℓ 0 = 0 := by
  apply ENNReal.tsum_eq_zero.mpr
  intro x
  obtain ⟨m, hm, _⟩ := x.property
  let : Finite m.Dart := hm.1
  let : Finite m.Vertex := Quotient.finite _
  let : Nonempty m.Vertex := ⟨RootedMap.origin m.root⟩
  exact False.elim ((Nat.ne_of_gt Nat.card_pos) hm.2.2)

/-- Removing the point in Proposition 6.1 weights the mobile leaf law by
the reciprocal of one plus its leaf count. This gives the unpointed partition
function appearing in the negative half of the reference step distribution. -/
theorem partWfull_eq_forestLeafMass {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) :
    partWfull q ℓ =
      (Nat.choose (2 * ℓ) ℓ : ℝ≥0∞) * ENNReal.ofReal (1 / (4 * γ)) ^ ℓ *
      ∑' j : ℕ, P61.forestLeafMass (P61.mobileOffspring q γ hq) ℓ j / ((j + 1 : ℕ) : ℝ≥0∞) := by
  rw [partWfull, ite_eq_right hℓ.ne', tsum_eq_zero_add' ENNReal.summable, partW_no_vertices,
    zero_add, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro j
  let n : ℝ≥0∞ := ((j + 1 : ℕ) : ℝ≥0∞)
  have hn : n ≠ 0 := by positivity
  have hnt : n ≠ ⊤ := ENNReal.natCast_ne_top _
  have hcoef := P61.pointedCoeff q c γ θ hq ℓ hℓ j
  have hcancel := congrArg (fun x : ℝ≥0∞ => x / n) hcoef
  rw [show (↑(j + 1) : ℝ≥0∞) = n from rfl, mul_comm n,
    ENNReal.mul_div_cancel_right hn hnt, div_eq_mul_inv, mul_assoc] at hcancel
  exact hcancel

end GrowthFragmentationMartingales.T68
