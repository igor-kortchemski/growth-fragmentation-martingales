/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Weights.ExplicitBasics
public import GrowthFragmentationMartingales.Proofs.Weights.GammaRatio

@[expose] public section

open Filter Asymptotics Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N12

/-- The Gamma-ratio asymptotic for the weight sequence `eq:explicite`. -/
theorem explicitWeight_equivalent {θ : ℝ} (hθ : θ ∈ Ioo (1 / 2 : ℝ) (3 / 2)) :
    ((fun k : ℕ => (explicitWeight θ k : ℝ)) ~[atTop]
      fun k => explicitC θ * explicitGamma θ ^ (k - 1) * (k : ℝ) ^ (-θ - 1)) := by
  have ha : ∀ m : ℕ, -θ - 1 / 2 ≠ -(m : ℝ) := by
    intro m hm
    have hm1 : (1 : ℝ) < m := by nlinarith [hθ.1]
    have hm2 : (m : ℝ) < 2 := by nlinarith [hθ.2]
    have hm1' : 1 < m := by exact_mod_cast hm1
    have hm2' : m < 2 := by exact_mod_cast hm2
    omega
  have hb : ∀ m : ℕ, (1 / 2 : ℝ) ≠ -(m : ℝ) := by
    intro m hm
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have h := (IsEquivalent.refl :
    (fun k : ℕ => explicitC θ * explicitGamma θ ^ (k - 1)) ~[atTop]
      fun k => explicitC θ * explicitGamma θ ^ (k - 1)).mul
    (gamma_ratio_isEquivalent ha hb)
  refine (h.congr_left ?_).congr_right ?_
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hq := explicitWeight_pos hθ hk
    rw [explicitWeight, ite_eq_left hk, Real.toNNReal_pos] at hq
    simp only [Pi.mul_apply]
    rw [explicitWeight, ite_eq_left hk, Real.coe_toNNReal _ hq.le,
      show (k : ℝ) + (-θ - 1 / 2) = k - θ - 1 / 2 by ring,
      show (k : ℝ) + 1 / 2 = 1 / 2 + k by ring]
    ring
  · filter_upwards [] with k
    simp only [Pi.mul_apply]
    rw [show -θ - 1 / 2 - 1 / 2 = -θ - 1 by ring]


/-- All conditions of `IsWeightClass` for `eq:explicite`, reduced to its two criticality sums. -/
theorem explicit_isWeightClass_of_criticalSeries {θ : ℝ}
    (hθ : θ ∈ Ioo (1 / 2 : ℝ) (3 / 2))
    (hsum : ∑' k : ℕ, ((Nat.choose (2 * k + 1) (k + 1) : ℝ≥0∞) *
      (explicitWeight θ (k + 1) : ℝ≥0∞) *
      ENNReal.ofReal (1 / (4 * explicitGamma θ)) ^ k) =
        ENNReal.ofReal (1 - 4 * explicitGamma θ))
    (hderiv : ∑' k : ℕ, ((Nat.choose (2 * k + 1) (k + 1) : ℝ≥0∞) *
      (explicitWeight θ (k + 1) : ℝ≥0∞) * (k : ℝ≥0∞) *
      ENNReal.ofReal (1 / (4 * explicitGamma θ)) ^ (k + 1)) = 1) :
    IsWeightClass (explicitWeight θ) (explicitC θ) (explicitGamma θ) θ := by
  exact ⟨explicitWeight_nonzero hθ, explicitC_pos hθ, explicitGamma_pos hθ,
    hθ.1, hθ.2, explicitWeight_equivalent hθ, explicitGamma_critical hθ, hsum, hderiv⟩

end GrowthFragmentationMartingales.N12
