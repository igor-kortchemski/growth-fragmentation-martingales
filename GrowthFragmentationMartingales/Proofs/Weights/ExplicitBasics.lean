/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

@[expose] public section


open Filter Asymptotics Set
open scoped NNReal ENNReal

namespace GrowthFragmentationMartingales.N12

theorem explicitC_pos {θ : ℝ} (hθ : θ ∈ Ioo (1 / 2 : ℝ) (3 / 2)) :
    0 < explicitC θ := by
  have hs : 1 / 2 - θ < 0 := by linarith [hθ.1]
  have hs' : -1 < 1 / 2 - θ := by linarith [hθ.2]
  have hpos : 0 < Real.Gamma (1 / 2 - θ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hrec := Real.Gamma_add_one (ne_of_lt hs)
  have hneg : Real.Gamma (1 / 2 - θ) < 0 := by nlinarith
  exact div_pos_of_neg_of_neg (neg_neg_of_pos (Real.sqrt_pos.mpr Real.pi_pos))
    (mul_neg_of_pos_of_neg two_pos hneg)

theorem explicitGamma_pos {θ : ℝ} (hθ : θ ∈ Ioo (1 / 2 : ℝ) (3 / 2)) :
    0 < explicitGamma θ := by
  rw [explicitGamma]
  exact div_pos zero_lt_one (by linarith [hθ.1])

theorem explicitGamma_critical {θ : ℝ} (hθ : θ ∈ Ioo (1 / 2 : ℝ) (3 / 2)) :
    1 < 1 / (4 * explicitGamma θ) := by
  rw [explicitGamma]
  have hd : 0 < 4 * θ + 2 := by linarith [hθ.1]
  have hpos : 0 < 4 * (1 / (4 * θ + 2)) := by positivity
  apply (lt_div_iff₀ hpos).mpr
  field_simp
  linarith [hθ.1]

theorem explicitWeight_pos {θ : ℝ} (hθ : θ ∈ Ioo (1 / 2 : ℝ) (3 / 2))
    {k : ℕ} (hk : 2 ≤ k) : 0 < explicitWeight θ k := by
  rw [explicitWeight, ite_eq_left hk, Real.toNNReal_pos]
  apply div_pos
  · exact mul_pos (mul_pos (explicitC_pos hθ) (pow_pos (explicitGamma_pos hθ) _))
      (Real.Gamma_pos_of_pos (show (0 : ℝ) < k - θ - 1 / 2 by
        have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
        linarith [hθ.2]))
  · exact Real.Gamma_pos_of_pos (by positivity)

theorem explicitWeight_nonzero {θ : ℝ} (hθ : θ ∈ Ioo (1 / 2 : ℝ) (3 / 2)) :
    ∃ k, 1 ≤ k ∧ explicitWeight θ k ≠ 0 :=
  ⟨2, by norm_num, (explicitWeight_pos hθ (by norm_num)).ne'⟩

end GrowthFragmentationMartingales.N12
