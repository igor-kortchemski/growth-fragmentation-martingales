/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Defs.Maps
public import Mathlib.Analysis.PSeries

public section

open Asymptotics Filter
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.T68

private theorem aqTerm_nonneg (q : ℕ → ℝ≥0) {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    0 ≤ (2 * (k : ℝ) + 1) * stepLaw q γ k := by
  simp only [stepLaw, Int.natCast_nonneg, ite_true, Int.toNat_natCast]
  positivity

theorem summable_aqTerms {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (hθ : 1 < θ) :
    Summable (fun k : ℕ => (2 * (k : ℝ) + 1) * stepLaw q γ k) := by
  obtain ⟨_, hc, hγ, _, _, htail, _⟩ := hq
  have hb := (isBigO_iff.mp htail.isBigO)
  obtain ⟨C, hC⟩ := hb
  have hsum : Summable (fun k : ℕ => (2 * (max C 0 * c)) *
      ((k + 1 : ℕ) : ℝ) ^ (-θ)) :=
    ((summable_nat_add_iff 1).2 (Real.summable_nat_rpow.mpr (by linarith))).mul_left _
  apply hsum.of_norm_bounded_eventually_nat
  have hshift : Tendsto (fun k : ℕ => k + 1) atTop atTop :=
      tendsto_add_atTop_nat 1
  filter_upwards [hshift.eventually hC] with k hk
  have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hpow : 0 ≤ c * γ ^ k * ((k + 1 : ℕ) : ℝ) ^ (-θ - 1) := by positivity
  have hqk : (q (k + 1) : ℝ) ≤
      max C 0 * (c * γ ^ k * ((k + 1 : ℕ) : ℝ) ^ (-θ - 1)) := by
    simpa only [Real.norm_eq_abs, Nat.add_sub_cancel, abs_of_nonneg hpow,
      abs_of_nonneg (NNReal.coe_nonneg _)]
      using hk.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))
  have hν : stepLaw q γ (k : ℤ) ≤
      (max C 0 * c) * ((k + 1 : ℕ) : ℝ) ^ (-θ - 1) := by
    simp only [stepLaw, Int.natCast_nonneg, ite_true, Int.toNat_natCast,
      zpow_neg, zpow_natCast]
    apply (mul_inv_le_iff₀ (pow_pos hγ k)).2
    convert hqk using 1; ring
  rw [Real.norm_eq_abs, abs_of_nonneg (aqTerm_nonneg q hγ k)]
  calc
    _ ≤ (2 * ((k + 1 : ℕ) : ℝ)) *
        ((max C 0 * c) * ((k + 1 : ℕ) : ℝ) ^ (-θ - 1)) := by
      have hν0 : 0 ≤ stepLaw q γ (k : ℤ) := by
        simp only [stepLaw, Int.natCast_nonneg, ite_true, Int.toNat_natCast]
        positivity
      exact mul_le_mul (by push_cast; linarith) hν hν0 (by positivity)
    _ = _ := by
      rw [show -θ = (-θ - 1) + 1 by ring, Real.rpow_add hkpos, Real.rpow_one]
      ring_nf

theorem aqSeries_lt_top {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (hθ : 1 < θ) : aqSeries q γ < ⊤ := by
  unfold aqSeries
  rw [← ENNReal.ofReal_tsum_of_nonneg (aqTerm_nonneg q hq.2.2.1) (summable_aqTerms hq hθ)]
  exact ENNReal.ofReal_lt_top

theorem aq_eq_tsum {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (hθ : 1 < θ) :
    aq q γ = (1 + ∑' k : ℕ, (2 * (k : ℝ) + 1) * stepLaw q γ k) / 2 := by
  have hn : 0 ≤ ∑' k : ℕ, (2 * (k : ℝ) + 1) * stepLaw q γ k :=
    tsum_nonneg (aqTerm_nonneg q hq.2.2.1)
  simp only [aq, aqSeries,
    ← ENNReal.ofReal_tsum_of_nonneg (aqTerm_nonneg q hq.2.2.1) (summable_aqTerms hq hθ),
    ENNReal.toReal_ofReal hn]

end GrowthFragmentationMartingales.T68
