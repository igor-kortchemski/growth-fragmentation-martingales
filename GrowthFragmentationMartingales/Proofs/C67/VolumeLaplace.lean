/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.OffspringLaplace
public import GrowthFragmentationMartingales.Proofs.P64.TransformLimit
public import Mathlib.Analysis.Calculus.Deriv.Slope

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
open BGW.StableTrees BGW.StableTrees.Attraction
open BGW.StableTrees.Attraction.LaplaceExpansion

namespace GrowthFragmentationMartingales.C67

private theorem ofReal_centeredLaplace_stepLaw {μ : PMF ℕ} (hμ : IsCritical μ)
    {u : ℝ} (hu : 0 ≤ u) :
    ENNReal.ofReal (centeredLaplace (BGW.StableTrees.stepLaw μ) u) =
      ∑' k : ℕ, ENNReal.ofReal (Real.exp (-u * ((k : ℝ) - 1))) * μ k := by
  let := isProbabilityMeasure_stepLaw μ
  have hi := centeredLaplace_integrable (stepLaw_lt_neg_one μ) hu
  rw [centeredLaplace, ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun _ => Real.exp_nonneg _), mean_stepLaw hμ, BGW.StableTrees.stepLaw,
    lintegral_map (measurable_of_countable _) (measurable_of_countable _), lintegral_countable']
  simp [PMF.toMeasure_apply_singleton]

theorem leafTransform_pos {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {s : ℝ≥0∞} (hs : 0 < s) :
    0 < P64.leafTransform (P61.mobileOffspring q γ hq) s := by
  rw [P64.leafTransform_eq_offspring]
  exact (ENNReal.mul_pos (P61.mobileOffspring_zero_pos hq).ne' hs.ne').trans_le
    (le_add_right le_rfl)

/-- The centered walk transform evaluated at the negative logarithm of the leaf
generating function satisfies the exact critical offspring equation. -/
theorem leafTransform_centeredLaplace_balance {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {s : ℝ≥0∞} (hs₀ : 0 < s) (hs₁ : s < 1) :
    let μ := P61.mobileOffspring q γ hq
    let T := (P64.leafTransform μ s).toReal
    T * (centeredLaplace (BGW.StableTrees.stepLaw μ) (-Real.log T) - 1) =
      (μ 0).toReal * (1 - s.toReal) := by
  intro μ T
  let W := P64.leafTransform μ s
  have hW₀ : 0 < W := leafTransform_pos hq hs₀
  have hW₁ : W < 1 := P64.leafTransform_lt_one hq hs₁
  have hWfin : W ≠ ⊤ := ne_top_of_lt (hW₁.trans ENNReal.one_lt_top)
  have hT₀ : 0 < T := ENNReal.toReal_pos hW₀.ne' hWfin
  have hT₁ : T < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hWfin ENNReal.one_ne_top).mpr hW₁
  let L := centeredLaplace (BGW.StableTrees.stepLaw μ) (-Real.log T)
  have hu : 0 ≤ -Real.log T := neg_nonneg.mpr (Real.log_nonpos hT₀.le hT₁.le)
  have hL : 0 ≤ L := integral_nonneg fun _ => Real.exp_nonneg _
  have hsum : W * ENNReal.ofReal L = ∑' k, μ k * W ^ k := by
    rw [ofReal_centeredLaplace_stepLaw (P61.mobileOffspring_critical hq) hu,
      ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro k
    have hW : W = ENNReal.ofReal T := (ENNReal.ofReal_toReal hWfin).symm
    have he : T * Real.exp (-(-Real.log T) * ((k : ℝ) - 1)) = T ^ k := by
      rw [neg_neg, Real.exp_mul, Real.exp_log hT₀]
      calc
        _ = T ^ (1 : ℝ) * T ^ ((k : ℝ) - 1) := by rw [Real.rpow_one]
        _ = T ^ k := by
          rw [← Real.rpow_add hT₀, show 1 + ((k : ℝ) - 1) = k by ring, Real.rpow_natCast]
    rw [hW, ← ENNReal.ofReal_pow hT₀.le, ← mul_assoc, ← ENNReal.ofReal_mul hT₀.le, he, mul_comm]
  rw [tsum_eq_zero_add' ENNReal.summable, pow_zero, mul_one] at hsum
  have hbranch : W = μ 0 * s + ∑' k, μ (k + 1) * W ^ (k + 1) :=
    P64.leafTransform_eq_offspring μ s
  have hbal : W * ENNReal.ofReal L + μ 0 * s = W + μ 0 := by
    rw [hsum, add_assoc, add_comm (∑' b : ℕ, μ (b + 1) * W ^ (b + 1)) (μ 0 * s),
      ← hbranch, add_comm]
  have hsfin : s ≠ ⊤ := ne_top_of_lt (hs₁.trans ENNReal.one_lt_top)
  have hreal := congrArg ENNReal.toReal hbal
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hWfin ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (μ.apply_ne_top 0) hsfin),
    ENNReal.toReal_add hWfin (μ.apply_ne_top 0), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hL] at hreal
  change T * (L - 1) = (μ 0).toReal * (1 - s.toReal)
  change T * L + (μ 0).toReal * s.toReal = T + (μ 0).toReal at hreal
  linarith

end GrowthFragmentationMartingales.C67
