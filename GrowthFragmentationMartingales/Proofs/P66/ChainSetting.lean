/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.DriverDirection
public import GrowthFragmentationMartingales.Proofs.P66.DriftLimit

public section

open MeasureTheory SelfSimilarMarkovChains
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P66

/-- Assemble the analytic hypotheses of the chain invariance principles
in the clock and truncation of Proposition 6.6. -/
theorem perimeterSetting {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (rule : PerimeterRule) {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    {μ : ℕ+ → Measure Ω} {X : ℕ+ → ℕ → Ω → ℕ+}
    (hμ : ∀ n, IsProbabilityMeasure (μ n))
    (hX : ∀ n, IsChain (perimeterKernel hq rule) n (X n) (μ n))
    {ν : Measure W} {ξ : W → Path} {ζ : W → ℝ≥0∞}
    {ch : Characteristics} (hξ : IsDriver ch ξ ζ ν) (hσ : ch.sigmaSq = 0)
    (hP : perimeterJumpMeasure rule c θ = ENNReal.ofReal (cq c θ) • ch.levy)
    (hb : perimeterDrift rule c θ = packageDrift (cq c θ) ch) :
    Setting (perimeterKernel hq rule) (shiftedScale θ) (perimeterJumpMeasure rule c θ)
      (perimeterDrift rule c θ) 0 θ μ X ν (fun t w => ξ w ((cq c θ).toNNReal * t)) := by
  have ha := cq_pos hq
  have hatom (y : ℝ) : ch.levy {y} = 0 := by
    have hh := perimeterJumpMeasure_singleton rule c θ y
    rw [hP, Measure.smul_apply, smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (ENNReal.ofReal_pos.mpr ha).ne'
  refine ⟨isScale_shifted (by linarith [hq.2.2.2.1]), ?_, a1_perimeterKernel hq rule,
    a2_perimeterKernel hq rule, hμ, hX, hξ.isProbabilityMeasure, ?_⟩
  · rw [hP]
    exact isLevyMeasure_smul (hatom (-1)) (hatom 1)
  · rw [hP, hb]
    exact isLevy_accelerate_of_charExponent hq hξ (charExponent_eq_of_packageDrift hσ ha.le)

end GrowthFragmentationMartingales.P66
