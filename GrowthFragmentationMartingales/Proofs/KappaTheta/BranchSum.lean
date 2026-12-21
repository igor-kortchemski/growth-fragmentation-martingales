/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.KappaTheta.NegativeBranch

@[expose] public section

open MeasureTheory Set

namespace GrowthFragmentationMartingales.KappaTheta

/-- The linear term left by the two compensated jump-ratio integrals. -/
noncomputable def branchSlope (θ : ℝ) : ℝ :=
  densityConstant θ * (gammaBeta (1 - θ) (1 - θ) / 2 +
    positiveMultiplier θ * (gammaBeta (2 * θ + 1) (-θ) - gammaBeta (2 * θ) (-θ)))

/-- The two convergent, compensated branch integrals yield the cumulant up to the
linear term coming from the choice of compensation. -/
theorem integral_branches_eq_kappaTheta_add_linear {θ q : ℝ}
    (hθ₀ : 0 < θ) (hθ₂ : θ < 2) (hθ₁ : θ ≠ 1) (hq : θ < q) (hq₂ : q < 2 * θ + 1) :
    densityConstant θ * ((∫ x in Ioo (1 / 2 : ℝ) 1, symmetricNegative (-θ) q x) +
      positiveMultiplier θ * (∫ x in Ioi (1 : ℝ), positiveKernel θ q x)) =
      kappaTheta θ q + branchSlope θ * q := by
  have hn := integral_symmetricNegative (b := -θ) (q := q) (by linarith) (by linarith)
    (neg_ne_zero.mpr hθ₀.ne') (fun h => hθ₁ (by linarith))
  have hp := integral_positive_compensated hθ₀ hθ₂ hθ₁ hq₂
  have hc := gamma_constant_branches_cancel hθ₀ hθ₂ hθ₁
  have hg := densityConstant_mul_gamma_branches hθ₀ hθ₂ hθ₁ hq hq₂
  unfold positiveKernel
  rw [hn, hp, ← hg, branchSlope]
  simp only [gammaBeta, div_eq_mul_inv, show -θ + q = q - θ by ring,
    show -θ + -θ = -2 * θ by ring, show -θ + 1 = 1 - θ by ring,
    show q - θ + -θ = q - 2 * θ by ring, show 2 * θ + 1 + -θ = θ + 1 by ring,
    show 2 * θ + -θ = θ by ring] at hc ⊢
  linear_combination -(densityConstant θ) * hc

end GrowthFragmentationMartingales.KappaTheta
