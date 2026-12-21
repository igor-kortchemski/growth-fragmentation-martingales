/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.KappaTheta.GammaIdentity

@[expose] public section

namespace GrowthFragmentationMartingales.KappaTheta

/-- The Gamma expression for Beta, with Mathlib's reciprocal Gamma at its zeros. -/
noncomputable def gammaBeta (a b : ℝ) : ℝ :=
  Real.Gamma a * Real.Gamma b * (Real.Gamma (a + b))⁻¹

/-- Multiplication of the Beta kernel by `x² (3 - 2x)`. -/
noncomputable def polynomialGammaBeta (a b : ℝ) : ℝ :=
  3 * gammaBeta (a + 2) b - 2 * gammaBeta (a + 3) b

theorem gammaBeta_symm (a b : ℝ) : gammaBeta b a = gammaBeta a b := by
  rw [gammaBeta, gammaBeta, add_comm b a, mul_comm (Real.Gamma b)]

theorem gammaBeta_shift {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    gammaBeta (a + 1) b + gammaBeta a (b + 1) = gammaBeta a b := by
  have hrec (x : ℝ) : (Real.Gamma x)⁻¹ = x * (Real.Gamma (x + 1))⁻¹ := by
    apply Complex.ofReal_injective
    push_cast
    simpa only [← Complex.ofReal_add, ← Complex.ofReal_one, Complex.Gamma_ofReal] using
      Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (x : ℂ)
  simp only [gammaBeta, Real.Gamma_add_one ha, Real.Gamma_add_one hb,
    show a + 1 + b = a + b + 1 by ring, show a + (b + 1) = a + b + 1 by ring]
  rw [hrec (a + b)]
  ring

theorem polynomialGammaBeta_add_symm {a b : ℝ}
    (ha : a ≠ 0) (ha₁ : a + 1 ≠ 0) (ha₂ : a + 2 ≠ 0)
    (hb : b ≠ 0) (hb₁ : b + 1 ≠ 0) (hb₂ : b + 2 ≠ 0) :
    polynomialGammaBeta a b + polynomialGammaBeta b a = gammaBeta a b := by
  have h₀ := gammaBeta_shift ha hb
  have h₁ := gammaBeta_shift ha₁ hb
  have h₂ := gammaBeta_shift ha hb₁
  have h₃ := gammaBeta_shift ha₂ hb
  have h₄ := gammaBeta_shift ha₁ hb₁
  have h₅ := gammaBeta_shift ha hb₂
  simp only [show ∀ x : ℝ, x + 1 + 1 = x + 2 from fun x => by ring,
    show ∀ x : ℝ, x + 2 + 1 = x + 3 from fun x => by ring] at h₁ h₂ h₃ h₄ h₅
  rw [polynomialGammaBeta, polynomialGammaBeta, gammaBeta_symm a (b + 2),
    gammaBeta_symm a (b + 3)]
  linarith only [h₀, h₁, h₂, h₃, h₄, h₅]

theorem polynomialGammaBeta_diagonal {a : ℝ}
    (ha : a ≠ 0) (ha₁ : a + 1 ≠ 0) (ha₂ : a + 2 ≠ 0) :
    polynomialGammaBeta a a = gammaBeta a a / 2 := by
  have h := polynomialGammaBeta_add_symm ha ha₁ ha₂ ha ha₁ ha₂
  linarith

theorem polynomialGammaBeta_mul_quadratic {b : ℝ} (hb : b ≠ 0)
    (hb₃ : b + 3 ≠ 0) (hb₄ : b + 4 ≠ 0) :
    3 * gammaBeta (b + 3) b - 5 * gammaBeta (b + 4) b + 2 * gammaBeta (b + 5) b =
      polynomialGammaBeta (b + 1) (b + 1) := by
  have h₃ := gammaBeta_shift hb₃ hb
  have h₄ := gammaBeta_shift hb₄ hb
  rw [show b + 3 + 1 = b + 4 by ring] at h₃
  rw [show b + 4 + 1 = b + 5 by ring] at h₄
  rw [polynomialGammaBeta, show b + 1 + 2 = b + 3 by ring, show b + 1 + 3 = b + 4 by ring]
  linarith only [h₃, h₄]

end GrowthFragmentationMartingales.KappaTheta
