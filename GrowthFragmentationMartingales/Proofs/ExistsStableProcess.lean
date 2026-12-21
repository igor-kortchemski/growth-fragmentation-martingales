/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.Stable.Realization
public import GrowthFragmentationMartingales.Proofs.Stable.Marginals

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace GrowthFragmentationMartingales

/-- All admissible strictly stable characteristic exponents have a càdlàg realization. -/
theorem existsStableProcess_proof : ExistsStableProcess := by
  classical
  intro θ ρ C hθ hθ₂ hρ hρ₁ hp hm hC
  have hmarginal (t : ℝ≥0) : ∃ Q : ProbabilityMeasure ℝ, ∀ u : ℝ, 0 < u →
      charFun (Q : Measure ℝ) u =
        Complex.exp (-(((t : ℝ) * C * u ^ θ : ℝ) : ℂ) *
          Complex.exp (Complex.I * (Real.pi * θ * (1 / 2 - ρ)))) := by
    rcases eq_or_ne θ 1 with rfl | hne
    · exact N10.exists_stableMarginal_one ρ C hρ hρ₁ hC t
    · exact N10.exists_stableMarginal_of_ne_one hθ hθ₂ hne hρ.le hρ₁.le hp hm hC t
  choose ν hν using hmarginal
  let ψ (u : ℝ) := -((C * |u| ^ θ : ℝ) : ℂ) *
    Complex.exp (Complex.I * (Real.pi * θ * (1 / 2 - ρ) * SignType.sign u))
  have hfull (t : ℝ≥0) (u : ℝ) : charFun (ν t : Measure ℝ) u =
      Complex.exp (-(((t : ℝ) * C * |u| ^ θ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.pi * θ * (1 / 2 - ρ) * SignType.sign u))) := by
    rcases lt_trichotomy u 0 with hu | rfl | hu
    · have hneg : 0 < -u := neg_pos.mpr hu
      rw [← neg_neg u, charFun_neg, hν t _ hneg]
      rw [neg_neg, abs_of_neg hu, sign_neg hu]
      simp only [← Complex.exp_conj, map_mul, map_neg, map_sub, map_div₀, map_one,
        map_ofNat, Complex.conj_ofReal, Complex.conj_I, SignType.coe_neg_one]
      congr 2
      ring_nf
    · simp [Real.zero_rpow hθ.ne']
    · rw [abs_of_pos hu, sign_pos hu]
      simpa using hν t u hu
  have hsemigroup := N10.semigroup_of_charFun ν ψ (fun t u => by
    rw [hfull]
    dsimp [ψ]
    push_cast
    ring_nf)
  exact N10.stableProcess_of_semigroup ν hsemigroup hfull

end GrowthFragmentationMartingales
