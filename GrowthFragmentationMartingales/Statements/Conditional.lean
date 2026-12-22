/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section4

/-!
# The conditional form of Theorems 4.2 and 4.7

The second clauses of `Theorem4_2` and `Theorem4_7` are identities between means that involve the
tagged path and the sizes of its jumps. The statements below give the paper's form: the size of the
jump of label `(n, j)` is a measurable function `J (n, j)` of the tagged path, and conditionally on
the tagged path the side families `𝐗̂_{n,j}` are independent, with laws `ℙ_x` for `x = J (n, j)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales

/-- Under `P`, for the cell system driven by `(ξ, ζ)` and started from `x`: there are measurable
functions `J l` of the tagged path, one for each label `l = (n, j)`, such that almost surely the
jump of label `l` has size `J l` of the tagged path, and conditionally on the tagged path the side
families are independent, the one of label `l` having the law of the growth-fragmentation started
from `J l` of the tagged path. The conditional statement is tested by nonnegative measurable
functions `G` of the tagged path and `H l` of finitely many side families; the mean over the
growth-fragmentation is taken under `μ`. -/
def SideFamiliesCondIndep {Ω : Type*} [MeasurableSpace Ω] (α x : ℝ) (ξ : Ω → Ulam → Path)
    (ζ : Ω → Ulam → ℝ≥0∞) (μ : Measure Ω) (P : Measure (Ω × (ℕ → ℕ))) : Prop :=
  ∃ J : ℕ × ℕ → (ℝ≥0 → ℝ × ℕ) → ℝ, (∀ l, Measurable (J l)) ∧
    (∀ l, ∀ᵐ p ∂P, labelJumpSize α x (ξ p.1) (ζ p.1) p.2 l.1 l.2 =
      J l (taggedPath α x (ξ p.1) (ζ p.1) p.2)) ∧
    ∀ (S : Finset (ℕ × ℕ)) (G : (ℝ≥0 → ℝ × ℕ) → ℝ≥0∞), Measurable G →
    ∀ H : ℕ × ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞, (∀ l, Measurable (H l)) →
      ∫⁻ p, G (taggedPath α x (ξ p.1) (ζ p.1) p.2) *
          ∏ l ∈ S, H l (sideFamily α x (ξ p.1) (ζ p.1) p.2 l.1 l.2) ∂P =
        ∫⁻ p, G (taggedPath α x (ξ p.1) (ζ p.1) p.2) *
          ∏ l ∈ S, ∫⁻ w, H l (pop α (J l (taggedPath α x (ξ p.1) (ζ p.1) p.2)) (ξ w) (ζ w))
            ∂μ ∂P

/-- **Theorem 4.2(ii)**, conditional form: under `𝒫̂⁺_1`, conditionally on the tagged cell and its
generation, the side families are independent, each started from the size of its jump, which is a
function of the tagged path. -/
def Theorem4_2Conditional : Prop :=
  ∀ (c : Characteristics) (ωp α : ℝ), c.IsAdmissible ωp →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
    ∀ P : Measure (Ω × (ℕ → ℕ)), IsTiltedLaw α 1 ξ ζ μ ωp P →
      SideFamiliesCondIndep α 1 ξ ζ μ P

/-- **Theorem 4.7(ii)**, conditional form: the same under `𝒫̂⁻_1`. -/
def Theorem4_7Conditional : Prop :=
  ∀ (c : Characteristics) (ωp ωm α : ℝ), c.IsAdmissible ωp → c.IsLowerRoot ωm ωp →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
    ∀ A : Ω → Measure (ℕ → ℕ), (∀ᵐ w ∂μ, IsAreaMeasure α 1 (ξ w) (ζ w) ωm (A w)) →
    ∀ P : Measure (Ω × (ℕ → ℕ)), IsAreaTiltedLaw 1 μ ωm A P →
      SideFamiliesCondIndep α 1 ξ ζ μ P

end GrowthFragmentationMartingales
