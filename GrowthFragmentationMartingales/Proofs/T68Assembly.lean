/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.T68.Series
public import GrowthFragmentationMartingales.Proofs.T68.PopulationFinite
public import GrowthFragmentationMartingales.Proofs.T68R.OrdinaryParentMatches
public import GrowthFragmentationMartingales.Proofs.T68Infinite

public section

open Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales

/-- The pointed convergence clause of Theorem 6.8 (`thm:GF`). -/
@[expose] def PointedClause68 : Prop :=
  ∀ (q : ℕ → ℝ≥0) (c γ θ : ℝ), IsWeightClass q c γ θ → 1 < θ →
  ∀ cL : Characteristics, IsKappaThetaCell θ cL →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
    (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving cL ξ ζ μ →
    let α : ℝ := 1 - θ
    let speed : ℝ := 2 * cq c θ / aq q γ
    let X : Ω → ℝ≥0 → EllDec (θ + 3 / 2) := fun w t =>
      rankFamily (θ + 3 / 2) fun u : Ulam => cellAt α 1 (ξ w) (ζ w) u (Real.toNNReal (speed * t))
    let L : (ℓ : ℕ) → BMap → ℝ≥0 → EllDec (θ + 3 / 2) := fun ℓ m t =>
      rankFamily (θ + 3 / 2) fun cy : dualBallCycles m.toRootedMap ⌊(ℓ : ℝ) ^ (θ - 1) * t⌋₊ =>
        (cy.1.ncard : ℝ) / 2 / ℓ
    ∀ Ar : Ω → Measure (ℕ → ℕ), (∀ᵐ w ∂μ, IsAreaMeasure α 1 (ξ w) (ζ w) (θ + 1 / 2) (Ar w)) →
    ∀ P : Measure (Ω × (ℕ → ℕ)), IsAreaTiltedLaw 1 μ (θ + 1 / 2) Ar P →
      TendstoInLaw atTop (pointedBoltzmannLaw q) (fun ℓ p t => L ℓ p.map t) P fun p t => X p.1 t

/-- Theorem 6.8 (`thm:GF`) from Proposition 6.6 and the pointed convergence clause. -/
theorem theorem6_8_of_pointed : Proposition6_6 → PointedClause68 → Theorem6_8 := by
  intro h66 hPt q c γ θ hq hθ cL hL Ω mΩ μ ξ ζ hξ
  have hθ' : θ < 3 / 2 := hq.2.2.2.2.1
  obtain ⟨hSummOrd, hSummInf, hSummPt⟩ :=
    T68.ae_kappaTheta_popSum_finite_three_laws hθ hθ' hL hξ
  have hOrd := T68R.tendstoInLaw_ordinary_ranked_of_proposition6_6 h66 hq hθ hL hξ
  simp only
  refine ⟨T68.aqSeries_lt_top hq hθ, ⟨hSummOrd, hOrd⟩, ?_, ?_⟩
  · intro P hP
    exact ⟨hSummInf P hP, fun U hU =>
      T68I.tendstoInLaw_infinite_of_ordinary hq hθ hL hξ hOrd hP U hU⟩
  · intro Ar hAr P hP
    exact ⟨hSummPt Ar P hP, hPt q c γ θ hq hθ cL hL Ω μ ξ ζ hξ Ar hAr P hP⟩

end GrowthFragmentationMartingales
