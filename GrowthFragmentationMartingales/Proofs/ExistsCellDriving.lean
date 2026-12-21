/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Sections23
public import GrowthFragmentationMartingales.Proofs.Driver.Realization
public import GrowthFragmentationMartingales.Proofs.Driver.Semigroup

public section

open MeasureTheory
open scoped ENNReal

namespace GrowthFragmentationMartingales

/-- A probability space carrying one driver with the prescribed characteristics. -/
theorem exists_driver (c : Characteristics) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (ξ : Ω → Path)
      (ζ : Ω → ℝ≥0∞), IsDriver c ξ ζ μ := by
  obtain ⟨ν, hzero, hadd, hcont, hmom⟩ := N1.exists_semigroup c
  exact N1.driver_of_semigroup c ν hzero hadd hcont hmom

/-- Existence of an independent driving family indexed by the Ulam tree. -/
theorem existsCellDriving_proof : ExistsCellDriving := by
  intro c
  obtain ⟨Ω, mΩ, μ, ξ, ζ, h⟩ := exists_driver c
  exact N1.cellDriving_of_driver h

end GrowthFragmentationMartingales
