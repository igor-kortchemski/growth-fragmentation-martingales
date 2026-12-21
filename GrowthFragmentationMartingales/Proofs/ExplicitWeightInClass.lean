/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.Weights.ExplicitAsymptotic
public import GrowthFragmentationMartingales.Proofs.Weights.GammaRatio
public import GrowthFragmentationMartingales.Proofs.Weights.ExplicitCriticalSeries

public section

namespace GrowthFragmentationMartingales

/-- The weights in `eq:explicite` belong to the critical weight class. -/
theorem explicitWeightInClass_proof : ExplicitWeightInClass := by
  intro θ hθ
  obtain ⟨hsum, hderiv⟩ := N18.criticalSeries hθ
  exact N12.explicit_isWeightClass_of_criticalSeries hθ hsum hderiv

end GrowthFragmentationMartingales
