/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.Weights.Nondegenerate

/-!
# Proof of `WeightClassNondegenerate`

The total masses normalize by `P61.pointedTotal`, and positivity of the unpointed
partition function follows from nonvanishing of the pointed total.
-/

public section

namespace GrowthFragmentationMartingales

/-- The weight class has nondegenerate finite Boltzmann laws (`eq:egalbullet`). -/
theorem weightClassNondegenerate_proof : WeightClassNondegenerate :=
  N12.weightClassNondegenerate_proof

end GrowthFragmentationMartingales
