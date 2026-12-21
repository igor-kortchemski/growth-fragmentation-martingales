/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.P46.AreaKernel
public import GrowthFragmentationMartingales.Proofs.P46.AreaCylinder

/-!
# Proof of `ExistsAreaTiltedLaw`

* `N20.generationBirthMass_uniform_moment` bounds a moment of order greater than one
  uniformly in generation.
* `N20.setLIntegral_area_leafCylinder` passes the conditional descendant mean to the
  area limit. Its root case is `N20.lintegral_area_univ`.
* `N20.exists_areaTiltedLaw_of_mean` normalizes the joint law of the cell system and leaf
  using the expected total area.
-/

public section

namespace GrowthFragmentationMartingales

/-- The area-tilted probability law in Proposition 4.6 exists for every measurable area kernel. -/
theorem existsAreaTiltedLaw_proof : ExistsAreaTiltedLaw := by
  intro c wp q α x had hlo hx Ω mΩ μ ξ ζ h A hA hArea
  exact N20.exists_areaTiltedLaw_of_mean hx hA (N20.lintegral_area_univ h had hlo hx hArea)

end GrowthFragmentationMartingales
