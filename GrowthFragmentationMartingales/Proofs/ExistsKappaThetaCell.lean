/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.KappaTheta.Endpoint
public import GrowthFragmentationMartingales.Proofs.KappaTheta.AtOne

/-!
# Proof of `ExistsKappaThetaCell`

Lévy characteristics for Proposition 5.2(iv) (`prop:hyper`).
-/

public section

namespace GrowthFragmentationMartingales

theorem existsKappaThetaCell_proof : ExistsKappaThetaCell := by
  intro θ hθ
  by_cases h : θ = 1
  · subst θ
    exact ⟨_, KappaTheta.isKappaThetaCell_one⟩
  · exact ⟨_, KappaTheta.isKappaThetaCell_of_ne_one hθ h⟩

end GrowthFragmentationMartingales
