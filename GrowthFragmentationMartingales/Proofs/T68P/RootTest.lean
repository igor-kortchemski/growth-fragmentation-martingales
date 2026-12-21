/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.JoinedRestartPaths

/-!
Project the joined path onto its root coordinate for the depth-zero volume test.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68P

open T68R

private def rootAddress (D : ℕ) : cutoffAddresses (D + 1) :=
  (cutoffAddresses_succ_equiv D).symm none

/-- The depth-zero observation is the root coordinate at every finite
successor depth. -/
def rootCoordinatePath (D : ℕ) (f : CadlagPath (cutoffAddresses (D + 1) → ℝ)) : CadlagPath ℝ :=
  ⟨fun t => f t (rootAddress D), f.isCadlag.continuous_comp (continuous_apply _)⟩

theorem rootCoordinatePath_apply (D : ℕ) (f : CadlagPath (cutoffAddresses (D + 1) → ℝ)) (t : ℝ≥0) :
    rootCoordinatePath D f t = f t ((cutoffAddresses_succ_equiv D).symm none) := by unfold rootCoordinatePath rootAddress; rfl

theorem continuous_rootCoordinatePath (D : ℕ) : Continuous (rootCoordinatePath D) := by
  apply continuous_iff_seqContinuous.mpr
  intro u f h
  apply CadlagPath.tendsto_nhds_iff_j1Tendsto.mpr
  exact (CadlagPath.tendsto_nhds_iff_j1Tendsto.mp h).comp_continuous f.isCadlag
    (continuous_apply (rootAddress D))

theorem rootCoordinatePath_joinedRestartPath (θ : ℝ) (D : ℕ) (z : RestartJoinData D) :
    rootCoordinatePath D (joinedRestartPath θ D z) = z.1.2.2.2 := by
  apply CadlagPath.ext
  intro t
  change (match cutoffAddresses_succ_equiv D (rootAddress D) with
    | none => z.1.2.2.2 t
    | some (b, a) => (if z.1.1 = true then fromBirthPath z.1.2.1 (restartAgePath θ D z b) t a else 0)) = _
  rw [rootAddress, Equiv.apply_symm_apply]

/-- At the root, each conditional child-law term tests exactly the same
stopped-parent path. The depth-zero calculation uses only the sum of
the three coefficients. -/
theorem lintegral_joinedRestart_root_test (θ : ℝ) (D : ℕ) (P : StoppedRestartParent)
    (Q : ProbabilityMeasure (CadlagPath (cutoffAddresses D → ℝ) × CadlagPath (cutoffAddresses D → ℝ)))
    (f : CadlagPath ℝ → ℝ≥0∞) :
    (∫⁻ z, f (rootCoordinatePath D (joinedRestartPath θ D (P, z.1, z.2))) ∂(Q : Measure (CadlagPath (cutoffAddresses D → ℝ) × CadlagPath (cutoffAddresses D → ℝ)))) =
      f P.2.2.2 := by
  simp only [rootCoordinatePath_joinedRestartPath, lintegral_const, measure_univ, mul_one]

end GrowthFragmentationMartingales.T68P
