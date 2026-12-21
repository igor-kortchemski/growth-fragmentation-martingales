/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.ExplorationLimits
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.BallLimits
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.DiscoveryLimit
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.ConvolutionEnvelope
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.Histories
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.BallDetermination
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.WindowReduction
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.StepRigidity
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.SuccessorCode
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.DiscoveryGeometry
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.DiscoveryEnvelope
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.DiscoveryMass
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.HistoryNormalization
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.HistoryPath
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.WindowHitting
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.NeighborhoodHitting
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.PartitionRatios
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.WedgeClosure
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.WedgeSchedule
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.AdjacentLaw
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.AdjacentGeometry
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.WedgeProgress
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.ProgressProbability
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.StarFilling
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.AdjacentSupport
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.WedgeCounting

public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.WedgeBalls

/-!
# Proof of `ExistsInfiniteBoltzmann`

1. `tendsto_sized_exploration` computes the limit of each finite history
   from the size convolution in Proposition 6.3. `history_limits_compatible`
   aggregates normalized limits under truncation.
2. `child_code_injective` classifies successors by stopping, an identified
   frontier slot, or a discovered face degree. `discovery_mass_bound`
   combines the convolution envelope with the discovery geometry and
   summable degree weights. This proves `history_child_coverage`. The time
   zero identity and `history_normalization_step` then give
   `exists_normalized_history_limits` and `exists_history_path_law`.
3. `wedgeAlgorithm` prioritizes the least unfinished vertex target.
   `vertexTarget_closed_of_adjacent` closes the selected rotation when
   its adjacent darts are identified. At half-perimeter at least two,
   `adjacent_hole_lengths` gives the change in hole sizes and
   `shorter_hole_path_mass_lower_bound` bounds the mass of a
   realized child below by a uniform fraction of its parent.
   `exists_adjacent_child` realizes that successor by gluing a rooted
   star and replaying the parent exploration. At half-perimeter one,
   use a discovery of positive weight before the adjacent identification.
   Count readable and closed priorities below a fixed bound. This allows
   a discovery that makes a smaller priority readable to count as
   progress. `historyPriorityCount_two_steps` gives a uniform lower
   bound on progress from each eligible history. Since the count
   stabilizes on every path, `ae_all_words_closed` gives eventual
   closure of every finite word, and `ae_history_glues_ball` gives
   `∀ r, ∀ᵐ x ∂ν, ∃ n, HistoryGluesBall r (x.val n)`.
4. `exists_face_window_of_glued_neighborhood` bounds the additional radius
   needed to display the incident faces.
   `exists_infiniteBoltzmann_of_neighborhood_hitting` yields the
   finite-law `GluedWindowCoverage` estimate and constructs the
   probability measure from the normalized cylinder limits.
-/

public section

open MeasureTheory
open scoped NNReal

namespace GrowthFragmentationMartingales

namespace InfBoltzmann

/-- The wedge algorithm certifies each fixed ball and its incident faces
on finite families of histories carrying arbitrarily large limiting mass. -/
theorem wedge_gluedWindowCoverage {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) : GluedWindowCoverage q ℓ wedgeAlgorithm := by
  obtain ⟨ν, hν, hlim⟩ := exists_history_path_law hq wedgeAlgorithm hℓ
  let : IsProbabilityMeasure ν := hν
  exact gluedWindowCoverage_of_history_hitting ν hlim
    (window_hitting_of_neighborhood_hitting ν (ae_history_glues_ball hq ν hlim))

end InfBoltzmann

theorem existsInfiniteBoltzmann_proof : ExistsInfiniteBoltzmann := by
  intro q c γ θ hq ℓ hℓ
  have hpos : 0 < ℓ := hℓ
  obtain ⟨ν, hν, hlim⟩ := InfBoltzmann.exists_history_path_law hq InfBoltzmann.wedgeAlgorithm hpos
  let : IsProbabilityMeasure ν := hν
  exact InfBoltzmann.exists_infiniteBoltzmann_of_neighborhood_hitting hq hpos ν hlim
    (InfBoltzmann.ae_history_glues_ball hq ν hlim)

end GrowthFragmentationMartingales
