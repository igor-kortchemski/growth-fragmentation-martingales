/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.P66.RegularVariation
public import GrowthFragmentationMartingales.Proofs.P66.HarmonicWeights
public import GrowthFragmentationMartingales.Proofs.P66.HarmonicConvolution
public import GrowthFragmentationMartingales.Proofs.P66.PositiveTail
public import GrowthFragmentationMartingales.Proofs.P66.UpwardTail
public import GrowthFragmentationMartingales.Proofs.P66.PartitionIntegral
public import GrowthFragmentationMartingales.Proofs.P66.OffspringInverse
public import GrowthFragmentationMartingales.Proofs.P66.PartitionSeries
public import GrowthFragmentationMartingales.Proofs.P66.StieltjesLimit
public import GrowthFragmentationMartingales.Proofs.P66.StieltjesBeta
public import GrowthFragmentationMartingales.Proofs.P66.PartitionAsymptotic
public import GrowthFragmentationMartingales.Proofs.P66.PartitionDifferences
public import GrowthFragmentationMartingales.Proofs.P66.PerimeterAtoms
public import GrowthFragmentationMartingales.Proofs.P66.HarmonicRows
public import GrowthFragmentationMartingales.Proofs.P66.HarmonicExpansion
public import GrowthFragmentationMartingales.Proofs.P66.LargestConvolution
public import GrowthFragmentationMartingales.Proofs.P66.LargestRows
public import GrowthFragmentationMartingales.Proofs.P66.WalkDrift
public import GrowthFragmentationMartingales.Proofs.P66.DriftCompensation
public import GrowthFragmentationMartingales.Proofs.P66.WalkTailLimit
public import GrowthFragmentationMartingales.Proofs.P66.DriftLimit
public import GrowthFragmentationMartingales.Proofs.P66.ChainBridge
public import GrowthFragmentationMartingales.Proofs.P66.CycleTracking
public import GrowthFragmentationMartingales.Proofs.P66.OrderedPeel
public import GrowthFragmentationMartingales.Proofs.P66.WatchTransport
public import GrowthFragmentationMartingales.Proofs.P66.OrdinaryContinuation
public import GrowthFragmentationMartingales.Proofs.P66.MarkedContinuation
public import GrowthFragmentationMartingales.Proofs.P66.MarkedSlots
public import GrowthFragmentationMartingales.Proofs.P66.MarkedCylinderStep
public import GrowthFragmentationMartingales.Proofs.P66.InfiniteWatch
public import GrowthFragmentationMartingales.Proofs.P66.MarkedWatch
public import GrowthFragmentationMartingales.Proofs.P66.PointedWatch
public import GrowthFragmentationMartingales.Proofs.P66.PointedWatchCover
public import GrowthFragmentationMartingales.Proofs.P66.PointedStepBound
public import GrowthFragmentationMartingales.Proofs.P66.PointedPrefixLaw
public import GrowthFragmentationMartingales.Proofs.P66.InfiniteWatchCover
public import GrowthFragmentationMartingales.Proofs.P66.InfiniteStepBound
public import GrowthFragmentationMartingales.Proofs.P66.ContinuationCover
public import GrowthFragmentationMartingales.Proofs.P66.LargestChain
public import GrowthFragmentationMartingales.Proofs.P66.AtomLimit
public import GrowthFragmentationMartingales.Proofs.P66.AtomEnvelope
public import GrowthFragmentationMartingales.Proofs.P66.RatioGrid
public import GrowthFragmentationMartingales.Proofs.P66.GridDominance
public import GrowthFragmentationMartingales.Proofs.P66.LimitTests
public import GrowthFragmentationMartingales.Proofs.P66.LargestLevyMeasure
public import GrowthFragmentationMartingales.Proofs.P66.StepBounds
public import GrowthFragmentationMartingales.Proofs.P66.LocalAtomBounds
public import GrowthFragmentationMartingales.Proofs.P66.QuadraticCutoff
public import GrowthFragmentationMartingales.Proofs.P66.Normalization
public import GrowthFragmentationMartingales.Proofs.P66.Lamperti
public import GrowthFragmentationMartingales.Proofs.P66.CellIdentification
public import GrowthFragmentationMartingales.Proofs.P66.PackageCutoff
public import GrowthFragmentationMartingales.Proofs.P66.DriverDirection
public import GrowthFragmentationMartingales.Proofs.P66.ChainSetting
public import GrowthFragmentationMartingales.Proofs.P66.PackageLimits
public import GrowthFragmentationMartingales.Proofs.P66.VersionLimits
public import GrowthFragmentationMartingales.Proofs.P66.AbsorbedChain
public import GrowthFragmentationMartingales.Proofs.P66.LimitReindex
public import GrowthFragmentationMartingales.Proofs.P66.ShiftBalance
public import GrowthFragmentationMartingales.Proofs.P66.UpperDrift
public import GrowthFragmentationMartingales.Proofs.P66.LowerDrift
public import GrowthFragmentationMartingales.Proofs.P66.DriftTransfer
public import GrowthFragmentationMartingales.Proofs.P66.ShiftedLevyMeasure

/-!
# Proof of `Proposition6_6`

## Proof plan

Write `scale θ n := (n : ℝ) ^ θ`, and write `pUp`, `pLargest` and `pDown` for the
planned kernels on `ℕ+` obtained from the three perimeter chains by adding one to the state.

1. The clock and both walk tails are available as `isScale_rpow`,
   `cq_pos`, `stepLaw_pos_equivalent`, and `stepLaw_neg_equivalent`.
   The proof of `unpointedPerimeterEquivalent` uses the moment formula
   `partWfull_mul_pow_eq_leaf_integral`, substitution by the offspring
   inverse, the exact `partWfull_mul_pow_eq_offspring_series`, and the
   limit and beta integral in `tendsto_stieltjes_sum` and
   `integral_stieltjesKernel`. The bound `tiltedPartition_sub_le` controls
   first differences, and `perimeterWeight_equivalent` gives the three
   weight equivalents.

   The mass of each translated row is `shiftedPerimeterAtom_tsum`.
   The PMF rows are `perimeterKernel hq rule n`. Their harmonic sums are
   `hUp_stepLaw_hasSum`, `hDown_stepLaw_hasSum` and
   `largest_stepLaw_hasSum`. These follow from the finite binomial
   convolutions and the disk mixture. Identify these kernels with the
   actual finite-step peeling laws from 6.3, retaining the ordered split and
   the marked filling.

2. Theorem `a1_perimeterKernel` gives (A1) for the explicit
   `perimeterJumpMeasure rule c θ`. The arrival-ratio grid uses
   `ratioGrid m x = ⌊m * x⌋₊` and evaluates the tests at the translated
   ratio `arrivalRatio m (ratioGrid m x)`. The integrable envelope gives
   domination near ratio zero, ratio one and infinity. The equal-split
   discontinuity affects only one point in the limiting ratio integral.
   The same argument gives `truncated_second_moment_perimeterKernel`.

3. Theorem `a2_perimeterKernel` gives (A2) for
   `perimeterDrift rule c θ` and zero Gaussian coefficient. Its first
   moment uses `hUp_compensator_hasSum`, the quadratic bound for
   `driftCompensand`, and `tendsto_stepLaw_negative_tail`.
   The characteristic identifications are
   `perimeterJumpMeasure_eq_characteristics`, `kappaThetaCell_data`,
   `kappaTheta_shifts_data`, and the three `perimeterDrift` equalities
   for the infinite, locally largest and pointed rules. The upper drift
   is calibrated at `θ + 1`. The two roots calibrate the pointed drift,
   and the cutoff transfer gives the locally largest drift. The
   drivers' directions follow from `upper_driver_not_driftsToBot`,
   `largest_lower_Psi_neg`, and `driver_driftsToBot_of_Psi_neg`.

4. The bound `a3_perimeterKernel` uses `β = (θ - 1 / 2) / 2` at the
   translated clock.

5. The ordinary prefix bound is `perimLargest_prefix_le`.
   For both marked laws, `FrontierMark.map_of_terminal` transports the
   marks through earlier histories. The lemma `letter_slots` identifies the
   new marked index for each oriented discovery or gluing, and
   `measure_infiniteContinuation` and `measure_pointedContinuation`
   give the exact oriented continuation masses. The infinite bound
   `infinite_cylinder_step_le` sums these masses over the allowed
   orientations. For the pointed law, `pointed_cylinder_step_eq` gives the
   exact positive mass on an old marked cylinder. The theorem
   `perimPointed_prefix_eq` sums over the watch-time cover and recovers
   the mass at zero from row normalization. The three resulting chain
   versions are `exists_isChain_perimLargest`, `exists_isChain_perimInf`
   and `exists_isChain_perimPointed`.

6. The theorem `tendstoInLaw_of_perimeterVersions` transfers the package
   limits from the canonical chain to measurable versions and then to the
   original perimeters. It uses `ae_stoppedChain_perimeterKernel_eq` for the
   absorbed rules. The locally largest clause is `tendstoInLaw_perimLargest`.
   Supply the two marked-law bounds to
   `proposition6_6_of_marked_continuation_bounds` to obtain
   `proposition6_6_proof : Proposition6_6`.
-/

public section

open MeasureTheory SelfSimilarMarkovChains PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P66

/-- The convergence part of Proposition 6.6 follows from the three
exact peeling chain laws. -/
theorem proposition6_6_of_perimeterChains
    (hinf : ∀ {q c γ θ}, (hq : IsWeightClass q c γ θ) →
      ∀ (A : EdgePeelingAlgorithm), A.IsExhaustive → ∀ {l : ℕ} {U : Measure BMap},
        0 < l → IsInfiniteBoltzmann q l U →
        IsChain (perimeterKernel hq .infinite) (Nat.succPNat l)
          (fun k m => Nat.succPNat (A.perimInf m k)) U)
    (hlargest : ∀ {q c γ θ}, (hq : IsWeightClass q c γ θ) →
      ∀ (A : EdgePeelingAlgorithm), A.IsExhaustive → ∀ {l : ℕ}, 0 < l →
        IsChain (perimeterKernel hq .largest) (Nat.succPNat l)
          (fun k m => Nat.succPNat (A.perimLargest m k)) (boltzmannLaw q l))
    (hpointed : ∀ {q c γ θ}, (hq : IsWeightClass q c γ θ) →
      ∀ (A : EdgePeelingAlgorithm), A.IsExhaustive → ∀ {l : ℕ}, 0 < l →
        IsChain (perimeterKernel hq .pointed) (Nat.succPNat l)
          (fun k p => Nat.succPNat (A.perimPointed p k)) (pointedBoltzmannLaw q l)) :
    Proposition6_6 := by
  intro q c γ θ hq cL hL cp cm hp hm A hA Ω _ μ ξ ζ hξ Ωp _ μp ηp ζp hξp Ωm _ μm ηm ζm hξm
  have hθ : θ ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2) := ⟨hq.2.2.2.1, hq.2.2.2.2.1⟩
  obtain ⟨hσL, _⟩ := kappaThetaCell_data hθ hL
  obtain ⟨⟨hσp, hkp, _, _⟩, ⟨hσm, hkm, _, _⟩⟩ := kappaTheta_shifts_data hθ hL hp hm
  obtain ⟨hLevyP, hLevyL, hLevyM⟩ := perimeterJumpMeasure_eq_characteristics hq hL hp hm
  obtain ⟨hnegL, hnegm⟩ := largest_lower_Psi_neg hθ.1 hL hm
  have hprob := N12.weightClassNondegenerate_proof q c γ θ hq
  refine ⟨?_, ?_, ?_⟩
  · intro U hU
    exact tendstoInLaw_of_perimeterChain hq .infinite
      (fun l hl => (hU l hl).1) (fun l hl => hinf hq A hA hl (hU l hl))
      hξp hσp hkp hLevyP (perimeterDrift_infinite_eq hq hL hp)
      (fun _ => upper_driver_not_driftsToBot hq hL hp hξp) (fun hn => (hn rfl).elim)
  · exact tendstoInLaw_of_perimeterChain hq .largest
      (fun l hl => (hprob l hl).2.2.2.1) (fun _ => hlargest hq A hA)
      hξ hσL hL.1 hLevyL (perimeterDrift_largest_eq hq hL hp) (by intro h; cases h)
      (fun _ => driver_driftsToBot_of_Psi_neg hq .largest hσL hL.1 hLevyL
        (by linarith [hθ.1]) hnegL hξ)
  · exact tendstoInLaw_of_perimeterChain hq .pointed
      (fun l hl => (hprob l hl).2.2.2.2) (fun _ => hpointed hq A hA)
      hξm hσm hkm hLevyM (perimeterDrift_pointed_eq hq hL hp hm) (by intro h; cases h)
      (fun _ => driver_driftsToBot_of_Psi_neg hq .pointed hσm hkm hLevyM
        (by norm_num) hnegm hξm)

/-- The locally largest clause and all limit transfers are unconditional.
For the marked laws it suffices to check the infinite single-cylinder
estimate and the pointed prefix estimate. -/
theorem proposition6_6_of_marked_continuation_bounds
    (hinf : ∀ {q c γ θ}, IsWeightClass q c γ θ →
      ∀ (A : EdgePeelingAlgorithm), A.IsExhaustive → ∀ {l : ℕ} {μ : Measure BMap},
        0 < l → IsInfiniteBoltzmann q l μ →
        ∀ (a : InfiniteWatchIndex A l) (k y : ℕ) (u : BMap), u ∈ a.cylinder →
          InfiniteWatchAt A l k a.1 u →
          μ (a.goodCylinder ∩ {v | A.perimInf v (k + 1) = y}) ≤
            μ a.goodCylinder * perimeterAtom .infinite q γ (A.perimInf u k) y)
    (hpointed : ∀ {q c γ θ}, IsWeightClass q c γ θ →
      ∀ (A : EdgePeelingAlgorithm), A.IsExhaustive → ∀ {l : ℕ}, 0 < l →
        ∀ (k : ℕ) (x : ℕ → ℕ) (y : ℕ),
          pointedBoltzmannLaw q l {u | (∀ r ≤ k, A.perimPointed u r = x r) ∧
            A.perimPointed u (k + 1) = y} ≤
            pointedBoltzmannLaw q l {u | ∀ r ≤ k, A.perimPointed u r = x r} *
              perimeterAtom .pointed q γ (x k) y) :
    Proposition6_6 := by
  intro q c γ θ hq cL hL cp cm hp hm A hA Ω _ μ ξ ζ hξ Ωp _ μp ηp ζp hξp Ωm _ μm ηm ζm hξm
  have hθ : θ ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2) := ⟨hq.2.2.2.1, hq.2.2.2.2.1⟩
  obtain ⟨⟨hσp, hkp, _, _⟩, ⟨hσm, hkm, _, _⟩⟩ := kappaTheta_shifts_data hθ hL hp hm
  obtain ⟨hLevyP, _, hLevyM⟩ := perimeterJumpMeasure_eq_characteristics hq hL hp hm
  have hnegm := (largest_lower_Psi_neg hθ.1 hL hm).2
  refine ⟨?_, tendstoInLaw_perimLargest hq hL hp hm A hA hξ, ?_⟩
  · intro U hU
    exact tendstoInLaw_of_perimeterVersions hq .infinite
      (fun l hl => (hU l hl).1) (fun l hl =>
        exists_isChain_perimInf_of_cylinder_le hq A hA hl (hU l hl) (hinf hq A hA hl (hU l hl)))
      hξp hσp hkp hLevyP (perimeterDrift_infinite_eq hq hL hp)
      (fun _ => upper_driver_not_driftsToBot hq hL hp hξp) (fun hn => (hn rfl).elim)
  · have hprob := N12.weightClassNondegenerate_proof q c γ θ hq
    exact tendstoInLaw_of_perimeterChain hq .pointed
      (fun l hl => (hprob l hl).2.2.2.2) (fun _ hl =>
        isChain_perimPointed_of_prefix_le hq A hl (hpointed hq A hA hl))
      hξm hσm hkm hLevyM (perimeterDrift_pointed_eq hq hL hp hm) (by intro h; cases h)
      (fun _ => driver_driftsToBot_of_Psi_neg hq .pointed hσm hkm hLevyM
        (by norm_num) hnegm hξm)

end GrowthFragmentationMartingales.P66

namespace GrowthFragmentationMartingales

/-- Proposition 6.6 (prop:scalingll). -/
theorem proposition6_6_proof : Proposition6_6 :=
  P66.proposition6_6_of_marked_continuation_bounds
    (by
      intro q c γ θ hq A _ ℓ μ hℓ hμ
      exact P66.infinite_cylinder_step_le hq A hℓ hμ)
    (by
      intro q c γ θ hq A hA ℓ hℓ
      exact P66.perimPointed_prefix_le hq A hA hℓ)

end GrowthFragmentationMartingales
