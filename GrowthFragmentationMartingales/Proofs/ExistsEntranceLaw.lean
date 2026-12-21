/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.Entrance.Clock
public import GrowthFragmentationMartingales.Proofs.Entrance.Shift
public import GrowthFragmentationMartingales.Proofs.Entrance.RenewalStep
public import GrowthFragmentationMartingales.Proofs.Entrance.MarkedRestart
public import GrowthFragmentationMartingales.Proofs.Entrance.MarkedDuration
public import GrowthFragmentationMartingales.Proofs.Entrance.OvershootKernel
public import GrowthFragmentationMartingales.Proofs.Entrance.OvershootIntervals
public import GrowthFragmentationMartingales.Proofs.Entrance.DirectRiemann
public import GrowthFragmentationMartingales.Proofs.Entrance.OvershootWeak
public import GrowthFragmentationMartingales.Proofs.Entrance.UniformClock
public import GrowthFragmentationMartingales.Proofs.Entrance.CycleConcatenation
public import GrowthFragmentationMartingales.Proofs.Entrance.BackwardClock
public import GrowthFragmentationMartingales.Proofs.Entrance.EquilibriumPath
public import GrowthFragmentationMartingales.Proofs.Entrance.ObservationShift
public import GrowthFragmentationMartingales.Proofs.Entrance.WindowRenewal
public import GrowthFragmentationMartingales.Proofs.Entrance.CycleWindows
public import GrowthFragmentationMartingales.Proofs.Entrance.CycleCuts
public import GrowthFragmentationMartingales.Proofs.Entrance.WindowOccupation
public import GrowthFragmentationMartingales.Proofs.Entrance.TriggerStream
public import GrowthFragmentationMartingales.Proofs.Entrance.SelectedWindow
public import GrowthFragmentationMartingales.Proofs.Entrance.SelectedClock
public import GrowthFragmentationMartingales.Proofs.Entrance.SelectedLimit
public import GrowthFragmentationMartingales.Proofs.Entrance.RawWindow
public import GrowthFragmentationMartingales.Proofs.Entrance.FiniteWindow
public import GrowthFragmentationMartingales.Proofs.Entrance.CanonicalWindow
public import GrowthFragmentationMartingales.Proofs.Entrance.WindowObservations
public import GrowthFragmentationMartingales.Proofs.Entrance.WindowOscillation
public import GrowthFragmentationMartingales.Proofs.Entrance.WindowContinuity
public import GrowthFragmentationMartingales.Proofs.Entrance.WindowComparison
public import GrowthFragmentationMartingales.Proofs.Entrance.WindowEligibility
public import GrowthFragmentationMartingales.Proofs.Entrance.Expectation
public import GrowthFragmentationMartingales.Proofs.ExistsCellDriving
public import GrowthFragmentationMartingales.Proofs.Entrance.WindowLimit

/-!
# Entrance law of the spine from zero

Proof plan for `existsEntranceLaw_proof : ExistsEntranceLaw`. The construction uses the
strict upper passage times `N17.upperPassage`.

1. **Marked renewal steps.** Each cycle stops the centered driver at first passage of an
   independent exponential trigger. `map_passageMark_future` factors the full stopped mark
   and residual driver law. `measurePreserving_splitDriverCycles` iterates the factorization
   for any fixed number of cycles. `integrable_marked_duration` and `integrable_renewalStepLaw`
   provide the moment bounds. `renewalStepLaw_properties` gives the positivity and
   non-lattice hypotheses of the height law.

2. **Overshoot tails.** `overshootLevels_eq_iUnion_intervals` decomposes each positive-excess
   event into finitely many level intervals. This gives one-sided limits of the averaged
   tail kernel. Its decreasing integrable height-tail envelope dominates the mesh
   approximations, yielding `directlyRiemannIntegrable_overshootTailKernel`.
   `driverOvershootTail_renewalEquation` conditions on the first marked cycle. Iterating
   that equation and bounding its remainder geometrically gives
   `driverOvershootTail_eq_renewalConvolution`. The public key renewal theorem then gives
   `tendsto_driverOvershootTail` for every positive excess threshold.

3. **Clock control.** For `β = -α > 0`, `lintegral_passageLayer_duration_le` bounds the
   expected extra driver time in any unit log-height layer by the mean passage time
   of level one. The normalized clock discounts consecutive layers geometrically,
   giving `exists_uniform_lampertiPassage_bound`, the bound `C * b ^ β` at size `b`
   uniformly over positive starting sizes.

4. **Equilibrium realization.** `equilibriumCycleLaw_isProbability` normalizes the
   length-biased cycle with a uniform level within it. `equilibriumOvershootLaw_tail`
   identifies its overshoot marginal and `tendsto_overshoot_probabilityMeasure` proves
   weak convergence of the driver overshoot law to that marginal.
   `exists_equilibrium_concatenation` constructs a measurable càdlàg candidate
   from the sampled central cycle and independent backward cycles. The backward
   height sums diverge and the discounted Lamperti clock is summable, so its
   cuts accumulate at zero and the size tends to zero there.

5. **Marked window limit.** `map_cycleTupleHeight` computes the law of the discarded
   prefix height. `tsum_cycleWindow_eq_renewalOccupation` identifies the sum over prefix
   lengths with a renewal convolution. For a test with one-sided age limits,
   `tendsto_cycleWindow_equilibriumCycleLaw` gives the equilibrium expectation.
   `oneSided_dilated_observations` supplies the regularity of tests on a càdlàg
   window under the Lamperti space and time rescaling.

6. **Selected window and discarded clock.** `measurePreserving_splitDriverStreamPrefix`
   keeps all prefixes on a single trigger stream. `lintegral_selectedStreamWindowReward`
   identifies the expectation at its crossing index with the marked renewal occupation.
   `tendsto_selectedStreamWindowReward_equilibrium` gives the equilibrium expectation
   for tests of the retained marks, central driver, and age. The height-tail occupation
   identity bounds a high start of the selected window by a lower tail of a sum of
   retained heights. The geometric bound on that tail and the uniform physical passage
   bound give `eventually_small_selectedStreamWindow_clock`.

7. **Finite windows and continuity.** `finiteWindow_splitDriverStreamPrefix` evaluates
   the restarted cell from its chronological stopped marks. `finiteWindow_backwardTruncation`
   identifies the same evaluator with the candidate's retained tail, and
   `measurePreserving_backwardWindowMarks` identifies the product law of its marks.
   `tendsto_agedFiniteWindow_observations` and `tendsto_agedFiniteWindow_oscillation`
   give the corresponding selected-window limits. The absolute backward windows
   have no fixed jumps at positive times by age dilation, giving
   `ae_continuousAt_equilibrium_concatenation`.

8. **Finite-dimensional convergence.** After discarding an initial clock `τ`, the
   original observation at `t` equals the retained observation at `t - τ`.
   When `τ ≤ δ ≤ t`, `min_abs_sub_original_agedFiniteWindow_le` bounds its
   difference from the retained observation at `t` by the oscillation on
   `[t - δ, t]`. `tendsto_positive_lipschitz_observations` combines this bound
   with the selected-window limit and the probabilities of an ineligible window
   or excessive discarded clock. `tendsto_entrance_observations` includes the
   time-zero coordinates using the initial masses and passes to bounded
   continuous tests. `isEntranceLaw_of_one_driver` transfers the limit to every
   driver.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology

namespace GrowthFragmentationMartingales

/-- The admissible non-lattice spine with negative index has an entrance
law at zero. -/
theorem existsEntranceLaw_proof : ExistsEntranceLaw := by
  intro c c' ω α hc hα hlat hs
  obtain ⟨Ω, mΩ, μ, y, ζ, hy⟩ := exists_driver c'
  let _ := mΩ
  have hn := hlat c' hs Ω μ y ζ hy
  let β := -α
  have hβ : 0 < β := neg_pos.mpr hα
  have he : α = -β := (neg_neg α).symm
  obtain ⟨B, hB, hB₁, Z, hmZ, hcad, htail⟩ :=
    N17.exists_equilibrium_concatenation hc hs hy hn hβ
  let ρ := (N17.equilibriumAssemblyLaw μ y).comap (Subtype.val : B → _)
  have hρ : IsProbabilityMeasure ρ := by
    constructor
    calc
      ρ univ = (ρ.map (Subtype.val : B → _)) univ := by
        rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ]
      _ = 1 := by
        rw [map_comap_subtype_coe hB, Measure.restrict_apply_univ]
        exact hB₁
  refine ⟨B, inferInstance, ρ, Z, ?_⟩
  rw [he]
  refine N17.isEntranceLaw_of_one_driver hy (N17.shift_positive_mean hc hs).1 hρ hmZ
    (ae_of_all _ fun w => (hcad w).1) ?_
  intro j s g hg hgB
  exact N17.tendsto_entrance_observations hc hs hy hn hβ hB hB₁ hmZ
    (fun w => (hcad w).1) htail (fun w => (hcad w).2) j s g hg hgB

end GrowthFragmentationMartingales
