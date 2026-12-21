/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.P52.Roots
public import GrowthFragmentationMartingales.Proofs.P52.Exponent
public import GrowthFragmentationMartingales.Proofs.P52.Boundary
public import GrowthFragmentationMartingales.Proofs.P52.WeightedBeta
public import GrowthFragmentationMartingales.Proofs.P52.HyperBeta
public import GrowthFragmentationMartingales.Proofs.P52.IndexOne
public import GrowthFragmentationMartingales.Proofs.P52.Symmetry
public import GrowthFragmentationMartingales.Proofs.P52.BetaOne
public import GrowthFragmentationMartingales.Proofs.P52.ProfileLimits
public import GrowthFragmentationMartingales.Proofs.P52.NegativeProfile
public import GrowthFragmentationMartingales.Proofs.P52.LogConvolution
public import GrowthFragmentationMartingales.Proofs.P52.ConvolutionMeasure
public import GrowthFragmentationMartingales.Proofs.P52.ConvolutionDensity
public import GrowthFragmentationMartingales.Proofs.P52.Branches
public import GrowthFragmentationMartingales.Proofs.P52.BranchBounds
public import GrowthFragmentationMartingales.Proofs.P52.BranchIntegrals
public import GrowthFragmentationMartingales.Proofs.P52.CompensatedIntegral
public import GrowthFragmentationMartingales.Proofs.P52.HyperLevy
public import GrowthFragmentationMartingales.Proofs.P52.HyperExponent
public import GrowthFragmentationMartingales.Proofs.P52.HyperClassification
public import GrowthFragmentationMartingales.Proofs.P52.StableReduction
public import GrowthFragmentationMartingales.Proofs.P52.StablePowerIntegral
public import GrowthFragmentationMartingales.Proofs.P52.StablePowerSubcritical
public import GrowthFragmentationMartingales.Proofs.P52.StablePowerIndexOne
public import GrowthFragmentationMartingales.Proofs.P52.StableOneCutoff
public import GrowthFragmentationMartingales.Proofs.P52.StableAtoms
public import GrowthFragmentationMartingales.Proofs.P52.StablePathLaw
public import GrowthFragmentationMartingales.Proofs.P52.StableSurvival
public import GrowthFragmentationMartingales.Proofs.P52.StableKernel
public import GrowthFragmentationMartingales.Proofs.P52.StableKernelRestart
public import GrowthFragmentationMartingales.Proofs.P52.StablePotential
public import GrowthFragmentationMartingales.Proofs.P52.KilledCharacteristics
public import GrowthFragmentationMartingales.Proofs.P52.OccupationLimit
public import GrowthFragmentationMartingales.Proofs.P52.StableOccupationBridge
public import GrowthFragmentationMartingales.Proofs.P52.ClockEsscherHorizon
public import GrowthFragmentationMartingales.Proofs.P52.ClockCutTransport
public import GrowthFragmentationMartingales.Proofs.P52.ClockChange
public import GrowthFragmentationMartingales.Proofs.P52.ClockEsscherDriver
public import GrowthFragmentationMartingales.Proofs.P52.StableClockChange
public import GrowthFragmentationMartingales.Proofs.P52.ClockCanonical
public import GrowthFragmentationMartingales.Proofs.P52.StableEndpoint
public import GrowthFragmentationMartingales.Proofs.P52.LiveHistoryRestart
public import GrowthFragmentationMartingales.Proofs.P52.LiveHistory
public import GrowthFragmentationMartingales.Proofs.P52.HTransform
public import GrowthFragmentationMartingales.Proofs.P52.StableAssembly
public import GrowthFragmentationMartingales.Proofs.P52.StableTriple
public import GrowthFragmentationMartingales.Proofs.P52.StableFeller
public import GrowthFragmentationMartingales.Proofs.P52.StableGridDynkin
public import GrowthFragmentationMartingales.Proofs.P52.StableGridLimit
public import GrowthFragmentationMartingales.Proofs.P52.StablePowerPassage
public import GrowthFragmentationMartingales.Proofs.P52.StablePowerTaylor
public import GrowthFragmentationMartingales.Proofs.P52.StableBalance
public import GrowthFragmentationMartingales.Proofs.P52.Killing
public import GrowthFragmentationMartingales.Proofs.P52.ProfileDerivative
public import GrowthFragmentationMartingales.Proofs.P52.DensitySymmetry

/-!
# Proof of Proposition 5.2 (prop:hyper)

The explicit cell of eq:PsiTheta gives `exists_admissible_kappaTheta_cell`, including
both Cramér roots. The upper and lower shifted exponents are `psi_upper_shift` and
`psi_lower_shift`.

For the hypergeometric classification, `hyperPhi_eq_convolution_transform` factors
the exponent through the bilateral Beta convolution. The two branch densities
are nonnegative and have integrable compensated moments. The estimates in
`branchProfile_bounds` justify both integrations by parts in
`integral_compensated_branch`. With the cutoff drift, `hyperCharacteristics_psi`
matches the input exponent, so `levy_eq_hyperLevy` identifies the Lévy measure.
The resulting ratio density and its two endpoint limits give
`hyper_classification`, including the shift, killing and zero-killing cumulant.

The remaining process obligations are stated by
`proposition5_2_iff_stable_identifications`. It transfers the positive conditioned
stable law from one explicit set of characteristics and transfers both spine
laws using exponent uniqueness. The stable jump power integrals reduce to a
common Gamma expression. The linear compensation for 1 < θ < 2 is evaluated by
`stablePowerIntegral_eq_gamma`, the subcritical case by
`stablePowerIntegralSubcritical_eq_gamma`, and the index-one case by
`stablePowerIntegralAtOne_eq_gamma`, including the index-one drift.
`integral_stable_power_positive_at_one` changes the positive branch to the unit cutoff.

The strict positivity event in `IsHTransform` agrees almost surely with the
positive-infimum event by `ae_stable_survives_iff`. The latter defines a jointly
measurable weighted transition `stableWeightedLaw`.
`lintegral_stable_restart` gives restart at a deterministic time and
`stableWeightedLaw_add` gives Chapman–Kolmogorov for the weighted transitions.
`integral_stable_survival_eq` carries the measurable weights back to the exact
finite-dimensional test of prop:hyper.

For the unweighted process, `stableKilledLaw_eq_liveLaw_of_stopped_power`
uses Lemma 3.4 (L1) on the negative-exponent interval. The hypotheses on the
stable rows are verified by `stableWeightedLaw_scale`, the subprobability
bound, the initial Dirac law and the restart relation. The terminal term in
the stopped balance disappears by `power_occupation_of_stopped_balance`.
The log-driver characteristics on the interior parameter range are constructed
in `stableLogCharacteristics` from the hypergeometric convolution on its
full strip.

The Esscher change at the inverse Lamperti clock is obtained from the live
deterministic-horizon laws in both directions. The grid approximation and
Fatou's lemma give the needed measure dominations without an optional-sampling
limit for an unbounded martingale. `map_stableLog_cellPast_tilt` gives the
resulting endpoint power ratio on the whole observed live history.

For the endpoint of prop:hyper, `stableEndpointCharacteristics_psi`
uses a one-sided compensated Beta integral. The restarted live kernels give
`map_stableKilledPast_eq_cellPast`, which identifies the full unweighted
live histories. Then `isHTransform_of_unweighted_rows` applies the clock change
and evaluates the integration formula of `IsHTransform`.
`proposition5_2_of_stopped_power` assembles both parts of prop:hyper from
`HasStableStoppedPowerBalance`, using the same unit time constant for both spines.

The stable generator problem reduces to a stopped power approximation.
`exists_stable_feller_generator_supercritical` identifies the smooth generator
above index one, including the spectrally negative endpoint.
`stable_grid_dynkin_lower_barrier` gives the exact stopped equation
on deterministic grids. `stable_grid_dynkin_lower_barrier_error` controls the
replacement of transition increments by the smooth generator sum.
`stable_continuous_dynkin` takes the continuous-time limit.
`stable_power_balance_of_generator_limit` uses bounded-time stable moment
estimates and removes the lower barrier. The compensated jump envelope in
`stablePowerTest_generator_limit` gives both the polynomial domination and
pointwise convergence for the normalized stable Lévy triple. The power symbol is
`stableDensity_power_generator_ne_one` away from index one and
`stableDensity_power_generator_one` at index one. Below index one the Fourier
symbol follows from integration by parts of the fully compensated index-`θ + 1`
kernel. At index one, dominated convergence from above recovers the Fourier
jump integral while the derivative of the sine factor gives the drift.
`stable_stopped_power` connects these computations to the actual stable process
and supplies the stopped balance required by prop:hyper.
-/

public section

namespace GrowthFragmentationMartingales

/-- Proposition 5.2 (prop:hyper). -/
theorem proposition5_2_proof : Proposition5_2 := by
  apply P52.proposition5_2_of_stopped_power
  intro γ h hγ hh Ω _ μ X hX
  exact P52.stable_stopped_power hγ ⟨hh.1, hh.2.trans_lt (by norm_num)⟩ hX

end GrowthFragmentationMartingales
