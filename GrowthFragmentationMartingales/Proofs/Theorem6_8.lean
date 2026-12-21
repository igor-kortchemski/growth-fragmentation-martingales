/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.T68W.DaughterPrefixEstimate
public import GrowthFragmentationMartingales.Proofs.T68W.DepthZeroLaw
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedBinaryReadout
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedSpineSeparation
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedLawReadout
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedSplitMatching
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedAddressPrefix
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedWatchReadout
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedMeshReadout
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedRestartRectangle
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedFullMesh
public import GrowthFragmentationMartingales.Proofs.T68W.PointedFullMesh
public import GrowthFragmentationMartingales.Proofs.T68W.InfiniteFullMesh
public import GrowthFragmentationMartingales.Proofs.T68W.InfiniteMapCarrier
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedRestartHeight
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedStoppedMesh
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedPostSplitWindow
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedSegments
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedPeelingSeeds
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedCalibratedRestart
public import GrowthFragmentationMartingales.Proofs.T68W.InfiniteRestartReadout
public import GrowthFragmentationMartingales.Proofs.T68W.PointedRestartReadout
public import GrowthFragmentationMartingales.Proofs.T68W.SettledTaggedRestart
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedCutoffExit
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedFreezeMatching
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedBirthCode
public import GrowthFragmentationMartingales.Proofs.T68W.CellTaggedFreeze
public import GrowthFragmentationMartingales.Proofs.T68W.CellTaggedFreezeAddress
public import GrowthFragmentationMartingales.Proofs.T68W.OrdinaryAfterTaggedFreeze
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedSwitchActivation
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedRows
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedCellSwitchLaw
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedBinaryObservation
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedPhysicalSwitch
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedPhysicalSwitchLaw
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedBinarySwitchLaw
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedLateSwitch
public import GrowthFragmentationMartingales.Proofs.T68W.MarkedContinuationCodes
public import GrowthFragmentationMartingales.Proofs.T68W.MarkedContinuationWindow
public import GrowthFragmentationMartingales.Proofs.T68W.MarkedSiblingLaw
public import GrowthFragmentationMartingales.Proofs.T68W.AbsorbedSiblingLaw
public import GrowthFragmentationMartingales.Proofs.T68W.MarkedSiblingSeed
public import GrowthFragmentationMartingales.Proofs.T68W.PointedMovingRows
public import GrowthFragmentationMartingales.Proofs.T68W.PointedCellSelection
public import GrowthFragmentationMartingales.Proofs.T68W.PointedCellPartition
public import GrowthFragmentationMartingales.Proofs.T68W.PointedCellCoupling
public import GrowthFragmentationMartingales.Proofs.T68W.PointedCellTests
public import GrowthFragmentationMartingales.Proofs.T68W.PointedCellTerminal
public import GrowthFragmentationMartingales.Proofs.T68W.PointedHandoff
public import GrowthFragmentationMartingales.Proofs.T68W.PointedHandoffGeometry
public import GrowthFragmentationMartingales.Proofs.T68W.PointedHandoffWindow
public import GrowthFragmentationMartingales.Proofs.T68W.PointedHandoffMatched
public import GrowthFragmentationMartingales.Proofs.T68W.PointedHandoffLimits
public import GrowthFragmentationMartingales.Proofs.T68W.PointedInactiveRows
public import GrowthFragmentationMartingales.Proofs.T68W.PointedDepthZeroRows
public import GrowthFragmentationMartingales.Proofs.T68W.PointedDepthZeroMatches
public import GrowthFragmentationMartingales.Proofs.T68W.PointedDepthZeroWeak
public import GrowthFragmentationMartingales.Proofs.T68W.PointedSuccessorRows
public import GrowthFragmentationMartingales.Proofs.T68W.PointedParentCoupling
public import GrowthFragmentationMartingales.Proofs.T68W.PointedHandoffClock
public import GrowthFragmentationMartingales.Proofs.T68W.PointedHandoffJoin
public import GrowthFragmentationMartingales.Proofs.T68W.CellHandoffSwitch
public import GrowthFragmentationMartingales.Proofs.T68W.PointedSiblingObservation
public import GrowthFragmentationMartingales.Proofs.T68W.StoppedWatchMeasurable
public import GrowthFragmentationMartingales.Proofs.T68W.DaughterScaling
public import GrowthFragmentationMartingales.Proofs.T68W.InfiniteDaughterKernel
public import GrowthFragmentationMartingales.Proofs.T68W.DaughterBirthBound
public import GrowthFragmentationMartingales.Proofs.T68W.DaughterBudget
public import GrowthFragmentationMartingales.Proofs.T68W.DaughterShortTime
public import GrowthFragmentationMartingales.Proofs.T68W.DaughterStop
public import GrowthFragmentationMartingales.Proofs.T68W.DaughterTransition
public import GrowthFragmentationMartingales.Proofs.T68W.MarkedDaughterStop
public import GrowthFragmentationMartingales.Proofs.T68W.FrozenDiscard
public import GrowthFragmentationMartingales.Proofs.T68.Series
public import GrowthFragmentationMartingales.Proofs.T68.LayerCycles
public import GrowthFragmentationMartingales.Proofs.T68.LayerAlgorithm
public import GrowthFragmentationMartingales.Proofs.T68.FiniteHistory
public import GrowthFragmentationMartingales.Proofs.T68.InfiniteLayers
public import GrowthFragmentationMartingales.Proofs.T68.TurnGeometry
public import GrowthFragmentationMartingales.Proofs.T68.TurnSelection
public import GrowthFragmentationMartingales.Proofs.T68.LayerTurn
public import GrowthFragmentationMartingales.Proofs.T68.PeelingCylinder
public import GrowthFragmentationMartingales.Proofs.T68.PeelingRatios
public import GrowthFragmentationMartingales.Proofs.T68.OrientedPath
public import GrowthFragmentationMartingales.Proofs.T68.ReferencePrefix
public import GrowthFragmentationMartingales.Proofs.T68.PointedCylinder
public import GrowthFragmentationMartingales.Proofs.T68.InfiniteCylinder
public import GrowthFragmentationMartingales.Proofs.T68.MarkedPathMass
public import GrowthFragmentationMartingales.Proofs.T68.OrientedHistoryMass
public import GrowthFragmentationMartingales.Proofs.T68.PeelHistoryIso
public import GrowthFragmentationMartingales.Proofs.T68.SlotFilling
public import GrowthFragmentationMartingales.Proofs.T68.DiskReroot
public import GrowthFragmentationMartingales.Proofs.T68.DiskGraft
public import GrowthFragmentationMartingales.Proofs.T68.RealizeLetter
public import GrowthFragmentationMartingales.Proofs.T68.DistinguishedTurn
public import GrowthFragmentationMartingales.Proofs.T68.TurnClockGeometry
public import GrowthFragmentationMartingales.Proofs.T68.WatchedFrontier
public import GrowthFragmentationMartingales.Proofs.T68.WatchedExactMass
public import GrowthFragmentationMartingales.Proofs.T68.GlobalTurn
public import GrowthFragmentationMartingales.Proofs.T68.ClockCoupling
public import GrowthFragmentationMartingales.Proofs.T68.AbsorptionTail
public import GrowthFragmentationMartingales.Proofs.T68.TurnBudget
public import GrowthFragmentationMartingales.Proofs.T68.PopulationFinite
public import GrowthFragmentationMartingales.Proofs.T68.RankedCutoff
public import GrowthFragmentationMartingales.Proofs.T68.GlobalTurnTransfer
public import GrowthFragmentationMartingales.Proofs.T68.RestartLaw
public import GrowthFragmentationMartingales.Proofs.T68.OrdinaryRestartTurn
public import GrowthFragmentationMartingales.Proofs.T68.CutTurn
public import GrowthFragmentationMartingales.Proofs.T68.StoppedHistory
public import GrowthFragmentationMartingales.Proofs.T68.MarkedCut
public import GrowthFragmentationMartingales.Proofs.T68.UnlocalizedTurn
public import GrowthFragmentationMartingales.Proofs.T68.DiscreteTail
public import GrowthFragmentationMartingales.Proofs.T68.SmallPieces
public import GrowthFragmentationMartingales.Proofs.T68.LayerWatchMesh
public import GrowthFragmentationMartingales.Proofs.T68.OrdinaryClockErrors
public import GrowthFragmentationMartingales.Proofs.T68.InfiniteMeshTurn
public import GrowthFragmentationMartingales.Proofs.T68.PointedMeshTurn
public import GrowthFragmentationMartingales.Proofs.T68.DiscreteAbsorption
public import GrowthFragmentationMartingales.Proofs.T68.LayerIntegral
public import GrowthFragmentationMartingales.Proofs.T68.ClockSubsequence
public import GrowthFragmentationMartingales.Proofs.T68.OrdinaryReciprocalClock
public import GrowthFragmentationMartingales.Proofs.T68.OrdinaryClockCoupling
public import GrowthFragmentationMartingales.Proofs.T68.OrdinaryHeightLimit
public import GrowthFragmentationMartingales.Proofs.T68.OrdinaryInputCoupling
public import GrowthFragmentationMartingales.Proofs.T68.DriverAbsorption
public import GrowthFragmentationMartingales.Proofs.T68.OrdinaryCycleHeight
public import GrowthFragmentationMartingales.Proofs.T68.CanonicalCycleHeight
public import GrowthFragmentationMartingales.Proofs.T68.UpperFrontier
public import GrowthFragmentationMartingales.Proofs.T68.CutoffRestart
public import GrowthFragmentationMartingales.Proofs.T68.FrozenDescendants
public import GrowthFragmentationMartingales.Proofs.T68.FiniteRankedLimit
public import GrowthFragmentationMartingales.Proofs.T68.RankedConvergence
public import GrowthFragmentationMartingales.Proofs.T68.MeshDefect
public import GrowthFragmentationMartingales.Proofs.T68.WatchedReciprocalClock
public import GrowthFragmentationMartingales.Proofs.T68.MarkedClockCoupling
public import GrowthFragmentationMartingales.Proofs.T68.MarkedInverse
public import GrowthFragmentationMartingales.Proofs.T68.WatchHeightLimit
public import GrowthFragmentationMartingales.Proofs.T68.WatchDataCoupling
public import GrowthFragmentationMartingales.Proofs.T68.UpperDriverLifetime
public import GrowthFragmentationMartingales.Proofs.T68.PointedInputCoupling
public import GrowthFragmentationMartingales.Proofs.T68.PointedAbsorption
public import GrowthFragmentationMartingales.Proofs.T68.PointedHeightLimit
public import GrowthFragmentationMartingales.Proofs.T68.PointedCycleHeight
public import GrowthFragmentationMartingales.Proofs.T68.InfiniteWatchMeasurable
public import GrowthFragmentationMartingales.Proofs.T68.InfiniteHeightLimit
public import GrowthFragmentationMartingales.Proofs.T68.InfiniteCycleHeight
public import GrowthFragmentationMartingales.Proofs.T68.MarkedLimitLaw
public import GrowthFragmentationMartingales.Proofs.T68.TiltedCycleHeight
public import GrowthFragmentationMartingales.Proofs.T68.MarkedGlobalHistory
public import GrowthFragmentationMartingales.Proofs.T68.PointedCylinderTail
public import GrowthFragmentationMartingales.Proofs.T68.DualFinite
public import GrowthFragmentationMartingales.Proofs.T68.DiskIntegral
public import GrowthFragmentationMartingales.Proofs.T68.DiskKernel
public import GrowthFragmentationMartingales.Proofs.T68.UnitInverse
public import GrowthFragmentationMartingales.Proofs.T68.DiskEvaluation
public import GrowthFragmentationMartingales.Proofs.T68.EndpointDensity
public import GrowthFragmentationMartingales.Proofs.T68.WalkMoments
public import GrowthFragmentationMartingales.Proofs.T68.ReferenceLaw
public import GrowthFragmentationMartingales.Proofs.T68.OrdinaryEndpoint
public import GrowthFragmentationMartingales.Proofs.T68.Partition
public import GrowthFragmentationMartingales.Proofs.T68.Reference
public import GrowthFragmentationMartingales.Proofs.T68.Transfer
public import GrowthFragmentationMartingales.Proofs.T68.PathTransfer
public import GrowthFragmentationMartingales.Proofs.T68.PrefixTurn
public import GrowthFragmentationMartingales.Proofs.T68.HeightClock
public import GrowthFragmentationMartingales.Proofs.T68.AccumulatedClock
public import GrowthFragmentationMartingales.Proofs.T68Pointed

/-!
# Foundations for Theorem 6.8 (`thm:GF`)

1. `aqSeries_lt_top (hq : IsWeightClass q c γ θ) (hθ : 1 < θ) :
   aqSeries q γ < ⊤`. Compare the defining series with the power series of exponent `-θ`.
2. `LayerReachable.faces_eq` gives `e.faces = {f | faceHeight m f ≤ r}` at a settled
   layer, and `LayerReachable.cycles_eq` identifies the cycle orbits on finite maps.
   `exists_finite_explore_same` represents each finite history of a map with finite
   approximants by a finite history up to `Same`. The isomorphism-invariant
   `layerAlgorithm` prefers a clockwise rise at the minimum height.
   `ae_layerAlgorithm_attains_dualBall` gives settled states realizing every dual
   ball under the infinite Boltzmann law.
3. `layerAlgorithm_selected_turnArc` gives `TurnArc low (after d c)` at the
   actual selected side. The discovery and gluing consumption lemmas give the
   one-step minimum of the daughter length and the nonnegative remaining count.
   `stepLaw_normalized_centered` derives the centered integrable reference law.
   `tendstoInMeasure_referenceTurn_of_weightClass` gives the reference limit
   `2 / aq q γ`.
4. `orientedPrefix_fibre_iff_watched` identifies the observed prefix event in
   terms of actual watched peels. `reference_prefix_mass` computes the
   corresponding reference mass. On the relative window the retained daughter
   is strictly larger, and the focused layer rule leaves every side hole alone.
5. The ordinary cylinder factors telescope in `cylinderMass_of_realized_letters`.
   `measure_infiniteMarkedCylinder` sums over all side fillings, and
   `pointedVisibleCylinder` reads the mark from the actual filling vertex set.
   The marked endpoint lemmas substitute `hUp` or `hDown` for the ordinary
   weight. `exists_realized_word` produces a finite representative of each
   admissible word. `geometricWordEvent_eq_cylinder` identifies the focused
   geometric event with its history cylinder, and
   `measure_markedGeometricWordEvent` gives the two marked masses at a
   terminal slot. `geometricWordEvent_watched_of_terminal` follows the mark
   through the earlier splits and identifies the consecutive watched times.
   `watched_iff_marked_geometric` gives the converse and
   `measure_watched_prefix` computes the singleton masses.
   `tendsto_distinguished_prefix_turn` transfers the prefix clock to the
   infinite and pointed laws of the focused exploration. The whole prefix
   stays in a shrinking perimeter window with high probability.
   `global_watched_prefix_eq_of_focused` compares the watched words using
   explored geodesics on the active cycle.
6. `WatchedPeel.layer_remaining_update` gives the local remaining-side
   update for the global layer rule. `global_turn_eq_prefix_first_zero` gives
   the complete turn time on a localized watched prefix, and
   `tendsto_global_rootTurn` proves its estimate for both marked laws, and
   `tendsto_ordinary_global_rootTurn` gives the same estimate for the largest
   choice under `boltzmannLaw q p`. A successful localized turn ends at a
   uniform boundary of height `r + 1` by `global_turn_terminal_uniform`.
   The three restart identities factor the joint mass of a fixed history
   and a test of one filling into the old mass and the filling-law mass.
   `cut_height_shift` relates the relative heights in a uniform-height cut
   to the ambient heights. `cut_watched_prefix_replay` identifies the
   localized prefix through the inclusion of the cut into the ambient map.
   `cut_ordinary_turn_restart` applies this comparison at any ordinary
   watched layer start. `measure_ordinary_restart_cut` gives the law of the
   canonical cut on each fixed history.
   `accumulated_turn_clock_error` bounds the difference from the reciprocal
   integral by complete-turn errors, within-turn variation and the residual
   interval. `tendsto_average_turn_error` controls sums of bounded turn errors.
   `calibratedHeight_eq_integral` identifies the reciprocal-perimeter
   integral and `inverseClockPath_calibratedHeight` gives its inverse.
   `tendstoInLaw_cycleHeight_of_reciprocalClock` uses explicit peeling-time
   scaling, an accumulated reciprocal-clock approximation, and tail bounds.
   The continuous tails follow from driver drift and lifetime.
   The stopped-history cover gives `exists_measure_ordinary_mesh_turn_error_le`
   and `exists_measure_infinite_mesh_turn_error_le` for the actual watches.
   `cut_marked_turn_restart_and_window` transports both first-zero time
   and the whole perimeter window across a marked cut.
   `tendsto_average_ordinary_mesh_turn_error` controls the ordinary sum of
   normalized errors above a fixed macroscopic entrance size.
   `measureReal_pointed_lowThenHigh_le` and
   `exists_measureReal_boltzmann_largest_lowThenHigh_le` bound every
   post-entrance high excursion of the absorbed perimeter chains.
7. `exists_pointed_localized_turn_test` reads the terminal marked slot
   and transports the whole turn test across pointed isomorphisms.
   `exists_measure_pointed_mesh_turn_error_le` applies the stopped restart.
   `tendsto_average_pointed_mesh_defect` and
   `tendsto_average_infinite_mesh_defect` use measurable envelopes and
   bound all partial sums of duration and window errors on a layer budget.
   The compact-band estimates apply these sums to the reciprocal clock.
8. `sampledPath_layerWatchHeight` represents the actual height mesh by
   inverse sampling. `exists_subseq_largest_smallAfterEntrance` gives
   the ordinary discrete absorption condition.
   `tendstoInLaw_ordinary_layerPath_of_proposition6_6_driver` combines
   Proposition 6.6, the reciprocal clock and the absorption tail for
   the ordinary locally largest branch.
   `tendstoInLaw_ordinary_rootCellAt_of_proposition6_6` writes this limit
   as the root coordinate of the population in Theorem 6.8.
9. `aemeasurable_infinite_layerWatchHeight` reads the infinite clock
   from countably many marked histories. `exists_watchData_input_coupling`
   keeps this clock and the full peeling path on a Skorokhod coupling.
   `j1Tendsto_inverseSampling_unbounded` uses compact live intervals for
   the infinite clock. `exists_pointed_input_coupling` retains actual
   pointed maps. `measure_infiniteMarkedCylinder_eq_pointed_mul` gives
   the perimeter ratio at each paired cylinder, and
   `measure_pointed_lowThenHigh_le` gives the all-time absorption bound
   by comparing the first low and first high-return cylinders.
   `tendstoInLaw_infinite_taggedPath_of_proposition6_6` and
   `tendstoInLaw_pointed_taggedPath_of_proposition6_6` state the two
   height-time limits against the tilted tagged masses.
10. `dist_rankFamily_rpow_le_of_le` bounds the ranked cutoff error by the
   removed power mass. `exists_measure_ordinary_rankedDualBall_cutoff_error_le`
   controls current-size deletion uniformly in radius on ordinary maps.
   `measure_ordinary_cutoff_restart_fillings` gives the joint filling
   rectangle at the cutoff halt. `exists_measure_ordinary_frozen_descendantPower_le`
   bounds the largest descendant power over individual frozen fillings.
   `tendstoInLaw_rankFamily_of_cutoffs` reduces the ranked limit to joint
   finite-family convergence and uniform power tails.
   `ae_kappaTheta_popSum_finite_three_laws` supplies simultaneous all-time
   summability under the ordinary law and both tilts.
11. `exists_subseq_ordinary_fullMesh` keeps the clock and absorption bounds
   on the ordinary peeling coupling. The full mesh determines the stopping
   tests in `exists_subseq_ordinary_depthZero_of_proposition6_6`, and
   `exists_subseq_ordinary_cellBinary_root_of_proposition6_6` identifies
   the stopped limit with the cell-system coordinate. The stopped law
   holds for all cutoffs in `(0, 1)` outside a countable set.
12. The two `ae_*Tilted_spine_label_bit` theorems identify the continuous
   tagged bit by comparing the post-split mass and the relinquished mass.
   `TaggedSplitReadoutAt` uses that same comparison on the aligned
   infinite or pointed peeling mesh. The finite history at the tagged
   birth slot carries the address in the two tagged prefix laws.
13. The ordinary and tagged fillings factor jointly at a marked
   daughter stop. Rooted ball codes retain actual infinite maps on the
   peeling coupling. The tagged full-mesh couplings keep the exact map
   laws, calibrated clocks and the stopped paths. The positive-perimeter
   seeds give peeling limits along every growing perimeter sequence.
   The marked stopping height is the activation of the birth split.
   Translated clocks and matched intervals give joint convergence of
   successive tagged segments on the same watch.
14. The cut replay with finite approximants identifies labeled heights,
   retained births and the distinguished tag through the interleaved
   frontier. The two conditional readout laws factor the selected
   descendants at a stopped history. The calibrated restart seeds
   represent the compact-band clock errors jointly with the full
   peeling paths, for perimeter sequences chosen after coupling.
-/
