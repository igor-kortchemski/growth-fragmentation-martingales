/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.Approximation
public import GrowthFragmentationMartingales.Proofs.T68R.BirthClock
public import GrowthFragmentationMartingales.Proofs.T68R.JumpMatching
public import GrowthFragmentationMartingales.Proofs.T68R.FrozenMass
public import GrowthFragmentationMartingales.Proofs.T68R.CellMass
public import GrowthFragmentationMartingales.Proofs.T68R.CellPaths
public import GrowthFragmentationMartingales.Proofs.T68R.CellCutoff
public import GrowthFragmentationMartingales.Proofs.T68R.TiltedCutoff
public import GrowthFragmentationMartingales.Proofs.T68R.GenerationPaths
public import GrowthFragmentationMartingales.Proofs.T68R.JointCutoff
public import GrowthFragmentationMartingales.Proofs.T68R.PointedTransfer
public import GrowthFragmentationMartingales.Proofs.T68R.MarkedHeight
public import GrowthFragmentationMartingales.Proofs.T68R.DensityTransfer
public import GrowthFragmentationMartingales.Proofs.T68R.RestartProduct
public import GrowthFragmentationMartingales.Proofs.T68R.RestartIdentification
public import GrowthFragmentationMartingales.Proofs.T68R.CoupledRestartStep
public import GrowthFragmentationMartingales.Proofs.T68R.RestartDepthInduction
public import GrowthFragmentationMartingales.Proofs.T68R.RestartCylinders
public import GrowthFragmentationMartingales.Proofs.T68R.SelectedRestartRows
public import GrowthFragmentationMartingales.Proofs.T68R.RetainedSplitStop
public import GrowthFragmentationMartingales.Proofs.T68R.RetainedBranchReplay
public import GrowthFragmentationMartingales.Proofs.T68R.CutFrontierReplay
public import GrowthFragmentationMartingales.Proofs.T68R.CutHeightReadout
public import GrowthFragmentationMartingales.Proofs.T68R.CutReadoutLaw
public import GrowthFragmentationMartingales.Proofs.T68R.CutBirthReadout
public import GrowthFragmentationMartingales.Proofs.T68R.CutRestartRow
public import GrowthFragmentationMartingales.Proofs.T68R.CutDaughterPrefix
public import GrowthFragmentationMartingales.Proofs.T68R.PointedCutReadout
public import GrowthFragmentationMartingales.Proofs.T68R.InfiniteCutReadout
public import GrowthFragmentationMartingales.Proofs.T68R.RetainedPrefixError
public import GrowthFragmentationMartingales.Proofs.T68R.OrdinaryRestartSeed
public import GrowthFragmentationMartingales.Proofs.T68R.RestartBirth
public import GrowthFragmentationMartingales.Proofs.T68R.RestartDelay
public import GrowthFragmentationMartingales.Proofs.T68R.RestartHeights
public import GrowthFragmentationMartingales.Proofs.T68R.GlobalBirth
public import GrowthFragmentationMartingales.Proofs.T68R.PartialDaughterTurn
public import GrowthFragmentationMartingales.Proofs.T68R.NestedRestart
public import GrowthFragmentationMartingales.Proofs.T68R.RestartTree
public import GrowthFragmentationMartingales.Proofs.T68R.MarkedRestartTree
public import GrowthFragmentationMartingales.Proofs.T68R.FrozenLabels
public import GrowthFragmentationMartingales.Proofs.T68R.AncestryHistory
public import GrowthFragmentationMartingales.Proofs.T68R.RetainedLabels
public import GrowthFragmentationMartingales.Proofs.T68R.DepthApproximation
public import GrowthFragmentationMartingales.Proofs.T68R.CellDepth
public import GrowthFragmentationMartingales.Proofs.T68R.BirthAddresses
public import GrowthFragmentationMartingales.Proofs.T68R.BinaryPath
public import GrowthFragmentationMartingales.Proofs.T68R.CellReadoutMeasurable
public import GrowthFragmentationMartingales.Proofs.T68R.RetainedCellRestart
public import GrowthFragmentationMartingales.Proofs.T68R.RestartScaling
public import GrowthFragmentationMartingales.Proofs.T68R.BirthWordStability
public import GrowthFragmentationMartingales.Proofs.T68R.MotherSplitRestart
public import GrowthFragmentationMartingales.Proofs.T68R.OrdinaryDepthZero
public import GrowthFragmentationMartingales.Proofs.T68R.CanonicalDepth
public import GrowthFragmentationMartingales.Proofs.T68R.CutoffMatching
public import GrowthFragmentationMartingales.Proofs.T68R.GoodCutoffs
public import GrowthFragmentationMartingales.Proofs.T68R.FreezeTime
public import GrowthFragmentationMartingales.Proofs.T68R.CellStop
public import GrowthFragmentationMartingales.Proofs.T68R.SampledStop
public import GrowthFragmentationMartingales.Proofs.T68R.SplitActivation
public import GrowthFragmentationMartingales.Proofs.T68R.BranchActivation
public import GrowthFragmentationMartingales.Proofs.T68R.MapStop
public import GrowthFragmentationMartingales.Proofs.T68R.FirstSplitReadout
public import GrowthFragmentationMartingales.Proofs.T68R.CutoffSequence
public import GrowthFragmentationMartingales.Proofs.T68R.BirthOrder
public import GrowthFragmentationMartingales.Proofs.T68R.BirthThresholds
public import GrowthFragmentationMartingales.Proofs.T68R.DepthMartingale
public import GrowthFragmentationMartingales.Proofs.T68R.MapDepth
public import GrowthFragmentationMartingales.Proofs.T68R.MapDepthTransfer
public import GrowthFragmentationMartingales.Proofs.T68R.Resume
public import GrowthFragmentationMartingales.Proofs.T68R.SettledLayer
public import GrowthFragmentationMartingales.Proofs.T68R.StoppedFrontier
public import GrowthFragmentationMartingales.Proofs.T68R.HeightHistory
public import GrowthFragmentationMartingales.Proofs.T68R.HeightDensity
public import GrowthFragmentationMartingales.Proofs.T68R.HeightCalibration
public import GrowthFragmentationMartingales.Proofs.T68R.InfiniteTransfer
public import GrowthFragmentationMartingales.Proofs.T68R.LocalLayers
public import GrowthFragmentationMartingales.Proofs.T68R.ResumeLevel
public import GrowthFragmentationMartingales.Proofs.T68R.ResumeComparison
public import GrowthFragmentationMartingales.Proofs.T68R.LostPower
public import GrowthFragmentationMartingales.Proofs.T68R.PopulationLimit
public import GrowthFragmentationMartingales.Proofs.T68R.Assembly
public import GrowthFragmentationMartingales.Proofs.T68R.CellBinaryLimit
public import GrowthFragmentationMartingales.Proofs.T68R.RandomRestartClock
public import GrowthFragmentationMartingales.Proofs.T68R.PhysicalJumpSeparation
public import GrowthFragmentationMartingales.Proofs.T68R.FreezeSeparation
public import GrowthFragmentationMartingales.Proofs.T68R.FreezeCompensation
public import GrowthFragmentationMartingales.Proofs.T68R.SubsequenceRestartRow
public import GrowthFragmentationMartingales.Proofs.T68R.ConditionalJumpSeparation
public import GrowthFragmentationMartingales.Proofs.T68R.ReadoutJumpCover
public import GrowthFragmentationMartingales.Proofs.T68R.RestartCandidateDates
public import GrowthFragmentationMartingales.Proofs.T68R.SelectedSplitDates
public import GrowthFragmentationMartingales.Proofs.T68R.ActiveRestartReadout
public import GrowthFragmentationMartingales.Proofs.T68R.SiblingAmbientLaw
public import GrowthFragmentationMartingales.Proofs.T68R.RawRestartRegular
public import GrowthFragmentationMartingales.Proofs.T68R.ContinuationScaling

public import GrowthFragmentationMartingales.Proofs.T68R.OrdinarySplitSuccessor
public import GrowthFragmentationMartingales.Proofs.T68R.RandomCutoffCoupling
public import GrowthFragmentationMartingales.Proofs.T68R.ConditionalJoin
public import GrowthFragmentationMartingales.Proofs.T68R.JoinedRestartPaths
public import GrowthFragmentationMartingales.Proofs.T68R.ConditionalMapJoin
public import GrowthFragmentationMartingales.Proofs.T68R.MovingCellReadout
public import GrowthFragmentationMartingales.Proofs.T68R.ConditionalCellJoin
public import GrowthFragmentationMartingales.Proofs.T68R.ConditionalSeparation
public import GrowthFragmentationMartingales.Proofs.T68R.OrdinaryCellPartition
public import GrowthFragmentationMartingales.Proofs.T68R.OrdinaryCellGeometry
public import GrowthFragmentationMartingales.Proofs.T68R.OrdinaryCoupledParents
public import GrowthFragmentationMartingales.Proofs.T68R.OrdinaryParentGeometry
public import GrowthFragmentationMartingales.Proofs.T68R.OrdinaryConditionalSeparation
public import GrowthFragmentationMartingales.Proofs.T68R.OrdinaryCellTests
public import GrowthFragmentationMartingales.Proofs.T68R.OrdinaryParentMatches
public import GrowthFragmentationMartingales.Proofs.T68R.ConditionalSuccessor
public import GrowthFragmentationMartingales.Proofs.T68R.CellSplitWord
public import GrowthFragmentationMartingales.Proofs.T68R.CellSplitMother
public import GrowthFragmentationMartingales.Proofs.T68R.CellSplitReadout
public import GrowthFragmentationMartingales.Proofs.T68R.MovingDepthZero
public import GrowthFragmentationMartingales.Proofs.T68Assembly

/-!
# Ranked populations for Theorem 6.8 (`thm:GF`)

## Assembly

1. Define `PointedClause68 : Prop` in `T68Assembly` by taking the pointed
   convergence conjunct with the binders and readouts of `Theorem6_8`.
2. Prove `theorem6_8_of_pointed : Proposition6_6 → PointedClause68 → Theorem6_8`.
   Use `aqSeries_lt_top` and `ae_kappaTheta_popSum_finite_three_laws` for the
   finiteness conclusions. Combine the ordinary ranked law with
   `tendstoInLaw_infinite_of_ordinary` and the supplied pointed law.

## Ranked convergence

1. Export `frozenAncestry_zero`, `frozenAncestry_succ` and
   `inCutHole_intro`. Enumerate the dual-ball cycles at the actual
   `FirstSettled` history with `firstSettled_cycles_equiv`.
   Use the geometric tag equivalence to prove
   `frozenRankAt (θ + 3 / 2) ℓ cutoff r m = cutHoleRank θ ℓ cutoff m r`
   on finite maps. The ranked error estimates then have
   `cutoffAmbientHeight : ∀ q, CutoffAmbientHeight q` and
   `cutoffDiscardAgreement : ∀ q θ, CutoffDiscardAgreement q θ`.
2. Factor the history cylinders with
   `OrdinaryRestartTree.measure_event` and the two
   `measure_*_restart_side_trees` laws. Use
   `watchedPeel_sideDaughter_of_gluing` to identify the actual daughter
   and `watchedPeel_activation_firstSettled` to identify the ambient
   activation. Use `watchedPeel_exists_partial_turn` for the mixed
   initial frontier and `j1Tendsto_parent_and_daughter_of_partialPrefix`
   to put a coupled daughter on the parent height axis.
3. Label both retained daughters by binary addresses, with the larger
   extending by `false`. Prove
   `rankFamily p (retainedLabelPath θ k ℓ m t) = frozenRankedBallPath θ k ℓ m t`.
   Bound its depth by the number of large splits. The ordinary tail has
   the form `Tendsto (fun D => limsup (fun n => boltzmannLaw q (n + 1)
   {m | ∃ u, D < u.length ∧ ∃ t ≤ T, 0 < retainedLabelPath θ k (n + 1) m t u})
   atTop) atTop (𝓝 0)`. Transfer it to the pointed law and, once the
   ordinary limit is known, to the infinite law.
4. Use `exists_countable_badWatchCutoffs` and
   `exists_cutoffSequence_avoiding` to choose regular positive real
   cutoffs tending to zero. Rational prefix infima give the strict
   survival margins and compact jump finiteness gives simultaneous
   split matching.
5. Prove `j1Tendsto_erased_at_watchRetainedStop`. Preserve the original
   clock at matched splits and jump freezes, and synchronize with a
   continuous-stop activation when the original path has no jump.
   Use `retainedLabelAt_root_eq_sampled_stoppedMesh` and
   `cellBinaryReadout_root_eq_watchRetainedStop` to identify depth zero.
6. Derive the stopped restart row on selected slots with
   `measure_ordinary_restart_selected_row` and the continuous
   daughter law with `map_selected_cell_daughter_rows`.
   Use `exists_ordinary_restart_seed_of_proposition6_6` to sample at
   the birth perimeters, which diverge by
   `tendsto_retainedSplitSlot_daughterHalfPerim`.
7. At a uniform continuation, prove `cut_layer_next_of_subfrontier`
   and `cut_retainedAddresses_block` to synchronize every peel inside
   the filling. Combine `retainedHeightReadout_eq_cut` and
   `retainedBirthMark_iff_cut` in `retainedMarkedReadout_eq_cut`.
   Push the filling laws forward to obtain
   `daughterConditionalLaw_map_marked_row` and
   `measurePreserving_seeded_uniformCut_marked_row`.
   Use the good prefix event to find the sibling slots at one common
   settled layer, as in `daughterConditionalLaw_map_sibling_marked_row`.
   Use `retainedLabelPathAt_child_eq_fromBirth` and
   `retainedLabelAt_parent_after_activation` for the actual activation.
   Match these updates with the cell restart in the joint clock and
   apply `finiteBinaryCutoffAtLaws_of_seeded_restart_rows`: the marked
   depth-zero law and a `SeededRestartRow` at every depth imply
   `FiniteBinaryCutoffAtLaws q c γ θ b K μ ν m ξ ζ`.
8. Use `tendstoInLaw_ordinary_binary_depthZero` on the actual binary
   coordinates. Match the first split in `SampledStop` and use
   `exists_retained_root_split_sizes_of_first_mesh_split` to read its
   two half-perimeters in the ambient frontier.
   `tendsto_ordinary_first_retainedSplit_slots` gives their joint limit
   with the calibrated activation. At restart mass `x > 0`,
   use `cellBinaryReadout_scale` to read the unit-mass tree at cutoff `b / x`
   and `j1Tendsto_stopped_restart_of_inherited_cutoff` for convergence of
   its stopped path. Use `lintegral_firstRetainedRawSplit_switchTrees`
   for the continuing mother and the selected daughter at the first split.
9. Use `j1Tendsto_cutoffAddresses_succ_of_restarts` to join the two
   subtree readouts with the stopped parent on the common activation
   clock. Construct the marked restart rows for the actual finite-depth
   laws. Apply `exists_ordinary_binary_depth_sequence_of_step` once the
   ordinary successor step has been established.
   `tendstoInLaw_ordinary_ranked_of_canonical_depth_step` supplies the
   shifted drivers and transports the ordinary limit to the given
   sample space. Pass the ordinary and tagged depth laws to
   `theorem6_8_of_proposition6_6_of_finite_binary_depth_sequence_laws`
   to remove both truncations.
10. Read the actual root split with `rootSplitBirthMark`.
    `exists_rootSplitBirthMark_eq_some_of_first_mesh` identifies the
    two lengths and their common activation in this measurable code.
    Prove `ae_no_driverJump_at_eventTime` by testing a deterministic
    physical time in strict-history compensation. Apply
    `ae_prod_no_driverJump_at_independent_times` to separate live
    jump and birth times across restarted subtrees. Use
    `measure_simultaneous_freeze_mark_eq_zero` to test continuous
    cutoff crossings against the atomless split mark. Apply
    `j1Tendsto_cutoffAddresses_succ_of_stopped_parent` when the two
    restarted families are separated after activation.
11. Use `ae_seeded_ordinary_restart_family` and
    `exists_subseq_ordinary_random_fullMesh` to calibrate the clock at
    random restart perimeters on the same coupling as the peeling paths.
    Use the daughter prefix and whole-filling replay laws to identify
    the marked update with the actual retained genealogy. The law step
    `tendstoInLawJoint_of_seeded_restart_coupled_subseq` allows the
    selected subsequence to depend on the coupled histories.
12. Use `ae_prod_infinitePi_disjoint_path_jumps` to separate
    conditionally independent path coordinates when their deterministic
    time tests are almost surely continuous. For stopped cell paths,
    prove `exists_measurable_unit_restartDateFamily` and
    `ae_stoppedHistory_prod_restart_readouts_disjoint`. The two
    post-split masses vary in opposite directions with the Lévy mark.
    Apply `cellBinaryReadout_assembleDrivers_congr` and
    `lintegral_firstRetainedRawSplit_switchTrees` to transfer a
    measurable separation test to the original rows.
13. Use `measurePreserving_seeded_full_sibling_observations` at a good
    common continuation. Use
    `measurePreserving_restart_ambient_row_on_stopped_histories` to
    retain the code, ambient heights and all descendant marks.
    Select the histories along the matched retained genealogy and
    apply the finite-depth successor limit.

14. Prove `ae_mem_of_lintegral_indicator_eq` for a measurable set.
    Specialize the stopped switch integral law to a measurable
    candidate test, supported on histories with a live tagged slot.
    Identify the two masses with `switchMass` and `switchBirthSize`
    and transfer separation to the selected rows.
15. Use `exists_subseq_ordinary_retainedSplit_good_windows` and
    `measurePreserving_seeded_siblings_of_good_windows` to select
    the live continuation histories. Code them with
    `exists_subseq_ordinary_matched_sibling_codes` and use
    `lintegral_seeded_siblings_on_continuationCode`. Put the
    resulting paths in parent units with
    `j1Tendsto_restart_family_parent_units` using the calibrated clocks
    on a common subsequence, then apply
    `finiteBinaryCutoffAtLaws_of_seeded_restart_rows` and the
    ordinary clause of the ranked reduction.

16. Prove `exists_watchRetainedSplit_and_root_retired_of_retained_nonroot`.
    With a live limit root on `Iic T`, use
    `tendstoUniformlyOn_ordinary_before_first_split` for uniform
    convergence of all finite-depth coordinates. After a strict freeze
    undershoot, use `j1Tendsto_ordinary_frozen_root_at_cutoffs` for
    convergence on the entire height axis.
17. On a positive continuation code preserve the full marked row,
    including the parent and both descendant subrows. Use
    `exists_measurePreserving_ordinary_coded_sibling_update` and
    `ae_ordinary_positive_continuation_codes` for the whole sequence.
    Apply `tendsto_sibling_continuation_ratio_of_good_windows` and
    `tendsto_inherited_cutoff_at_continuation_perimeters` to obtain
    `p n → ∞`, `K n / p n → b / x` and
    `(K n + 1) / p n → b / x` from the matched birth size `x`.
18. Use `j1Tendsto_marked_sibling_successor_at_inherited_cutoff`
    to turn the two depth-`D` couplings in continuation units into
    a depth-`D + 1` coupling of the seeded marked row on the split
    event. Identify the cell-side concatenation along the actual
    chronological genealogy and construct the recursive coupling at
    the selected continuation perimeters. Apply the ordinary ranked
    reduction to the resulting finite-depth laws.

19. Transfer a deterministic diagonal law at `K n / p n → b / x`
    to random continuations with `ae_tendsto_restartLaw_at_random_cutoff`.
    Keep the parent observation and the two independent conditional
    restart observations in the same law, average over the histories
    with `tendsto_mixRestartLaw`, and represent the resulting
    laws by `exists_coupled_mixed_restart_observations`.
20. Restrict the birth word to each branch, transport Ulam labels
    and dates, and remove the first address bit. Use
    `cellBinaryReadout_eq_scaled_originalSwitchTrees` to identify
    the limit join in the two restart units.
21. Start the robust induction with
    `exists_countable_badCutoffs_binary_moving_depthZero`.
    Use `exists_coupled_ordinary_siblings_at_random_cutoff` to
    represent the two conditional depth-`D` laws jointly with
    the parent. Identify the projected map and cell laws and
    match activity and activation on that representation. Pass
    the diagonal successor to
    `tendstoInLaw_ordinary_ranked_of_moving_binary_depth_step`.

22. Use `OrdinaryMovingBinaryDepthLaw` at every depth for all
    diverging perimeter sequences and integer cutoff sequences. Start
    at `exists_countable_badCutoffs_binary_moving_depthZero`. Use
    `ae_stoppedHistory_switch_cutoffs_admissible` for the two random
    inherited fractions. Take the union of the per-depth countable
    exceptional sets in
    `exists_ordinary_binary_depth_sequence_of_diagonal_successor`.
23. Use `lintegral_joinedSiblingDepth_on_continuationCode` and
    `exists_integral_joinedSiblingDepth_on_ordinary_histories` for the
    ordinary map tests. Use `lintegral_cellBinaryReadout_on_selected_raw_split`
    for the cell tests. For each realized matched parent apply the
    depth law to its deterministic child sequences. Use product
    convergence, `tendsto_joinedRestartPath_of_split`, and bounded
    dominated convergence in `tendsto_lintegral_joinedRestartPath`.
    The same test integral handles a freeze or absence of a retained
    split by using the ambient observation on inactive histories.
24. Construct `OrdinaryMovingParentMatches` on each further calibrated
    subsequence. Use `ordinaryMovingBinaryDepthLaw_succ_of_parent_matches`
    and `tendstoInLaw_ordinary_ranked_of_canonical_parent_matches` to
    pass from those matches to the ordinary ranked law.

25. Prove `ae_prod_no_common_discontinuity_of_date_cover` for two
    independent path laws and transfer physical separation through
    the restart scaling and activation. Partition the cell law by
    `ordinaryRawSplitEvent` and integrate the selected split tests.
26. Match this split partition with certified continuation histories
    on the full-mesh subsequence. Use the same root coupling and the
    strict undershoot on its inactive complement. These are the
    fields of `OrdinaryParentMatch` needed for the final induction.

-/

public section

namespace GrowthFragmentationMartingales

end GrowthFragmentationMartingales
