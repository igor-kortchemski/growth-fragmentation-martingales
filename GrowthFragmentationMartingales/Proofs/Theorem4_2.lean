/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.T42.TaggedLaw
public import GrowthFragmentationMartingales.Proofs.T42.RestartLaw
public import GrowthFragmentationMartingales.Proofs.T42.RestartFamily
public import GrowthFragmentationMartingales.Proofs.T42.SwitchRows
public import GrowthFragmentationMartingales.Proofs.T42.SwitchFactorization
public import GrowthFragmentationMartingales.Proofs.T42.SwitchHistory
public import GrowthFragmentationMartingales.Proofs.T42.SwitchAlignment
public import GrowthFragmentationMartingales.Proofs.T42.LiveSwitchLaw
public import GrowthFragmentationMartingales.Proofs.T42.FreshSwitchRows
public import GrowthFragmentationMartingales.Proofs.T42.SwitchTreeLaw
public import GrowthFragmentationMartingales.Proofs.T42.SwitchPopulation
public import GrowthFragmentationMartingales.Proofs.T42.RankSwitchCut
public import GrowthFragmentationMartingales.Proofs.T42.SwitchWeight
public import GrowthFragmentationMartingales.Proofs.T42.WeightedCuts
public import GrowthFragmentationMartingales.Proofs.T42.WeightedPopulation
public import GrowthFragmentationMartingales.Proofs.T42.PrefixPopulation
public import GrowthFragmentationMartingales.Proofs.T42.LabelSwitchTest
public import GrowthFragmentationMartingales.Proofs.T42.LabelSwitchLaw
public import GrowthFragmentationMartingales.Proofs.T42.LabelReadback
public import GrowthFragmentationMartingales.Proofs.T42.WeightedLabelLaw
public import GrowthFragmentationMartingales.Proofs.T42.SwitchKernel
public import GrowthFragmentationMartingales.Proofs.T42.NormalizedLabelLaw
public import GrowthFragmentationMartingales.Proofs.T42.TrajectorySideProduct
public import GrowthFragmentationMartingales.Proofs.T42.SwitchTrajectory
public import GrowthFragmentationMartingales.Proofs.T42.HistorySegment
public import GrowthFragmentationMartingales.Proofs.T42.TiltedSubtreeHistory
public import GrowthFragmentationMartingales.Proofs.T42.TiltedMassKernel
public import GrowthFragmentationMartingales.Proofs.T42.TiltedTreeKernel
public import GrowthFragmentationMartingales.Proofs.T42.TreeSampling
public import GrowthFragmentationMartingales.Proofs.T42.RawSubtreeHistory
public import GrowthFragmentationMartingales.Proofs.T42.FixedMotherTilt
public import GrowthFragmentationMartingales.Proofs.T42.ReassembledTilt
public import GrowthFragmentationMartingales.Proofs.T42.CellEvalObservation
public import GrowthFragmentationMartingales.Proofs.T42.LabelIndexObservation
public import GrowthFragmentationMartingales.Proofs.T42.PopulationObservation
public import GrowthFragmentationMartingales.Proofs.T42.SideObservation
public import GrowthFragmentationMartingales.Proofs.T42.SideLawTransfer
public import GrowthFragmentationMartingales.Proofs.T42.SideProductTransfer
public import GrowthFragmentationMartingales.Proofs.T42.ParametricSideObservation
public import GrowthFragmentationMartingales.Proofs.T42.DaughterReadback
public import GrowthFragmentationMartingales.Proofs.T42.CompletionReduction
public import GrowthFragmentationMartingales.Proofs.T42.PathSideProduct
public import GrowthFragmentationMartingales.Proofs.T42.SwitchReadback
public import GrowthFragmentationMartingales.Proofs.T42.SwitchLabels
public import GrowthFragmentationMartingales.Proofs.T42.OriginalSwitchLaw
public import GrowthFragmentationMartingales.Proofs.T42.SideFamily

/-!
# The spinal decomposition (Theorem 4.2, `T2`)

1. `N21.lintegral_tiltedCylinder` and `N21.lintegral_tiltedGeneration` test the
   finite-generation tilt. The chosen ancestors have finite birth times.
   `N21.map_taggedCells_eq_of_isCellDriving` and `N21.exists_taggedPath_observation`
   transport the tagged path law to the driving-row transcript.
2. `N21.lintegral_rowSegment_succ` and `N21.lintegral_spineSegment_next` give
   the same transition on physical segments, at the selected daughter's mass.
   `N21.lintegral_rowPrefix_eq_spinePrefix` iterates the identity for tests on
   `Fin n → N21.TagSegment`. `N21.map_rowSegment_eq_spineSegment` gives the law
   of the entire sequence. The row and spine readback lemmas identify its
   concatenations with the frozen paths.
3. `N21.lintegral_taggedPath_eq_spinePath` proves the first clause. It compares
   the canonical marked spine with an arbitrary marked driver via
   `N21.lintegral_spinePath_eq`.
4. `N21.existsUnique_firstLiveJump_of_rank` assigns each realized rank to
   one driver stopping cut. `N21.map_killedHistory_jumpRestart_first` gives
   the product law of the stopped history and the restarted killed driver.
   `N21.lateRows_eq_restartedPopulation` reindexes the later-born daughters.
5. `N21.lintegral_liveSwitchTrees` factors the restarted mother's driving
   array, the early daughter rows, and the fresh tagged subtree.
   `N21.lintegral_originalSwitchPopulationProduct` gives the finite product
   in the original cell system. `N21.sideFamily_eq_switchTrees_restart`
   identifies the switch population with the P7 side family.
   `N21.prefixSideIndex_of_labelDaughter` recovers the realized P7 labels
   from the stopped physical prefix.
6. `N21.switchBirthWeight_eq_daughterBirthWeight` reads the birth weight
   from the stopped history. `N21.lintegral_daughterBirthWeight_eq_switchCuts`
   sums the disjoint first cut representatives.
   `N21.prefixSidePopulation_eq_sideFamily` identifies both branches of
   the frozen side-family definition and the cemetery case.
   `N21.lintegral_normalizedRootRankLabelTest` gives the normalized
   one-step law with an arbitrary measurable test of the fresh tagged
   subtree and the current segment.
7. `N21.switchHistoryTrajectory` iterates the probability kernel at the
   successive daughter masses. `N21.map_switchHistorySegment` gives the
   physical segment projection of that kernel.
   `N21.lintegral_switchHistoryTrajectory_taggedProduct` gives the full-path
   product identity for this history law with independent side rows.
8. `N21.isTiltedLaw_of_unit` shows that scaling the positive initial mass
   leaves the tilted sample measure on the common driver space unchanged.
   `N21.tiltedTreeKernel` gives the measurable positive-mass family on raw
   IID driver arrays. `N21.lintegral_treeKernel_subtreeCylinder` applies
   the tilted cylinder identity to a daughter selected by the mother.
   `N21.isTiltedLaw_reassembledTilt` verifies the frozen tilt for the tree
   assembled from the birth-biased root and the fresh tilted daughter.
9. `N21.exists_taggedSide_observation` makes the whole path, the P7
   populations and their starting masses joint observations of the cells
   and leaf. `N21.sideProduct_iff_of_isCellDriving` reduces the second
   clause to any convenient tilted realization. `N21.taggedSegment_prependTag`
   and `N21.sideFamily_prependTag` shift the later observations to the
   selected daughter. `N21.exists_taggedSegmentSide_param` makes the continuation
   measurable jointly in the daughter mass and samples.
10. `N21.rootSide_eq_of_agree_off_tag` uses the stopped-prefix readback
    to preserve first-generation labels when the selected daughter is
    replaced. `N21.lintegral_reassembled_rootTail` integrates the
    continuation against the tilted daughter kernel.
    `N21.lintegral_tiltedTree_firstGeneration` applies
    `N21.lintegral_normalizedRootRankLabelTest` to replace the first side
    tests by their means. `N21.prod_split_generation` splits a finite
    label set and `N21.lintegral_tiltedTree_finiteSideProduct` iterates the
    identity over its generations. `N21.sideProduct_of_isTiltedLaw`
    uses `N21.concat_taggedSegment_eq` for tests of the entire tagged
    path. The reduction `N21.theorem4_2_of_reassembledSideProduct`
    then gives `theorem4_2_proof : Theorem4_2`.
-/

public section

namespace GrowthFragmentationMartingales

/-- Theorem 4.2 (T2). -/
theorem theorem4_2_proof : Theorem4_2 :=
  N21.theorem4_2_of_reassembledSideProduct (fun hξ α _ hq hneg =>
    N21.sideProduct_of_isTiltedLaw one_pos hq hneg (N21.isCellDriving_iidTree hξ)
      (N21.isTiltedLaw_reassembledTilt hξ α ⟨1, one_pos⟩ hq hneg))

end GrowthFragmentationMartingales
