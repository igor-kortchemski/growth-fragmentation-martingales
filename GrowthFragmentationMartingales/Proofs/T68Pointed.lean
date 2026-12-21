/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.WatchDriver
public import GrowthFragmentationMartingales.Proofs.T68P.SiblingWeights
public import GrowthFragmentationMartingales.Proofs.T68P.AreaRoot
public import GrowthFragmentationMartingales.Proofs.T68P.LayerProjection
public import GrowthFragmentationMartingales.Proofs.T68P.WeightedRows
public import GrowthFragmentationMartingales.Proofs.T68P.CutoffProjection
public import GrowthFragmentationMartingales.Proofs.T68P.PointedDepth
public import GrowthFragmentationMartingales.Proofs.T68P.RootWeightLimit
public import GrowthFragmentationMartingales.Proofs.T68P.CutoffReplay
public import GrowthFragmentationMartingales.Proofs.T68P.HaltedProjection
public import GrowthFragmentationMartingales.Proofs.T68P.BinaryTransfer
public import GrowthFragmentationMartingales.Proofs.T68P.SwitchArea
public import GrowthFragmentationMartingales.Proofs.T68P.SwitchMixture
public import GrowthFragmentationMartingales.Proofs.T68P.MapMixture
public import GrowthFragmentationMartingales.Proofs.T68P.FreezeEndpoints
public import GrowthFragmentationMartingales.Proofs.T68P.FreezeArea
public import GrowthFragmentationMartingales.Proofs.T68P.CutoffSibling
public import GrowthFragmentationMartingales.Proofs.T68P.CutoffSiblingJoin
public import GrowthFragmentationMartingales.Proofs.T68P.SplitWeightLimit
public import GrowthFragmentationMartingales.Proofs.T68P.ClockWeights
public import GrowthFragmentationMartingales.Proofs.T68P.FreezeReadout
public import GrowthFragmentationMartingales.Proofs.T68P.FreezeGate
public import GrowthFragmentationMartingales.Proofs.T68P.HaltSelector
public import GrowthFragmentationMartingales.Proofs.T68P.GatedMixture
public import GrowthFragmentationMartingales.Proofs.T68P.RootTest
public import GrowthFragmentationMartingales.Proofs.T68P.WindowTolerance
public import GrowthFragmentationMartingales.Proofs.T68P.CutoffCodeMixture
public import GrowthFragmentationMartingales.Proofs.T68P.MapRestartLaws
public import GrowthFragmentationMartingales.Proofs.T68P.MapRestartTransport
public import GrowthFragmentationMartingales.Proofs.T68P.CellRestartLaws
public import GrowthFragmentationMartingales.Proofs.T68P.CellFreezeLaw
public import GrowthFragmentationMartingales.Proofs.T68P.CellHistoryMixture
public import GrowthFragmentationMartingales.Proofs.T68P.MatchedGeometry
public import GrowthFragmentationMartingales.Proofs.T68P.MatchedWeights
public import GrowthFragmentationMartingales.Proofs.T68P.CellGeometry
public import GrowthFragmentationMartingales.Proofs.T68P.VolumeMatch
public import GrowthFragmentationMartingales.Proofs.T68P.VolumeRoot
public import GrowthFragmentationMartingales.Proofs.T68P.VolumeSubsequence
public import GrowthFragmentationMartingales.Proofs.T68P.VolumeDepth
public import GrowthFragmentationMartingales.Proofs.T68P.VolumeClause

/-!
For the pointed clause of Theorem 6.8 (thm:GF), read the restart paths
and volume coefficients on the same cutoff history. At a freeze include
the endpoint daughter and the surviving mother. At a split use the
ordinary sibling pair and the two pairs with one pointed filling.
Match these mixtures on the ordinary calibrated coupling, then run the
moving-cutoff depth induction and remove the cutoffs by ranking.
-/

public section

namespace GrowthFragmentationMartingales

end GrowthFragmentationMartingales
