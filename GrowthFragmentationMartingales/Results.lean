/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.ExistsCellDriving
public import GrowthFragmentationMartingales.Proofs.ExistsShift
public import GrowthFragmentationMartingales.Proofs.ExistsAreaMeasure
public import GrowthFragmentationMartingales.Proofs.Lemma2_1
public import GrowthFragmentationMartingales.Proofs.Proposition2_2
public import GrowthFragmentationMartingales.Proofs.Lemma2_3
public import GrowthFragmentationMartingales.Proofs.Lemma3_2
public import GrowthFragmentationMartingales.Proofs.Theorem3_3
public import GrowthFragmentationMartingales.Proofs.Lemma3_4
public import GrowthFragmentationMartingales.Proofs.Corollary3_5
public import GrowthFragmentationMartingales.Proofs.Lemma3_6
public import GrowthFragmentationMartingales.Proofs.Theorem3_7
public import GrowthFragmentationMartingales.Proofs.ExistsTiltedLaw
public import GrowthFragmentationMartingales.Proofs.ExistsMarkedDriver
public import GrowthFragmentationMartingales.Proofs.ExistsAreaTiltedLaw
public import GrowthFragmentationMartingales.Proofs.ExistsEntranceLaw
public import GrowthFragmentationMartingales.Proofs.Proposition4_1
public import GrowthFragmentationMartingales.Proofs.Theorem4_2
public import GrowthFragmentationMartingales.Proofs.Lemma4_3
public import GrowthFragmentationMartingales.Proofs.Corollary4_4
public import GrowthFragmentationMartingales.Proofs.Corollary4_5
public import GrowthFragmentationMartingales.Proofs.Proposition4_6
public import GrowthFragmentationMartingales.Proofs.Theorem4_7
public import GrowthFragmentationMartingales.Proofs.Theorem5_1
public import GrowthFragmentationMartingales.Proofs.ExistsStableProcess
public import GrowthFragmentationMartingales.Proofs.Proposition5_2
public import GrowthFragmentationMartingales.Proofs.WeightClassNondegenerate
public import GrowthFragmentationMartingales.Proofs.ExplicitWeightInClass
public import GrowthFragmentationMartingales.Proofs.ExistsInfiniteBoltzmann
public import GrowthFragmentationMartingales.Proofs.ExistsExhaustiveAlgorithm
public import GrowthFragmentationMartingales.Proofs.ExistsPositiveStable
public import GrowthFragmentationMartingales.Proofs.ExistsKappaThetaCell
public import GrowthFragmentationMartingales.Proofs.Proposition6_1
public import GrowthFragmentationMartingales.Proofs.Proposition6_3
public import GrowthFragmentationMartingales.Proofs.Proposition6_4
public import GrowthFragmentationMartingales.Proofs.Proposition6_6
public import GrowthFragmentationMartingales.Proofs.Corollary6_7
public import GrowthFragmentationMartingales.Proofs.Theorem6_8

/-!
# The results of arXiv:1605.00581

One theorem for each numbered result in scope and for each companion existence statement, stating
the corresponding `Prop` of `GrowthFragmentationMartingales.Statements`. The proofs live in the
modules `GrowthFragmentationMartingales.Proofs.*`; each hole here is filled with proof text only.
-/

@[expose] public section

namespace GrowthFragmentationMartingales

theorem existsCellDriving : ExistsCellDriving := by
  exact existsCellDriving_proof

theorem existsShift : ExistsShift := by
  exact existsShift_proof

theorem existsAreaMeasure : ExistsAreaMeasure := by
  exact existsAreaMeasure_proof

theorem lemma2_1 : Lemma2_1 := by
  exact lemma2_1_proof

theorem proposition2_2 : Proposition2_2 := by
  exact proposition2_2_proof

theorem lemma2_3 : Lemma2_3 := by
  exact lemma2_3_proof

theorem lemma3_2 : Lemma3_2 := by
  exact lemma3_2_proof

theorem theorem3_3 : Theorem3_3 := by
  exact theorem3_3_proof

theorem lemma3_4 : Lemma3_4 := by
  exact lemma3_4_proof

theorem corollary3_5 : Corollary3_5 := by
  exact corollary3_5_proof

theorem lemma3_6 : Lemma3_6 := by
  exact lemma3_6_proof

theorem theorem3_7 : Theorem3_7 := by
  exact N26.theorem3_7_proof

theorem existsTiltedLaw : ExistsTiltedLaw := by
  exact existsTiltedLaw_proof

theorem existsMarkedDriver : ExistsMarkedDriver := by
  exact existsMarkedDriver_proof

theorem existsAreaTiltedLaw : ExistsAreaTiltedLaw := by
  exact existsAreaTiltedLaw_proof

theorem existsEntranceLaw : ExistsEntranceLaw := by
  exact existsEntranceLaw_proof

theorem proposition4_1 : Proposition4_1 := by
  exact proposition4_1_proof

theorem theorem4_2 : Theorem4_2 := by
  exact theorem4_2_proof

theorem lemma4_3 : Lemma4_3 := by
  exact lemma4_3_proof

theorem corollary4_4 : Corollary4_4 := by
  exact corollary4_4_proof

theorem corollary4_5 : Corollary4_5 := by
  exact corollary4_5_proof

theorem proposition4_6 : Proposition4_6 := by
  exact proposition4_6_proof

theorem theorem4_7 : Theorem4_7 := by
  exact theorem4_7_proof

theorem theorem5_1 : Theorem5_1 := by
  exact theorem5_1_proof

theorem existsStableProcess : ExistsStableProcess := by
  exact existsStableProcess_proof

theorem proposition5_2 : Proposition5_2 := by
  exact proposition5_2_proof

theorem weightClassNondegenerate : WeightClassNondegenerate := by
  exact weightClassNondegenerate_proof

theorem explicitWeightInClass : ExplicitWeightInClass := by
  exact explicitWeightInClass_proof

theorem existsInfiniteBoltzmann : ExistsInfiniteBoltzmann := by
  exact existsInfiniteBoltzmann_proof

theorem existsExhaustiveAlgorithm : ExistsExhaustiveAlgorithm := by
  exact existsExhaustiveAlgorithm_proof

theorem existsPositiveStable : ExistsPositiveStable := by
  exact existsPositiveStable_proof

theorem existsKappaThetaCell : ExistsKappaThetaCell := by
  exact existsKappaThetaCell_proof

theorem proposition6_1 : Proposition6_1 := by
  exact proposition6_1_proof

theorem proposition6_3 : Proposition6_3 := by
  exact proposition6_3_proof

theorem proposition6_4 : Proposition6_4 := by
  exact proposition6_4_proof

theorem proposition6_6 : Proposition6_6 := by
  exact proposition6_6_proof

theorem corollary6_7 : Corollary6_7 := by
  exact C67.corollary6_7_of proposition6_6 theorem3_7

theorem theorem6_8 : Theorem6_8 := by
  exact theorem6_8_of_pointed proposition6_6 (T68P.pointedClause68_volume proposition6_6)

end GrowthFragmentationMartingales
