/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.DaughterKernel
public import SelfSimilarMarkovChains.Bridges.ChainLaw

public section

open MeasureTheory Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

open T68

/-- The probability law conditioned on the finite history at the
daughter's birth. -/
@[expose] noncomputable def daughterConditionalLaw (q : ℕ → NNReal) (ℓ : ℕ)
    (m : BMap) (birth : ℕ) : Measure BMap :=
  let E := {u | (layerAlgorithm.explore m birth).Same (layerAlgorithm.explore u birth)}
  (boltzmannLaw q ℓ E)⁻¹ • (boltzmannLaw q ℓ).restrict E

/-- The whole own-peel path of an ordinary retained daughter has the
law of a fresh ordinary largest-cell chain at its birth perimeter. -/
theorem daughterConditionalLaw_map_perim
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {m : BMap} [Finite m.Dart] {ℓ : ℕ} (hℓ : 0 < ℓ) {birth slot : ℕ}
    (hpos : boltzmannLaw q ℓ {u | (layerAlgorithm.explore m birth).Same
      (layerAlgorithm.explore u birth)} ≠ 0)
    (hp : 0 < daughterHalfPerim m birth slot 0) :
    (daughterConditionalLaw q ℓ m birth).map (fun u i => daughterPerim u birth slot i) =
      (boltzmannLaw q (daughterHalfPerim m birth slot 0)).map (fun u i =>
        layerAlgorithm.perimLargest u i) := by
  let A := layerAlgorithm
  let E := {u | (A.explore m birth).Same (A.explore u birth)}
  let ν := boltzmannLaw q ℓ
  let μ := ν.restrict E
  let η := daughterConditionalLaw q ℓ m birth
  let p := daughterHalfPerim m birth slot 0
  let : IsProbabilityMeasure ν := P64.isProbabilityMeasure_boltzmannLaw hq hℓ
  let : IsProbabilityMeasure (boltzmannLaw q p) := P64.isProbabilityMeasure_boltzmannLaw hq hp
  let : IsProbabilityMeasure η := ⟨by
    change (ν E)⁻¹ * μ univ = 1
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter,
      ENNReal.inv_mul_cancel hpos (measure_ne_top ν E)]⟩
  obtain ⟨P,hP,hC⟩ := exists_isChain_daughterPerim_restrict hq (m := m) hℓ birth slot
  obtain ⟨R,hR,hD⟩ := P66.exists_isChain_perimLargest hq A layerAlgorithm_exhaustive hp
  have hC' : SelfSimilarMarkovChains.IsChain (P66.perimeterKernel hq .largest) (Nat.succPNat p)
      (fun i u => Nat.succPNat (P i u)) η := by
    refine ⟨hC.measurable, ?_, ?_⟩
    · exact Measure.ae_smul_measure hC.start _
    · intro i x
      change (ν E)⁻¹ * μ _ = ((ν E)⁻¹ * μ _) * _
      rw [mul_assoc,hC.step i x]
  have hN := (SelfSimilarMarkovChains.ChainBasic.IsChain.map_nat_eq_canonical hC').trans
    (SelfSimilarMarkovChains.ChainBasic.IsChain.map_nat_eq_canonical hD).symm
  let F (z : ℕ → ℕ) (i : ℕ) := z i - 1
  have hF : Measurable F := measurable_pi_iff.mpr fun _ =>
    (measurable_of_countable (fun n : ℕ => n - 1)).comp (measurable_pi_apply _)
  have hX : Measurable (fun (u : BMap) i => (Nat.succPNat (P i u) : ℕ)) :=
    measurable_pi_iff.mpr fun i => (measurable_of_countable (fun n : ℕ+ => (n : ℕ))).comp (hC.measurable i)
  have hY : Measurable (fun (u : BMap) i => (Nat.succPNat (R i u) : ℕ)) :=
    measurable_pi_iff.mpr fun i => (measurable_of_countable (fun n : ℕ+ => (n : ℕ))).comp (hD.measurable i)
  have HH := congrArg (Measure.map F) hN
  rw [Measure.map_map hF hX,Measure.map_map hF hY] at HH
  refine (Measure.map_congr ?_).trans (HH.trans (Measure.map_congr ?_))
  · filter_upwards [Measure.ae_smul_measure hP (ν E)⁻¹] with u hu
    funext i
    change daughterPerim u birth slot i = P i u + 1 - 1
    rw [hu i,Nat.add_sub_cancel]
  · filter_upwards [hR] with u hu
    funext i
    change R i u + 1 - 1 = A.perimLargest u i
    rw [Nat.add_sub_cancel,hu i]

end GrowthFragmentationMartingales.T68W
