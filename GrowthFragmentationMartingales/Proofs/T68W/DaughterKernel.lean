/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.DaughterConditional

public section

open MeasureTheory Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

open T68

/-- On the law restricted to a birth history, the branch process is a
largest-cell chain started at the half-perimeter read in the birth slot. -/
theorem exists_isChain_daughterPerim_restrict
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {m : BMap} [Finite m.Dart] {ℓ : ℕ} (hℓ : 0 < ℓ) (birth slot : ℕ) :
    let E := {u | (layerAlgorithm.explore m birth).Same (layerAlgorithm.explore u birth)}
    let μ := (boltzmannLaw q ℓ).restrict E
    ∃ P : ℕ → BMap → ℕ, (∀ᵐ u ∂μ, ∀ i, P i u = daughterPerim u birth slot i) ∧
      SelfSimilarMarkovChains.IsChain (P66.perimeterKernel hq .largest)
        (Nat.succPNat (daughterHalfPerim m birth slot 0))
        (fun i u => Nat.succPNat (P i u)) μ := by
  dsimp only
  let A := layerAlgorithm
  let E := {u | (A.explore m birth).Same (A.explore u birth)}
  let ν := boltzmannLaw q ℓ
  let μ := ν.restrict E
  let : IsProbabilityMeasure ν := P64.isProbabilityMeasure_boltzmannLaw hq hℓ
  obtain ⟨r, hr⟩ := exploreEvent_ball_invariant A m birth
  have hE : MeasurableSet E := measurableSet_of_ball_invariant r hr
  let h (i : ℕ) := aemeasurable_daughterPerim (q := q) ℓ birth slot i
  let P i := (h i).mk (fun u => daughterPerim u birth slot i)
  have heq : ∀ᵐ u ∂μ, ∀ i, P i u = daughterPerim u birth slot i :=
    ae_mono Measure.restrict_le_self (ae_all_iff.mpr (fun i => (h i).ae_eq_mk.symm))
  refine ⟨P,heq,P66.isChain_of_prefix_le (fun i =>
    (measurable_of_countable Nat.succPNat).comp (h i).measurable_mk) ?_ ?_⟩
  · have hs : ∀ᵐ u ∂μ, u ∈ E := ae_restrict_mem hE
    have hu := ae_mono (μ := μ) Measure.restrict_le_self (P64.ae_finiteDart_boltzmannLaw q ℓ)
    filter_upwards [heq,hs,hu] with u hu hs hf
    let : Finite u.Dart := hf
    rw [hu 0]
    change Nat.succPNat (daughterPerim u birth slot (daughterPeels u birth slot 0)) = _
    rw [daughterPerim_eq_at_count (finite_hasFiniteApproximants u)]
    obtain ⟨f,hf⟩ := hs
    have hmap := daughterAt_map (birth := birth) (slot := slot) (k := 0)
      (show birth+0 ≤ birth by omega) hf
    change daughterAt layerAlgorithm u birth slot 0 =
      Option.map (List.map (across f)) (daughterAt layerAlgorithm m birth slot 0) at hmap
    simp only [daughterHalfPerim,hmap,Option.map_map,Function.comp_def,List.length_map]
  · intro i x y
    have hstate (k : ℕ) (n : ℕ+) : Nat.succPNat k = n ↔ k = (n : ℕ) - 1 := by
      have hn := n.pos
      constructor
      · intro he
        have hcast : k + 1 = (n : ℕ) := congrArg Subtype.val he
        omega
      · intro he
        apply Subtype.ext
        change k + 1 = (n : ℕ)
        omega
    let z (j : ℕ) := (x j : ℕ) - 1
    have hprefix :
        {u : BMap | ∀ j ≤ i, Nat.succPNat (P j u) = x j} =ᵐ[μ]
          {u | ∀ j ≤ i, daughterPerim u birth slot j = z j} := by
      filter_upwards [heq] with u hu
      simp only [hu,hstate,z]
    have hlast :
        {u : BMap | (∀ j ≤ i, Nat.succPNat (P j u) = x j) ∧ Nat.succPNat (P (i+1) u) = y} =ᵐ[μ]
          {u | (∀ j ≤ i, daughterPerim u birth slot j = z j) ∧
            daughterPerim u birth slot (i+1) = (y : ℕ)-1} := by
      filter_upwards [heq] with u hu
      simp only [hu,hstate,z]
    rw [measure_congr hprefix,measure_congr hlast]
    simp only [P66.perimeterKernel_apply,P66.shiftedPerimeterAtom]
    rw [show μ = ν.restrict E from rfl, Measure.restrict_apply' hE, Measure.restrict_apply' hE]
    rw [inter_comm (_ : Set BMap) E, inter_comm (_ : Set BMap) E]
    change ν {u | u ∈ E ∧ (∀ j ≤ i, daughterPerim u birth slot j = z j) ∧
        daughterPerim u birth slot (i+1) = (y : ℕ)-1} ≤
      ν {u | u ∈ E ∧ ∀ j ≤ i, daughterPerim u birth slot j = z j} * _
    simpa only [and_assoc] using
      measure_ordinary_daughter_prefix_le hq (m := m) ℓ birth slot i z ((y : ℕ)-1)

end GrowthFragmentationMartingales.T68W
