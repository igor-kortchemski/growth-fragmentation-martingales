/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.CoupledRestartStep

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

/-- Extend a marked history law with a product seed. Convergence of the
updated paths need only hold after extracting a subsequence on the
particular coupled histories. In particular, the subsequence can
depend on the distributions of the selected restart perimeters. -/
theorem tendstoInLawJoint_of_seeded_restart_coupled_subseq
    {W W' E M E' M' V : Type}
    [MeasurableSpace W] [MeasurableSpace W'] [MeasurableSpace V]
    [MetricSpace E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    [MetricSpace M] [CompleteSpace M] [TopologicalSpace.SeparableSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [MetricSpace E'] [CompleteSpace E'] [TopologicalSpace.SeparableSpace E']
    [MeasurableSpace E'] [BorelSpace E']
    [MetricSpace M'] [CompleteSpace M'] [TopologicalSpace.SeparableSpace M']
    [MeasurableSpace M'] [BorelSpace M']
    {μ : ℕ → Measure W} {ν : Measure W'} [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    {σ : Measure V} [IsProbabilityMeasure σ]
    {Y : ℕ → W → ℝ≥0 → E} {Z : W' → ℝ≥0 → E} {S : ℕ → W → M} {R : W' → M}
    (h : TendstoInLawJoint atTop μ Y S ν Z R)
    {Y' : ℕ → W → ℝ≥0 → E'} {Z' : W' → ℝ≥0 → E'} {S' : ℕ → W → M'} {R' : W' → M'}
    (hY' : ∀ n, AEPath (μ n) (Y' n)) (hZ' : AEPath ν Z')
    (hS' : ∀ n, AEMeasurable (S' n) (μ n)) (hR' : AEMeasurable R' ν)
    {G : ℕ → (CadlagPath E × M) × V → CadlagPath E' × M'}
    {G' : (CadlagPath E × M) × V → CadlagPath E' × M'}
    (hG : ∀ n, MeasurePreserving (G n) ((jointLaw (μ n) (Y n) (S n) : Measure _).prod σ)
      (jointLaw (μ n) (Y' n) (S' n)))
    (hG' : MeasurePreserving G' ((jointLaw ν Z R : Measure _).prod σ) (jointLaw ν Z' R'))
    (hstep : ∀ (O : Type) [MeasurableSpace O] (ρ : Measure O) [IsProbabilityMeasure ρ]
      (P : ℕ → O → CadlagPath E × M) (P' : O → CadlagPath E × M),
      (∀ n, MeasurePreserving (P n) ρ (jointLaw (μ n) (Y n) (S n))) →
      MeasurePreserving P' ρ (jointLaw ν Z R) →
      (∀ᵐ w ∂ρ, Tendsto (fun n => P n w) atTop (𝓝 (P' w))) →
      ∀ ns : ℕ → ℕ, StrictMono ns →
        ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∀ᵐ w ∂ρ.prod σ,
          Tendsto (fun n => G (ns (ms n)) (P (ns (ms n)) w.1, w.2))
            atTop (𝓝 (G' (P' w.1, w.2)))) :
    TendstoInLawJoint atTop μ Y' S' ν Z' R' := by
  obtain ⟨O, mO, ρ, hρ, P, P', hP, hP', hlim⟩ :=
    sequentialLawCoupling_of_tendstoInLawJoint h
  let : MeasurableSpace O := mO
  let : IsProbabilityMeasure ρ := hρ
  have H (n : ℕ) := (hG n).comp ((hP n).prod (MeasurePreserving.id σ))
  have H' := hG'.comp (hP'.prod (MeasurePreserving.id σ))
  refine tendstoInLawJoint_of_subseq hY' hS' hZ' hR' fun ns hns => ?_
  obtain ⟨ms, hms, hlim'⟩ := hstep O ρ P P' hP hP' hlim ns hns
  refine ⟨ms, hms, tendstoInLawJoint_of_sequentialLawCoupling (fun n => hY' _) hZ'
    (fun n => hS' _) hR' ?_⟩
  exact ⟨O × V, inferInstance, ρ.prod σ, inferInstance, _, _, fun n => H (ns (ms n)), H', hlim'⟩

end GrowthFragmentationMartingales.T68R
