/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.L32.ParameterizedDaughters
public import GrowthFragmentationMartingales.Proofs.L32.TemporalDecomposition
public import GrowthFragmentationMartingales.Proofs.L32.CutSuccessor

/-!
# Lemma 3.2 (`L6`)

The joint law of the whole past and the future at each generation cutoff,
followed by passage to the full enriched population.
-/


public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales

namespace N6

/-- The successor step of the joint law of the whole past and the
generation-truncated future. -/
theorem generationBranchingLaw_succ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) {α x q : ℝ} (hx : 0 < x)
    (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) (t : ℝ≥0) (n : ℕ)
    (ih : ∀ z > 0, ∀ b, GenerationBranchingLaw α z ξ ζ μ b n) :
    GenerationBranchingLaw α x ξ ζ μ t (n + 1) := by
  unfold GenerationBranchingLaw
  apply Measure.ext_of_lintegral
  intro H hH
  have hp : Measurable (enrichedPast α x ξ ζ t) :=
    Measurable.of_eval fun s => (measurable_enrichedPop hξ α x).eval (a := (s : ℝ≥0))
  have hA := hp.prodMk ((measurable_truncateGenerations (n + 1)).comp
    (Measurable.of_eval fun s => (measurable_enrichedPop hξ α x).eval (a := t + s)))
  have hB := (hp.comp measurable_fst).prodMk ((measurable_truncateGenerations (n + 1)).comp
    (measurable_branchingPopulation hξ α x t))
  have hAlaw := lintegral_map (μ := μ) hH hA
  have hBlaw := lintegral_map (μ := μ.prod (Measure.infinitePi fun _ : Ulam => μ)) hH hB
  have h := (lintegral_actual_successor hξ hx hq hneg t n ih H hH).trans
    (lintegral_branching_successor hξ hx hq hneg t n H hH).symm
  exact hAlaw.trans (h.trans hBlaw.symm)

end N6

/-- Lemma 3.2, the temporal branching property of the enriched population. -/
theorem lemma3_2_proof : Lemma3_2 := by
  intro c ωp α x hAdm hx Ω _ μ _ ξ ζ hξ t G hG A hA
  have hr : c.IsRoot ωp := ⟨hAdm.2.1.le, hAdm.2.2.2.1⟩
  have hcut : ∀ n z, 0 < z → ∀ u, N6.GenerationBranchingLaw α z ξ ζ μ u n := by
    intro n
    induction n with
    | zero =>
      intro z hz u
      exact N6.generationBranchingLaw_zero hξ hz hr hAdm.1 u
    | succ n ih =>
      intro z hz u
      exact N6.generationBranchingLaw_succ hξ hz hr hAdm.1 u n ih
  exact N6.lintegral_branchingPopulation_of_generation_laws hξ α x t A
    (fun n => (N6.generationBranchingLaw_iff_restrict hξ α x t n).mp (hcut n x hx t) A hA) hG

end GrowthFragmentationMartingales
