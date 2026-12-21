/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.GenerationZero

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N6

/-- Equality of the future law on every event of the observed past is equivalent
to equality of the joint laws of past and future. This also applies when one
future is constructed using independent extra randomness. -/
theorem eq_jointLaw_iff_restrict {Ω S H F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace H] [MeasurableSpace F]
    {μ : Measure Ω} {ν : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Y : Ω → H} {X : Ω → F} {Z : Ω × S → F}
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z) :
    μ.map (fun w => (Y w, X w)) = (μ.prod ν).map (fun p => (Y p.1, Z p)) ↔
      ∀ B : Set H, MeasurableSet B →
        (μ.restrict (Y ⁻¹' B)).map X = ((μ.restrict (Y ⁻¹' B)).prod ν).map Z := by
  have hm : Measurable (fun p : Ω × S => (Y p.1, Z p)) :=
    (hY.comp measurable_fst).prodMk hZ
  have hevents (B : Set H) (C : Set F) :
      (fun p : Ω × S => (Y p.1, Z p)) ⁻¹' (B ×ˢ C) = Z ⁻¹' C ∩ ((Y ⁻¹' B) ×ˢ (univ : Set S)) := by
    ext p
    simp [and_comm]
  have hleft (B : Set H) (C : Set F) :
      (fun w : Ω => (Y w, X w)) ⁻¹' (B ×ˢ C) = X ⁻¹' C ∩ Y ⁻¹' B := by
    ext w
    simp [and_comm]
  constructor
  · intro h B hB
    ext C hC
    have he := congrArg (fun M : Measure (H × F) => M (B ×ˢ C)) h
    rw [Measure.map_apply (hY.prodMk hX) (hB.prod hC), Measure.map_apply hm (hB.prod hC),
      hleft, hevents] at he
    rw [Measure.map_apply hX hC, Measure.map_apply hZ hC, Measure.restrict_prod_eq_prod_univ,
      Measure.restrict_apply (hX hC), Measure.restrict_apply (hZ hC)]
    exact he
  · intro h
    apply Measure.ext_prod
    intro B C hB hC
    have he := congrArg (fun M : Measure F => M C) (h B hB)
    rw [Measure.map_apply hX hC, Measure.map_apply hZ hC, Measure.restrict_prod_eq_prod_univ,
      Measure.restrict_apply (hX hC), Measure.restrict_apply (hZ hC)] at he
    rw [Measure.map_apply (hY.prodMk hX) (hB.prod hC), Measure.map_apply hm (hB.prod hC),
      hleft, hevents]
    exact he

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- The past and the future seen through a specified generation cutoff have
the joint law predicted by branching at the cut. -/
@[expose] def GenerationBranchingLaw (α x : ℝ) (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞)
    (μ : Measure Ω) (t : ℝ≥0) (n : ℕ) : Prop :=
  μ.map (fun w => (enrichedPast α x ξ ζ t w,
    truncateGenerations n (fun s => enrichedPop α x (ξ w) (ζ w) (t + s)))) =
    (μ.prod (Measure.infinitePi fun _ : Ulam => μ)).map
      (fun p => (enrichedPast α x ξ ζ t p.1, truncateGenerations n (branchingPopulation α x ξ ζ t p)))

theorem generationBranchingLaw_iff_restrict [IsProbabilityMeasure μ] (h : IsCellDriving c ξ ζ μ)
    (α x : ℝ) (t : ℝ≥0) (n : ℕ) :
    GenerationBranchingLaw α x ξ ζ μ t n ↔
      ∀ A : Set Ω, MeasurableSet[enrichedFiltration α x ξ ζ t] A →
        (μ.restrict A).map (fun w =>
          truncateGenerations n (fun s => enrichedPop α x (ξ w) (ζ w) (t + s))) =
        ((μ.restrict A).prod (Measure.infinitePi fun _ : Ulam => μ)).map
          (fun p => truncateGenerations n (branchingPopulation α x ξ ζ t p)) := by
  have hY : Measurable (enrichedPast α x ξ ζ t) :=
    Measurable.of_eval fun s => (measurable_enrichedPop h α x).eval (a := (s : ℝ≥0))
  have hX : Measurable (fun w => truncateGenerations n (fun s => enrichedPop α x (ξ w) (ζ w) (t + s))) :=
    (measurable_truncateGenerations n).comp (Measurable.of_eval fun s =>
      (measurable_enrichedPop h α x).eval (a := t + s))
  have hZ : Measurable (fun p => truncateGenerations n (branchingPopulation α x ξ ζ t p)) :=
    (measurable_truncateGenerations n).comp (measurable_branchingPopulation h α x t)
  unfold GenerationBranchingLaw
  rw [eq_jointLaw_iff_restrict hY hX hZ, enrichedFiltration_eq_comap_past]
  constructor
  · intro hA A hAm
    obtain ⟨B, hB, rfl⟩ := hAm
    exact hA B hB
  · intro hA B hB
    exact hA _ ⟨B, hB, rfl⟩

theorem generationBranchingLaw_zero [IsProbabilityMeasure μ] (h : IsCellDriving c ξ ζ μ)
    {α x q : ℝ} (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) (t : ℝ≥0) :
    GenerationBranchingLaw α x ξ ζ μ t 0 :=
  (generationBranchingLaw_iff_restrict h α x t 0).mpr fun _ hA =>
    map_generationZero_branchingPopulation h hx hq hneg t hA

end GrowthFragmentationMartingales.N6
