/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.JointPopulationLaw
public import GrowthFragmentationMartingales.Proofs.L32.TruncatedAssembly

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N6

@[expose] def daughterLocalAge {t : ℝ≥0} (b : ℝ≥0) (s : Iic t) : Iic (t - b) :=
  ⟨s - b, tsub_le_tsub_right (show (s : ℝ≥0) ≤ t from s.2) b⟩

/-- Move a daughter's local history to the mother's time and generation
coordinates. Before its birth, the daughter's contribution is empty. -/
@[expose] noncomputable def extendDaughterPast (t b : ℝ≥0)
    (X : Iic (t - b) → Measure (ℝ × ℕ)) (s : Iic t) : Measure (ℝ × ℕ) :=
  open Classical in
  if (b : ℝ≥0) ≤ s then (X (daughterLocalAge b s)).map (shiftGen 1) else 0

theorem measurable_extendDaughterPast (t b : ℝ≥0) : Measurable (extendDaughterPast t b) := by
  apply Measurable.of_eval
  intro s
  classical
  by_cases hs : b ≤ (s : ℝ≥0)
  · have he : (fun X : Iic (t - b) → Measure (ℝ × ℕ) => extendDaughterPast t b X s) =
        (fun M => M.map (shiftGen 1)) ∘ (fun X => X (daughterLocalAge b s)) := by
      funext X
      simp only [extendDaughterPast, ite_eq_left hs, Function.comp_apply]
    rw [he]
    exact (Measure.measurable_map _ (measurable_shiftGen 1)).comp
      (measurable_pi_apply (daughterLocalAge b s))
  · simpa only [extendDaughterPast, ite_eq_right hs] using
      (measurable_const : Measurable (fun _ : Iic (t - b) → Measure (ℝ × ℕ) => (0 : Measure (ℝ × ℕ))))

/-- Shift all generation marks of an enriched population path. -/
@[expose] noncomputable def shiftGenerations (n : ℕ) (X : ℝ≥0 → Measure (ℝ × ℕ)) (s : ℝ≥0) :
    Measure (ℝ × ℕ) := (X s).map (shiftGen n)

theorem measurable_shiftGenerations (n : ℕ) : Measurable (shiftGenerations n) :=
  Measurable.of_eval fun s =>
    (Measure.measurable_map _ (measurable_shiftGen n)).comp (measurable_pi_apply s)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- A daughter born by the cut can use the branching law at the cutoff one
lower, while her time-shifted history is retained in the joint law. -/
theorem GenerationBranchingLaw.map_daughter [IsProbabilityMeasure μ] (hξ : IsCellDriving c ξ ζ μ)
    {α z : ℝ} {t b : ℝ≥0} {n : ℕ} (h : GenerationBranchingLaw α z ξ ζ μ (t - b) n) :
    μ.map (fun w => (extendDaughterPast t b (enrichedPast α z ξ ζ (t - b) w),
      shiftGenerations 1 (truncateGenerations n (fun s => enrichedPop α z (ξ w) (ζ w) (t - b + s))))) =
      (μ.prod (Measure.infinitePi fun _ : Ulam => μ)).map
        (fun p => (extendDaughterPast t b (enrichedPast α z ξ ζ (t - b) p.1),
          shiftGenerations 1 (truncateGenerations n (branchingPopulation α z ξ ζ (t - b) p)))) := by
  let T (p : (Iic (t - b) → Measure (ℝ × ℕ)) × (ℝ≥0 → Measure (ℝ × ℕ))) :=
    (extendDaughterPast t b p.1, shiftGenerations 1 p.2)
  have hT : Measurable T := (measurable_extendDaughterPast t b).prodMap (measurable_shiftGenerations 1)
  have hY : Measurable (enrichedPast α z ξ ζ (t - b)) :=
    Measurable.of_eval fun s => (measurable_enrichedPop hξ α z).eval (a := (s : ℝ≥0))
  have hX : Measurable (fun w => truncateGenerations n
      (fun s => enrichedPop α z (ξ w) (ζ w) (t - b + s))) :=
    (measurable_truncateGenerations n).comp (Measurable.of_eval fun s =>
      (measurable_enrichedPop hξ α z).eval (a := t - b + s))
  have hZ : Measurable (fun p => truncateGenerations n (branchingPopulation α z ξ ζ (t - b) p)) :=
    (measurable_truncateGenerations n).comp (measurable_branchingPopulation hξ α z (t - b))
  have hh : μ.map (fun w => (enrichedPast α z ξ ζ (t - b) w,
        truncateGenerations n (fun s => enrichedPop α z (ξ w) (ζ w) (t - b + s)))) =
      (μ.prod (Measure.infinitePi fun _ : Ulam => μ)).map
        (fun p => (enrichedPast α z ξ ζ (t - b) p.1,
          truncateGenerations n (branchingPopulation α z ξ ζ (t - b) p))) := h
  have hm := congrArg (Measure.map T) hh
  have hYZ : Measurable (fun p : Ω × (Ulam → Ω) =>
      (enrichedPast α z ξ ζ (t - b) p.1, truncateGenerations n (branchingPopulation α z ξ ζ (t - b) p))) :=
    (hY.comp measurable_fst).prodMk hZ
  rw [Measure.map_map hT (hY.prodMk hX), Measure.map_map hT hYZ] at hm
  exact hm

/-- Tensor the daughter step across an independent
family with fixed birth ages and starting sizes. The observables retain each
daughter's joint past and the one-generation-shifted future. -/
theorem GenerationBranchingLaw.map_daughterRows {I : Type*} [IsProbabilityMeasure μ]
    (hξ : IsCellDriving c ξ ζ μ) {α : ℝ} {t : ℝ≥0} {n : ℕ} (b : I → ℝ≥0) (z : I → ℝ)
    (h : ∀ i, GenerationBranchingLaw α (z i) ξ ζ μ (t - b i) n) :
    (Measure.infinitePi fun _ : I => μ).map
      (fun w i => (extendDaughterPast t (b i) (enrichedPast α (z i) ξ ζ (t - b i) (w i)),
        shiftGenerations 1 (truncateGenerations n
          (fun s => enrichedPop α (z i) (ξ (w i)) (ζ (w i)) (t - b i + s))))) =
      (Measure.infinitePi fun _ : I => μ.prod (Measure.infinitePi fun _ : Ulam => μ)).map
        (fun p i => (extendDaughterPast t (b i) (enrichedPast α (z i) ξ ζ (t - b i) (p i).1),
          shiftGenerations 1 (truncateGenerations n
            (branchingPopulation α (z i) ξ ζ (t - b i) (p i))))) := by
  let F (i : I) (w : Ω) :=
    (extendDaughterPast t (b i) (enrichedPast α (z i) ξ ζ (t - b i) w),
      shiftGenerations 1 (truncateGenerations n (fun s => enrichedPop α (z i) (ξ w) (ζ w) (t - b i + s))))
  let G (i : I) (p : Ω × (Ulam → Ω)) :=
    (extendDaughterPast t (b i) (enrichedPast α (z i) ξ ζ (t - b i) p.1),
      shiftGenerations 1 (truncateGenerations n (branchingPopulation α (z i) ξ ζ (t - b i) p)))
  have hP (i : I) : Measurable (enrichedPast α (z i) ξ ζ (t - b i)) :=
    Measurable.of_eval fun s => (measurable_enrichedPop hξ α (z i)).eval (a := (s : ℝ≥0))
  have hZ := (measurable_shiftGenerations 1).comp (measurable_truncateGenerations n)
  have hF (i : I) : Measurable (F i) :=
    ((measurable_extendDaughterPast t (b i)).comp (hP i)).prodMk
      (hZ.comp (Measurable.of_eval fun s => (measurable_enrichedPop hξ α (z i)).eval (a := t - b i + s)))
  have hG (i : I) : Measurable (G i) :=
    ((measurable_extendDaughterPast t (b i)).comp ((hP i).comp measurable_fst)).prodMk
      (hZ.comp (measurable_branchingPopulation hξ α (z i) (t - b i)))
  change (Measure.infinitePi fun _ : I => μ).map (fun w i => F i (w i)) =
    (Measure.infinitePi fun _ : I => μ.prod (Measure.infinitePi fun _ : Ulam => μ)).map (fun p i => G i (p i))
  rw [Measure.infinitePi_map_pi _ hF, Measure.infinitePi_map_pi _ hG]
  congr 1
  funext i
  exact (h i).map_daughter hξ

end GrowthFragmentationMartingales.N6
