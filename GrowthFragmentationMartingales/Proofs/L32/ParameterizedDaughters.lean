/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.DaughterLaws
public import GrowthFragmentationMartingales.Proofs.L32.ProductRowLaws

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N6

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- Conditional on external starting sizes and cut ages, the joint path laws
of the daughter rows can be transported simultaneously. Each history is
represented on a fixed time carrier by holding it constant after its cut. -/
theorem map_generationBranchingLaw_stoppedRows {A I : Type*} [MeasurableSpace A]
    (P : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure μ] (hξ : IsCellDriving c ξ ζ μ)
    (α : ℝ) (n : ℕ) (x : A → I → ℝ) (t : A → I → ℝ≥0)
    (hx : ∀ i, Measurable (fun a => x a i)) (ht : ∀ i, Measurable (fun a => t a i))
    (h : ∀ᵐ a ∂P, ∀ i, GenerationBranchingLaw α (x a i) ξ ζ μ (t a i) n) :
    (P.prod (Measure.infinitePi fun _ : I => μ)).map
      (fun p => (p.1, fun i =>
        ((fun s => enrichedPop α (x p.1 i) (ξ (p.2 i)) (ζ (p.2 i)) (min s (t p.1 i))),
          truncateGenerations n
            (fun s => enrichedPop α (x p.1 i) (ξ (p.2 i)) (ζ (p.2 i)) (t p.1 i + s))))) =
      (P.prod (Measure.infinitePi fun _ : I => μ.prod (Measure.infinitePi fun _ : Ulam => μ))).map
        (fun p => (p.1, fun i =>
          ((fun s => enrichedPop α (x p.1 i) (ξ (p.2 i).1) (ζ (p.2 i).1) (min s (t p.1 i))),
            truncateGenerations n (branchingPopulation α (x p.1 i) ξ ζ (t p.1 i) (p.2 i))))) := by
  let Y (a : A) (i : I) (w : Ω) (s : ℝ≥0) :=
    enrichedPop α (x a i) (ξ w) (ζ w) (min s (t a i))
  let F (a : A) (i : I) (w : Ω) :=
    (Y a i w, truncateGenerations n (fun s => enrichedPop α (x a i) (ξ w) (ζ w) (t a i + s)))
  let G (a : A) (i : I) (p : Ω × (Ulam → Ω)) :=
    (Y a i p.1, truncateGenerations n (branchingPopulation α (x a i) ξ ζ (t a i) p))
  change (P.prod (Measure.infinitePi fun _ : I => μ)).map
      (fun p => (p.1, fun i => F p.1 i (p.2 i))) =
    (P.prod (Measure.infinitePi fun _ : I => μ.prod (Measure.infinitePi fun _ : Ulam => μ))).map
      (fun p => (p.1, fun i => G p.1 i (p.2 i)))
  have heval (i : I) {S : A × Ω → ℝ≥0} (hS : Measurable S) :
      Measurable (fun p : A × Ω => enrichedPop α (x p.1 i) (ξ p.2) (ζ p.2) (S p)) := by
    have hdriver (u : Ulam) : Measurable (fun p : A × Ω => N4.driverPath (hξ.isDriver u) p.2) :=
      (N4.measurable_driverPath (hξ.isDriver u)).comp measurable_snd
    exact measurable_enrichedPop_eval_param (x := fun (p : A × Ω) => x p.1 i)
      (y := fun (p : A × Ω) u => N4.driverPath (hξ.isDriver u) p.2) (l := ζ ∘ Prod.snd)
      ((hx i).comp measurable_fst) hdriver
      (fun u => (hξ.isDriver u).measurable_lifetime.comp measurable_snd) α hS
  have hY (i : I) : Measurable (fun p : A × Ω => Y p.1 i p.2) :=
    Measurable.of_eval fun _ => heval i (measurable_const.min ((ht i).comp measurable_fst))
  have hF (i : I) : Measurable (fun p : A × Ω => F p.1 i p.2) :=
    (hY i).prodMk ((measurable_truncateGenerations n).comp
      (Measurable.of_eval fun _ => heval i (((ht i).comp measurable_fst).add_const _)))
  have hG (i : I) : Measurable (fun p : A × (Ω × (Ulam → Ω)) => G p.1 i p.2) :=
    ((hY i).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      ((measurable_truncateGenerations n).comp (measurable_branchingPopulation_param hξ α
        ((hx i).comp measurable_fst) ((ht i).comp measurable_fst) measurable_snd))
  apply map_prod_infinitePi_congr_rows _ _ _ F G hF hG
  filter_upwards [h] with a ha
  intro i
  let stop (p : Iic (t a i) → Measure (ℝ × ℕ)) (s : ℝ≥0) := p ⟨min s (t a i), min_le_right _ _⟩
  have hstop : Measurable stop := Measurable.of_eval fun s =>
    measurable_pi_apply (⟨min s (t a i), min_le_right _ _⟩ : Iic (t a i))
  let T (p : (Iic (t a i) → Measure (ℝ × ℕ)) × (ℝ≥0 → Measure (ℝ × ℕ))) := (stop p.1, p.2)
  have hT : Measurable T := hstop.prodMap measurable_id
  have hpast : Measurable (enrichedPast α (x a i) ξ ζ (t a i)) :=
    Measurable.of_eval fun s : Iic (t a i) =>
      (measurable_enrichedPop hξ α (x a i)).eval (a := (s : ℝ≥0))
  have hA : Measurable (fun w : Ω => (enrichedPast α (x a i) ξ ζ (t a i) w,
      truncateGenerations n (fun s => enrichedPop α (x a i) (ξ w) (ζ w) (t a i + s)))) :=
    hpast.prodMk
      ((measurable_truncateGenerations n).comp (Measurable.of_eval fun s =>
        (measurable_enrichedPop hξ α (x a i)).eval (a := t a i + s)))
  have hB : Measurable (fun p : Ω × (Ulam → Ω) => (enrichedPast α (x a i) ξ ζ (t a i) p.1,
      truncateGenerations n (branchingPopulation α (x a i) ξ ζ (t a i) p))) :=
    (hpast.comp measurable_fst).prodMk ((measurable_truncateGenerations n).comp
        (measurable_branchingPopulation hξ α (x a i) (t a i)))
  have hi := ha i
  unfold GenerationBranchingLaw at hi
  have he := congrArg (Measure.map T) hi
  rw [Measure.map_map hT hA, Measure.map_map hT hB] at he
  exact he

end GrowthFragmentationMartingales.N6
