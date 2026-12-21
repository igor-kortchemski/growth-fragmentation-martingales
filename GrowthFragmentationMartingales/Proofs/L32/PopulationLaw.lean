/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.GenerationLimit
public import GrowthFragmentationMartingales.Proofs.L32.PopulationMeasurable

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N6

variable {Ω : Type*} [MeasurableSpace Ω]
  {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} {μ : Measure Ω}

/-- The forest on the right-hand side of Lemma 3.2, driven by one independent
copy of the driving family for each living cell. -/
@[expose] noncomputable def branchingPopulation (α x : ℝ) (ξ : Ω → Ulam → Path)
    (ζ : Ω → Ulam → ℝ≥0∞) (t : ℝ≥0) (p : Ω × (Ulam → Ω))
    (s : ℝ≥0) : Measure (ℝ × ℕ) :=
  Measure.sum fun v : Ulam =>
    open Classical in
    if 0 < cellAt α x (ξ p.1) (ζ p.1) v t then
      (enrichedPop α (cellAt α x (ξ p.1) (ζ p.1) v t)
        (ξ (p.2 v)) (ζ (p.2 v)) s).map (shiftGen v.length)
    else 0

/-- The restarted population is measurable jointly with its starting size,
cut time, and both input families. -/
theorem measurable_branchingPopulation_param {A : Type*} [MeasurableSpace A]
    (h : IsCellDriving c ξ ζ μ) (α : ℝ) {x : A → ℝ} {t : A → ℝ≥0}
    {p : A → Ω × (Ulam → Ω)} (hx : Measurable x) (ht : Measurable t) (hp : Measurable p) :
    Measurable (fun a => branchingPopulation α (x a) ξ ζ (t a) (p a)) := by
  classical
  apply Measurable.of_eval
  intro s
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp only [branchingPopulation, Measure.sum_apply _ hS]
  apply Measurable.tsum
  intro v
  let z (a : A) := cellAt α (x a) (ξ (p a).1) (ζ (p a).1) v (t a)
  let w (a : A) := (p a).2 v
  have hz : Measurable z :=
    measurable_cellAt_param (x := x) (y := fun a u => N4.driverPath (h.isDriver u) (p a).1)
      (l := ζ ∘ fun a => (p a).1) hx
      (fun u => (N4.measurable_driverPath (h.isDriver u)).comp hp.fst)
      (fun u => (h.isDriver u).measurable_lifetime.comp hp.fst) α v ht
  have hw : Measurable w := (measurable_pi_apply v).comp hp.snd
  have hpop : Measurable (fun a s => enrichedPop α (z a) (ξ (w a)) (ζ (w a)) s) :=
    measurable_enrichedPop_param (x := z) (y := fun a u => N4.driverPath (h.isDriver u) (w a))
      (l := ζ ∘ w) hz (fun u => (N4.measurable_driverPath (h.isDriver u)).comp hw)
      (fun u => (h.isDriver u).measurable_lifetime.comp hw) α
  have hshift : Measurable (shiftGen v.length) :=
    measurable_fst.prodMk ((measurable_of_countable (fun n : ℕ => n + v.length)).comp measurable_snd)
  let M (a : A) : Measure (ℝ × ℕ) :=
    if 0 < z a then (enrichedPop α (z a) (ξ (w a)) (ζ (w a)) s).map (shiftGen v.length) else 0
  have hM : Measurable M :=
    ((Measure.measurable_map _ hshift).comp (Measurable.eval (a := s) hpop)).ite
      (measurableSet_lt measurable_const hz) measurable_const
  exact (Measure.measurable_coe hS).comp hM

theorem measurable_branchingPopulation (h : IsCellDriving c ξ ζ μ) (α x : ℝ) (t : ℝ≥0) :
    Measurable (branchingPopulation α x ξ ζ t) :=
  measurable_branchingPopulation_param h α measurable_const measurable_const measurable_id

/-- The integral identity of Lemma 3.2 follows from the path-law equalities at
every finite generation cutoff. -/
theorem lintegral_branchingPopulation_of_generation_laws [IsProbabilityMeasure μ]
    (hξ : IsCellDriving c ξ ζ μ) (α x : ℝ) (t : ℝ≥0) (A : Set Ω)
    (h : ∀ n : ℕ,
      (μ.restrict A).map
          (fun w => truncateGenerations n (fun s => enrichedPop α x (ξ w) (ζ w) (t + s))) =
        ((μ.restrict A).prod (Measure.infinitePi fun _ : Ulam => μ)).map
          (fun p => truncateGenerations n (branchingPopulation α x ξ ζ t p)))
    {G : (ℝ≥0 → Measure (ℝ × ℕ)) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ w in A, G (fun s => enrichedPop α x (ξ w) (ζ w) (t + s)) ∂μ =
      ∫⁻ w in A, ∫⁻ w' : Ulam → Ω, G (branchingPopulation α x ξ ζ t (w, w'))
        ∂(Measure.infinitePi fun _ => μ) ∂μ := by
  let F (w : Ω) (s : ℝ≥0) := enrichedPop α x (ξ w) (ζ w) (t + s)
  let N := Measure.infinitePi fun _ : Ulam => μ
  let R := branchingPopulation α x ξ ζ t
  have hF : Measurable F := measurable_pi_iff.mpr fun s =>
    (Measurable.eval (a := t + s) (measurable_enrichedPop hξ α x))
  have hR : Measurable R := measurable_branchingPopulation hξ α x t
  have he : (μ.restrict A).map F = ((μ.restrict A).prod N).map R := by
    apply eq_law_of_truncateGenerations
    intro n
    rw [Measure.map_map (measurable_truncateGenerations n) hF,
      Measure.map_map (measurable_truncateGenerations n) hR]
    exact h n
  change (∫⁻ w in A, G (F w) ∂μ) = ∫⁻ w in A, ∫⁻ w', G (R (w, w')) ∂N ∂μ
  rw [← lintegral_map hG hF, he, lintegral_map hG hR]
  exact lintegral_prod (fun p => G (R p)) (hG.comp hR).aemeasurable

end GrowthFragmentationMartingales.N6
