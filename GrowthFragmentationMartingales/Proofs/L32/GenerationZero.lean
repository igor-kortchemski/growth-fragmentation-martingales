/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.RootBranching
public import GrowthFragmentationMartingales.Proofs.L32.PopulationLaw
public import GrowthFragmentationMartingales.Proofs.L32.TimeZero

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N6

private def generationZero : Set (ℝ × ℕ) := {p | p.2 = 0}

private theorem measurableSet_generationZero : MeasurableSet generationZero :=
  measurableSet_eq_fun measurable_snd measurable_const

private theorem restrict_rootAtom (z : ℝ) : (rootAtom z).restrict generationZero = rootAtom z := by
  classical
  by_cases hz : 0 < z
  · rw [rootAtom, ite_eq_left hz, restrict_dirac' measurableSet_generationZero]
    simp [generationZero]
  · simp [rootAtom, hz]

private theorem restrict_shiftGen_pos {n : ℕ} (hn : 0 < n) (M : Measure (ℝ × ℕ)) :
    (M.map (shiftGen n)).restrict generationZero = 0 := by
  have hm : Measurable (shiftGen n) :=
    measurable_fst.prodMk ((measurable_of_countable (fun k : ℕ => k + n)).comp measurable_snd)
  ext S hS
  rw [Measure.restrict_apply hS, Measure.map_apply hm (hS.inter measurableSet_generationZero)]
  have he : shiftGen n ⁻¹' (S ∩ generationZero) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hh : p.2 + n = 0 := hp.2
    omega
  simp only [he, measure_empty, Measure.coe_zero, Pi.zero_apply]

/-- At generation zero only the root can contribute to the population. -/
theorem truncateGenerations_zero_enrichedPop (α x : ℝ) (Y : Ulam → Path) (L : Ulam → ℝ≥0∞)
    (t s : ℝ≥0) :
    truncateGenerations 0 (fun u => enrichedPop α x Y L (t + u)) s =
      rootAtom (cellProcess α x (Y []) (L []) (t + s)) := by
  classical
  rw [truncateGenerations_zero_apply, enrichedPop_firstGeneration, Measure.restrict_add]
  change (rootAtom (cellProcess α x (Y []) (L []) (t + s))).restrict generationZero +
    (Measure.sum _).restrict generationZero = _
  rw [restrict_rootAtom, Measure.restrict_sum _ measurableSet_generationZero]
  suffices hh : Measure.sum _ = 0 by rw [hh, add_zero]
  apply Measure.sum_eq_zero.mpr
  intro j
  dsimp only
  split_ifs
  · exact restrict_shiftGen_pos Nat.one_pos _
  · exact Measure.restrict_zero _

variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
private theorem truncateGenerations_zero_branchingPopulation
    (α x : ℝ) (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞) (t : ℝ≥0)
    (p : Ω × (Ulam → Ω)) (s : ℝ≥0) :
    truncateGenerations 0 (branchingPopulation α x ξ ζ t p) s =
      rootAtom (cellProcess α (cellProcess α x (ξ p.1 []) (ζ p.1 []) t)
        (ξ (p.2 []) []) (ζ (p.2 []) []) s) := by
  classical
  rw [truncateGenerations_zero_apply, branchingPopulation]
  change (Measure.sum _).restrict generationZero = _
  rw [Measure.restrict_sum _ measurableSet_generationZero, sum_only_root]
  · have he : cellAt α x (ξ p.1) (ζ p.1) [] t = cellProcess α x (ξ p.1 []) (ζ p.1 []) t := by
      simp [cellAt, birthTime, cell]
    rw [he]
    split_ifs with h
    · have hshift : shiftGen 0 = id := by funext p; simp [shiftGen]
      simp only [List.length_nil, hshift, Measure.map_id]
      have hzero := truncateGenerations_zero_enrichedPop α
        (cellProcess α x (ξ p.1 []) (ζ p.1 []) t) (ξ (p.2 [])) (ζ (p.2 [])) 0 s
      rw [truncateGenerations_zero_apply, zero_add] at hzero
      exact hzero
    · rw [Measure.restrict_zero]
      have hz : cellProcess α (cellProcess α x (ξ p.1 []) (ζ p.1 []) t)
          (ξ (p.2 []) []) (ζ (p.2 []) []) s = 0 := by
        rw [cellProcess, ite_eq_right (not_and_of_not_left _ h)]
      simp [hz, rootAtom]
  · intro j u
    split_ifs
    · exact restrict_shiftGen_pos (by simp) _
    · exact Measure.restrict_zero _

variable {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- The finite-generation law required by Lemma 3.2 at cutoff zero, with
conditioning on the whole enriched past at an arbitrary physical time. -/
theorem map_generationZero_branchingPopulation [IsProbabilityMeasure μ]
    (hξ : IsCellDriving c ξ ζ μ) {α x q : ℝ} (hx : 0 < x)
    (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) (t : ℝ≥0)
    {A : Set Ω} (hA : MeasurableSet[enrichedFiltration α x ξ ζ t] A) :
    (μ.restrict A).map (fun w => truncateGenerations 0 (fun s => enrichedPop α x (ξ w) (ζ w) (t + s))) =
      ((μ.restrict A).prod (Measure.infinitePi fun _ : Ulam => μ)).map
        (fun p => truncateGenerations 0 (branchingPopulation α x ξ ζ t p)) := by
  apply Measure.ext_of_lintegral
  intro G hG
  let F (w : Ω) (s : ℝ≥0) := enrichedPop α x (ξ w) (ζ w) (t + s)
  let R := branchingPopulation α x ξ ζ t
  let ν := Measure.infinitePi fun _ : Ulam => μ
  have hF : Measurable F := Measurable.of_eval fun s =>
    Measurable.eval (a := t + s) (measurable_enrichedPop hξ α x)
  have hR : Measurable R := measurable_branchingPopulation hξ α x t
  have hZ := measurable_truncateGenerations 0
  let G₀ (f : Path) := G (fun s => rootAtom (f s))
  have hG₀ : Measurable G₀ := hG.comp (Measurable.of_eval fun s =>
    measurable_rootAtom.comp (measurable_pi_apply s))
  change (∫⁻ p, G p ∂(μ.restrict A).map (truncateGenerations 0 ∘ F)) =
    ∫⁻ p, G p ∂((μ.restrict A).prod ν).map (truncateGenerations 0 ∘ R)
  rw [lintegral_map hG (hZ.comp hF), lintegral_map hG (hZ.comp hR)]
  have hp : (∫⁻ p, G (truncateGenerations 0 (R p)) ∂(μ.restrict A).prod ν) =
      ∫⁻ w in A, ∫⁻ w', G (truncateGenerations 0 (R (w, w'))) ∂ν ∂μ :=
    lintegral_prod _ (hG.comp (hZ.comp hR)).aemeasurable
  change (∫⁻ w in A, G (truncateGenerations 0 (F w)) ∂μ) =
    ∫⁻ p, G (truncateGenerations 0 (R p)) ∂(μ.restrict A).prod ν
  rw [hp]
  calc
    _ = ∫⁻ w in A, G₀ (fun s => cellProcess α x (ξ w []) (ζ w []) (t + s)) ∂μ := by
      apply lintegral_congr
      intro w
      exact congrArg G (funext fun s => truncateGenerations_zero_enrichedPop α x (ξ w) (ζ w) t s)
    _ = ∫⁻ w in A, ∫⁻ w', G₀ (cellProcess α (cellProcess α x (ξ w []) (ζ w []) t)
        (ξ w' []) (ζ w' [])) ∂μ ∂μ :=
      lintegral_rootFuture_cond_enrichedPast hξ hx hq hneg t hA hG₀
    _ = _ := by
      apply lintegral_congr
      intro w
      let g (w' : Ω) := G₀ (cellProcess α (cellProcess α x (ξ w []) (ζ w []) t)
        (ξ w' []) (ζ w' []))
      have hg : Measurable g := hG₀.comp (Measurable.of_eval fun s => measurable_cellProcess_eval
        measurable_const (N4.measurable_driverPath (hξ.isDriver []))
        (hξ.isDriver []).measurable_lifetime measurable_const α)
      have hh := (measurePreserving_eval_infinitePi (fun _ : Ulam => μ) []).lintegral_comp hg
      change (∫⁻ w', g w' ∂μ) = _
      rw [← hh]
      apply lintegral_congr
      intro w'
      exact (congrArg G (funext fun s =>
        truncateGenerations_zero_branchingPopulation α x ξ ζ t (w, w') s)).symm

end GrowthFragmentationMartingales.N6
