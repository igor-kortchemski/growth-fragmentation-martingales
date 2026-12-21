/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.WatchedMass
public import GrowthFragmentationMartingales.Proofs.T68.WindowTolerance

public section

open Filter MeasureTheory ProbabilityTheory Set PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68

/-- Apply the prefix transfer using null-measurable portions of the actual
watched fibres. Outside their union the auxiliary prefix is all cemetery.
The same domination shows that the omitted mass vanishes. -/
theorem tendsto_watchedTurn_of_atom_cores {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : ℕ → Ω → ℤ × Bool) (hm : ∀ i, Measurable (Z i))
    (hind : Pairwise fun i j => IndepFun (Z i) (Z j) μ)
    (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hLaw : ∀ k b, (μ.map (Z 0)).real {(k, b)} = stepLaw q γ k / 2)
    {U : Type*} [MeasurableSpace U] (ν : ℕ → Measure U) [∀ p, IsProbabilityMeasure (ν p)]
    (watch : ∀ p, U → TurnPrefix p) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hw : Tendsto (fun p => μ (referenceTurnPrefix Z p ⁻¹' (turnWindow (δ p) p)ᶜ)) atTop (𝓝 0))
    (W : ℕ → ℝ)
    (hW : ∀ k : ℕ → ℕ, Tendsto (fun p : ℕ => (k p : ℝ) / p) atTop (𝓝 1) →
      Tendsto (fun p : ℕ => W (k p) / W p) atTop (𝓝 1))
    (hcore : ∀ p w, w ∈ turnWindow (δ p) p →
      ∃ S : Set U, NullMeasurableSet S (ν p) ∧ S ⊆ watch p ⁻¹' {w} ∧
        ENNReal.ofReal (W (prefixPerimeter w (2*p)) / W p) *
          μ (referenceTurnPrefix Z p ⁻¹' {w}) ≤ ν p S)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun p => ν p {u | ε ≤ edist ((prefixTurnTime (watch p u) : ℝ) / p)
      (2 / aq q γ)}) atTop (𝓝 0) ∧
      Tendsto (fun p => ν p (watch p ⁻¹' (turnWindow (δ p) p)ᶜ)) atTop (𝓝 0) := by
  classical
  let win (p : ℕ) := turnWindow (δ p) p
  let S (p : ℕ) (w : TurnPrefix p) : Set U :=
    if h : w ∈ win p then (hcore p w h).choose else ∅
  have hS (p : ℕ) (w : TurnPrefix p) : NullMeasurableSet (S p w) (ν p) ∧
      S p w ⊆ watch p ⁻¹' {w} := by
    by_cases h : w ∈ win p
    · simp only [S, dite_eq_left h]
      exact ⟨(hcore p w h).choose_spec.1, (hcore p w h).choose_spec.2.1⟩
    · simp only [S, dite_eq_right h]
      exact ⟨MeasurableSet.empty.nullMeasurableSet, empty_subset _⟩
  let G (p : ℕ) := ⋃ w, S p w
  have hG (p : ℕ) : NullMeasurableSet (G p) (ν p) :=
    .iUnion fun w => (hS p w).1
  let dead (p : ℕ) : TurnPrefix p := fun _ => none
  have hdead (p : ℕ) : dead p ∉ win p := by
    intro h
    have H := h.2.1 ⟨0, by have := h.1; omega⟩
    simp [dead] at H
  let f (p : ℕ) (u : U) : TurnPrefix p := if u ∈ G p then watch p u else dead p
  have onG (p : ℕ) (u : U) (hu : u ∈ G p) : f p u = watch p u := ite_eq_left hu
  have hfibre (p : ℕ) (w : TurnPrefix p) :
      f p ⁻¹' {w} = S p w ∪ (if w = dead p then (G p)ᶜ else ∅) := by
    ext u
    by_cases hu : u ∈ G p
    · have hiff : watch p u = w ↔ u ∈ S p w := by
        constructor
        · intro he
          obtain ⟨y, hy⟩ := mem_iUnion.mp hu
          have hh : watch p u = y := (hS p y).2 hy
          rwa [he.symm.trans hh]
        · intro hh
          exact (hS p w).2 hh
      rw [mem_preimage, mem_singleton_iff, onG p u hu, hiff]
      by_cases hw' : w = dead p <;> simp only [hw', ite_true, ite_false, mem_union, mem_compl_iff,
        hu, not_true_eq_false, mem_empty_iff_false, or_false]
    · have hh : u ∉ S p w := fun hs => hu (mem_iUnion.mpr ⟨w, hs⟩)
      by_cases hw' : w = dead p <;>
        simp [f, hu, hh, hw', eq_comm]
  have hfm (p : ℕ) : AEMeasurable (f p) (ν p) := by
    apply aemeasurable_to_countable'
    intro w
    rw [hfibre]
    exact (hS p w).1.union (by split; exact (hG p).compl; exact MeasurableSet.empty.nullMeasurableSet)
  let ξ (p : ℕ) := (ν p).map (f p)
  let : ∀ p, IsProbabilityMeasure (ξ p) :=
    fun p => (Measure.isProbabilityMeasure_map_iff (hfm p)).2 inferInstance
  have hmap (p : ℕ) (s : Set (TurnPrefix p)) : ξ p s = ν p (f p ⁻¹' s) :=
    Measure.map_apply_of_aemeasurable (hfm p) s.to_countable.measurableSet
  have hatom (p : ℕ) (w : TurnPrefix p) (h : w ∈ win p) :
      ENNReal.ofReal (W (prefixPerimeter w (2*p)) / W p) *
        μ (referenceTurnPrefix Z p ⁻¹' {w}) ≤ ξ p {w} := by
    have hn : w ≠ dead p := fun he => hdead p (he ▸ h)
    rw [hmap, hfibre, ite_eq_right hn, union_empty]
    simpa only [S, dite_eq_left h] using (hcore p w h).choose_spec.2.2
  have hend (p : ℕ) (w : TurnPrefix p) (h : w ∈ win p) :
      |(prefixPerimeter w (2*p) : ℝ) / p - 1| ≤ δ p := h.2.2.2 _ le_rfl
  have hbad := tendsto_prefixTurn_of_endpoint_atoms hq hθ Z hm hind hid hLaw ξ win
    (fun p w => prefixPerimeter w (2*p)) hw δ hδ hend W hW hatom hε
  obtain ⟨lower, hlower, hl⟩ := exists_lower_endpoint_ratio W hW δ hδ
  let ρ (p : ℕ) := μ.map (referenceTurnPrefix Z p)
  have hrm (p : ℕ) : Measurable (referenceTurnPrefix Z p) :=
    measurable_pi_iff.mpr fun i => (measurable_of_countable (fun z =>
      some (OrientedStep.ofReference z))).comp (hm i)
  let : ∀ p, IsProbabilityMeasure (ρ p) :=
    fun p => (Measure.isProbabilityMeasure_map_iff (hrm p).aemeasurable).2 inferInstance
  have hr (p : ℕ) (s : Set (TurnPrefix p)) : ρ p s = μ (referenceTurnPrefix Z p ⁻¹' s) :=
    Measure.map_apply (hrm p) s.to_countable.measurableSet
  have hcomp := tendsto_bad_of_prefix_singletons ρ ξ win (fun p => (win p)ᶜ)
    (by simpa only [hr] using hw) (by simpa only [hr] using hw) lower hlower (by
      intro p w h
      rw [hr]
      exact (mul_le_mul_of_nonneg_right (hl p _ (hend p w h)) bot_le).trans (hatom p w h))
  have hmiss : Tendsto (fun p => ν p (G p)ᶜ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcomp (fun _ => bot_le) ?_
    intro p
    change ν p (G p)ᶜ ≤ ξ p (win p)ᶜ
    rw [hmap]
    apply measure_mono
    intro u hu
    change f p u ∉ win p
    rw [show f p u = dead p from ite_eq_right hu]
    exact hdead p
  constructor
  · have hsum := hmiss.add hbad
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => bot_le) ?_
    intro p
    dsimp only
    rw [hmap]
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro u hu
    by_cases hg : u ∈ G p
    · exact Or.inr (by simpa only [mem_preimage, mem_ofPred_eq, onG p u hg] using hu)
    · exact Or.inl hg
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmiss (fun _ => bot_le) ?_
    intro p
    apply measure_mono
    intro u hu hgu
    obtain ⟨w, hw'⟩ := mem_iUnion.mp hgu
    have H : watch p u = w := (hS p w).2 hw'
    change watch p u ∉ win p at hu
    by_cases hw'' : w ∈ win p
    · exact hu (H.symm ▸ hw'')
    · have hEmpty : S p w = ∅ := by simp only [S, dite_eq_right hw'']
      exact (Set.notMem_empty u) (hEmpty ▸ hw')

end GrowthFragmentationMartingales.T68
