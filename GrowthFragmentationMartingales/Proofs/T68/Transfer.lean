/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace GrowthFragmentationMartingales.T68

/-- A lower bound on the density on a reference window of probability tending
to one is enough to transfer a convergence-in-probability estimate. -/
theorem tendstoInMeasure_of_localized_density {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : ℕ → Measure Ω}
    [∀ p, IsProbabilityMeasure (ν p)] {X : ℕ → Ω → ℝ} {a : ℝ}
    (hm : ∀ p, Measurable (X p)) (href : TendstoInMeasure μ X atTop (fun _ => a))
    (window : ℕ → Set Ω) (hwindow : ∀ p, MeasurableSet (window p))
    (hμ : Tendsto (fun p => μ (window p)ᶜ) atTop (𝓝 0))
    (lower : ℕ → ℝ≥0∞) (hlower : Tendsto lower atTop (𝓝 1))
    (hdensity : ∀ p s, MeasurableSet s → s ⊆ window p → lower p * μ s ≤ ν p s)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    Tendsto (fun p => ν p {w | ε ≤ edist (X p w) a}) atTop (𝓝 0) := by
  let bad (p : ℕ) := {w | ε ≤ edist (X p w) a}
  let good (p : ℕ) := window p ∩ (bad p)ᶜ
  have hb (p : ℕ) : MeasurableSet (bad p) :=
    measurableSet_le measurable_const ((hm p).edist measurable_const)
  have hg (p : ℕ) : MeasurableSet (good p) := (hwindow p).inter (hb p).compl
  have hμbad : Tendsto (fun p => μ (good p)ᶜ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_add] using hμ.add (href ε hε)) (fun _ => bot_le) ?_
    intro p
    change μ (window p ∩ (bad p)ᶜ)ᶜ ≤ μ (window p)ᶜ + μ (bad p)
    rw [compl_inter, compl_compl]
    exact measure_union_le _ _
  have hμgood : Tendsto (fun p => μ (good p)) atTop (𝓝 1) := by
    have H := (ENNReal.tendsto_sub (a := 1) (b := 0) (Or.inl ENNReal.one_ne_top)).comp
      (tendsto_const_nhds.prodMk_nhds hμbad)
    have eq (p : ℕ) : μ (good p) = 1 - μ (good p)ᶜ := by
      rw [← measure_univ (μ := μ), ← measure_compl (hg p).compl (measure_ne_top μ _), compl_compl]
    simpa only [Function.comp_def, tsub_zero, ← eq] using H
  have hνgood : Tendsto (fun p => ν p (good p)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      (fun p => hdensity p (good p) (hg p) inter_subset_left) (fun _ => prob_le_one)
    simpa only [mul_one] using ENNReal.Tendsto.mul hlower (Or.inl one_ne_zero) hμgood (Or.inl one_ne_zero)
  have hsubset (p : ℕ) : bad p ⊆ (good p)ᶜ := fun _ hw hgood => hgood.2 hw
  change Tendsto (fun p => ν p (bad p)) atTop (𝓝 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ => bot_le) (fun p => measure_mono (hsubset p))
  · have H := (ENNReal.tendsto_sub (a := 1) (b := 1) (Or.inl ENNReal.one_ne_top)).comp
      (tendsto_const_nhds.prodMk_nhds hνgood)
    have eq (p : ℕ) : (ν p) (good p)ᶜ = 1 - (ν p) (good p) := by
      rw [measure_compl (hg p) (measure_ne_top (ν p) _), measure_univ]
    simpa only [Function.comp_def, tsub_self, ← eq] using H

/-- On a countable path space a localized lower bound on singleton masses
gives the localized lower bound needed for the transfer theorem. -/
theorem localized_density_of_singletons {Ω : Type*} [Countable Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {μ ν : Measure Ω} {window : Set Ω} {lower : ℝ≥0∞}
    (h : ∀ w ∈ window, lower * μ {w} ≤ ν {w})
    {s : Set Ω} (hs : s ⊆ window) : lower * μ s ≤ ν s := by
  classical
  have he : s = ⋃ w : s, ({w.val} : Set Ω) := by
    ext x
    simp
  have hd : Pairwise (Disjoint on fun w : s => ({w.val} : Set Ω)) := by
    intro w v hwv
    change Disjoint ({w.val} : Set Ω) {v.val}
    rw [Set.disjoint_singleton]
    exact fun h => hwv (Subtype.ext h)
  conv_lhs => rw [he]
  conv_rhs => rw [he]
  rw [measure_iUnion hd (fun _ => measurableSet_singleton _),
    measure_iUnion hd (fun _ => measurableSet_singleton _), ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum (fun w => h w (hs w.property))

end GrowthFragmentationMartingales.T68
