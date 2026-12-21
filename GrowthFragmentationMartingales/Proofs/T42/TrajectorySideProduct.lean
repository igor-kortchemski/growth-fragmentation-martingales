/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.PrefixPopulation

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

/-- An arbitrary test of the entire history may be multiplied by finitely
many tests of selected independent rows. The chosen coordinates and the
tests on them can both depend on the history. -/
theorem lintegral_history_selectedRowProduct {A I K E : Type*}
    [MeasurableSpace A] [MeasurableSpace E] [MeasurableSpace K] [MeasurableSingletonClass K]
    [Countable I] [Countable K] (P : Measure A) (M : Measure E) [IsProbabilityMeasure M]
    (S : Finset I) {r : A → I → K} {active : A → I → Prop}
    (hr : ∀ j, Measurable (fun a => r a j))
    (ha : ∀ j, MeasurableSet {a | active a j})
    (hinj : ∀ a, InjOn (r a) {j | active a j})
    {F : I → A × E → ℝ≥0∞} (hF : ∀ j, Measurable (F j))
    (C : I → ℝ≥0∞) {G : A → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ p, G p.1 * ∏ j ∈ S, (open Classical in
      if active p.1 j then F j (p.1, p.2 (r p.1 j)) else C j)
        ∂(P.prod (Measure.infinitePi fun _ : K => M))) =
      ∫⁻ a, G a * ∏ j ∈ S, (open Classical in
        if active a j then ∫⁻ D, F j (a, D) ∂M else C j) ∂P := by
  classical
  let V : Measure (K → E) := Measure.infinitePi fun _ => M
  let D (j : I) (p : A × (K → E)) :=
    if active p.1 j then F j (p.1, p.2 (r p.1 j)) else C j
  have heval : Measurable (fun p : (K → E) × K => p.1 p.2) :=
    measurable_from_prod_countable_left fun k => measurable_pi_apply k
  have hm (j : I) : Measurable (D j) :=
    ((hF j).comp (measurable_fst.prodMk
      (heval.comp (measurable_snd.prodMk ((hr j).comp measurable_fst))))).ite
        (measurable_fst (ha j)) measurable_const
  have hD : Measurable (fun p : A × (K → E) => G p.1 * ∏ j ∈ S, D j p) :=
    (hG.comp measurable_fst).mul (S.measurable_prod fun j _ => hm j)
  change (∫⁻ p, G p.1 * ∏ j ∈ S, D j p ∂(P.prod V)) = _
  rw [lintegral_prod _ hD.aemeasurable]
  apply lintegral_congr
  intro a
  change (∫⁻ d, G a * ∏ j ∈ S, D j (a, d) ∂V) = _
  have hh : Measurable (fun d : K → E => ∏ j ∈ S, D j (a, d)) :=
    S.measurable_prod fun j _ => (hm j).comp (measurable_const.prodMk measurable_id)
  have he : (∫⁻ d, G a * ∏ j ∈ S, D j (a, d) ∂V) =
      G a * ∫⁻ d, ∏ j ∈ S, D j (a, d) ∂V := lintegral_const_mul _ hh
  rw [he]
  congr 1
  exact lintegral_selectedRowProduct M S (hinj a)
    (fun j => (hF j).comp (measurable_const.prodMk measurable_id)) C

end GrowthFragmentationMartingales.N21
