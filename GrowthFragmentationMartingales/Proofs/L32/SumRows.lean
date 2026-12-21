/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Independence.InfinitePi

public section

open MeasureTheory Set

namespace GrowthFragmentationMartingales.N6

/-- Two independent arrays form the product law on their disjoint index sets. -/
theorem measurePreserving_sumRows {I J E : Type*} [MeasurableSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p : (I → E) × (J → E) => Sum.elim p.1 p.2)
      ((Measure.infinitePi fun _ : I => μ).prod (Measure.infinitePi fun _ : J => ν))
      (Measure.infinitePi (Sum.elim (fun _ : I => μ) (fun _ : J => ν))) := by
  let _ (i : I ⊕ J) : IsProbabilityMeasure (Sum.elim (fun _ : I => μ) (fun _ : J => ν) i) := by
    rcases i with i | j
    · exact (inferInstance : IsProbabilityMeasure μ)
    · exact (inferInstance : IsProbabilityMeasure ν)
  let f (p : (I → E) × (J → E)) : I ⊕ J → E := Sum.elim p.1 p.2
  have hf : Measurable f := Measurable.of_eval fun i => by
    cases i with
    | inl i => exact (measurable_pi_apply i).comp measurable_fst
    | inr i => exact (measurable_pi_apply i).comp measurable_snd
  refine ⟨hf, Measure.eq_infinitePi _ ?_⟩
  intro s U hU
  have he : f ⁻¹' (s : Set (I ⊕ J)).pi U =
      ((s.toLeft : Set I).pi fun i => U (Sum.inl i)) ×ˢ
        ((s.toRight : Set J).pi fun j => U (Sum.inr j)) := by
    ext p
    simp only [mem_preimage, mem_pi, mem_prod, Finset.mem_coe, Finset.mem_toLeft,
      Finset.mem_toRight]
    constructor
    · exact fun h => ⟨fun i hi => h (Sum.inl i) hi, fun j hj => h (Sum.inr j) hj⟩
    · rintro ⟨h₁, h₂⟩ (i | j) hij
      · exact h₁ i hij
      · exact h₂ j hij
  rw [Measure.map_apply hf (MeasurableSet.pi s.countable_toSet fun i _ => hU i), he, Measure.prod_prod,
    Measure.infinitePi_pi _ (fun i _ => hU (.inl i)),
    Measure.infinitePi_pi _ (fun j _ => hU (.inr j)),
    Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
  rfl

end GrowthFragmentationMartingales.N6
