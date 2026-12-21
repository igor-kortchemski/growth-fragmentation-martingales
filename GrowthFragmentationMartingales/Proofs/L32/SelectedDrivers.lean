/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.Reindex

public section

open MeasureTheory Set

namespace GrowthFragmentationMartingales.N6

/-- Distinct selected rows of an independent product have the fresh product law,
with any unused positions filled by the same default value on both sides. The
selection may depend measurably on the external parameter. -/
theorem map_prod_select_masked {A E I J : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J]
    (P : Measure A) (ν : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (r : A → I → J) (hr : ∀ i, Measurable (fun a => r a i)) (D : A → I → Prop)
    (hD : ∀ i, MeasurableSet {a | D a i})
    (hinj : ∀ a, InjOn (r a) {i | D a i}) (e : E) :
    (P.prod (Measure.infinitePi fun _ : J => ν)).map
        (fun p => (p.1, fun i => open Classical in if D p.1 i then p.2 (r p.1 i) else e)) =
      (P.prod (Measure.infinitePi fun _ : I => ν)).map
        (fun p => (p.1, fun i => open Classical in if D p.1 i then p.2 i else e)) := by
  classical
  let _ : MeasurableSingletonClass (I ⊕ J) := ⟨fun z => by
    cases z with
    | inl i =>
      rw [← Set.image_singleton]
      exact (measurableSet_singleton i).inl_image
    | inr j =>
      rw [← Set.image_singleton]
      exact (measurableSet_singleton j).inr_image⟩
  let ext (a : A) (i : I) := if D a i then Sum.inr (r a i) else Sum.inl i
  have hm (i : I) : Measurable (fun a => ext a i) :=
    (measurable_inr.comp (hr i)).ite (hD i) measurable_const
  have he (a : A) : Function.Injective (ext a) := by
    intro i j h
    by_cases hi : D a i <;> by_cases hj : D a j
    · exact hinj a hi hj (by simpa [ext, hi, hj] using h)
    · simp [ext, hi, hj] at h
    · simp [ext, hi, hj] at h
    · simpa [ext, hi, hj] using h
  let Q := P.prod (Measure.infinitePi fun _ : I ⊕ J => ν)
  let U (p : A × ((I ⊕ J) → E)) := (p.1, fun i => p.2 (ext p.1 i))
  let V (p : A × ((I ⊕ J) → E)) := (p.1, fun j => p.2 (Sum.inr j))
  let B (p : A × (I → E)) := (p.1, fun i => if D p.1 i then p.2 i else e)
  let C (p : A × (J → E)) := (p.1, fun i => if D p.1 i then p.2 (r p.1 i) else e)
  have hU : Measurable U := by
    have hh : Measurable (fun p : ((I ⊕ J) → E) × (I ⊕ J) => p.1 p.2) :=
      measurable_from_prod_countable_left fun k => measurable_pi_apply k
    exact measurable_fst.prodMk (measurable_pi_iff.mpr fun i => hh.comp
      (measurable_snd.prodMk ((hm i).comp measurable_fst)))
  have hV : Measurable V := measurable_fst.prodMk (measurable_pi_iff.mpr fun j =>
    (measurable_pi_apply (Sum.inr j : I ⊕ J)).comp measurable_snd)
  have hB : Measurable B := measurable_fst.prodMk (measurable_pi_iff.mpr fun i =>
    ((measurable_pi_apply i).comp measurable_snd).ite (measurable_fst (hD i)) measurable_const)
  have hC : Measurable C := by
    have hh : Measurable (fun p : (J → E) × J => p.1 p.2) :=
      measurable_from_prod_countable_left fun j => measurable_pi_apply j
    exact measurable_fst.prodMk (measurable_pi_iff.mpr fun i =>
      (hh.comp (measurable_snd.prodMk ((hr i).comp measurable_fst))).ite
        (measurable_fst (hD i)) measurable_const)
  have hQU : Q.map U = P.prod (Measure.infinitePi fun _ : I => ν) :=
    map_prod_reindex P ν ext hm he
  have hQV : Q.map V = P.prod (Measure.infinitePi fun _ : J => ν) := by
    change Q.map (Prod.map id (fun f j => f (Sum.inr j : I ⊕ J))) = _
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_pi_iff.mpr fun j =>
      measurable_pi_apply (Sum.inr j : I ⊕ J)), Measure.map_id,
      Measure.map_infinitePi_infinitePi_of_inj Sum.inr_injective]
  have hcomp : C ∘ V = B ∘ U := by
    funext p
    apply Prod.ext
    · rfl
    · funext i
      by_cases hi : D p.1 i <;> simp [C, V, B, U, ext, hi]
  change ((P.prod (Measure.infinitePi fun _ : J => ν)).map C) =
    (P.prod (Measure.infinitePi fun _ : I => ν)).map B
  rw [← hQU, ← hQV, Measure.map_map hC hV, Measure.map_map hB hU, hcomp]

end GrowthFragmentationMartingales.N6
