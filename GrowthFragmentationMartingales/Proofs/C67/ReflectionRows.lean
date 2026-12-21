/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.ReflectionCutData
public import GrowthFragmentationMartingales.Proofs.L32.SumRows

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.C67

open N6

/-- Adjoining one independent row to a family indexed by `I` produces
the independent family indexed by `Option I`. -/
theorem measurePreserving_optionRows {I E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p : E × (I → E) => fun i : Option I => i.elim p.1 p.2)
      (ν.prod (Measure.infinitePi fun _ : I => ν))
      (Measure.infinitePi fun _ : Option I => ν) := by
  let U := Measure.infinitePi fun _ : PUnit.{1} => ν
  let V := Measure.infinitePi fun _ : I => ν
  let C (e : E) (_ : PUnit.{1}) := e
  have hm : Measurable C := Measurable.of_eval (fun _ => measurable_id)
  have hc : MeasurePreserving C ν U := by
    refine ⟨hm, ?_⟩
    have hu : U.map (fun p : PUnit.{1} → E => p PUnit.unit) = ν :=
      Measure.infinitePi_map_eval (fun _ : PUnit.{1} => ν) PUnit.unit
    rw [← hu, Measure.map_map hm (measurable_pi_apply _)]
    exact Measure.map_congr (ae_of_all _ fun f => funext (fun i => by cases i; rfl)) |>.trans
      Measure.map_id
  have hs : MeasurePreserving (fun p : (I → E) × (PUnit → E) => Sum.elim p.1 p.2)
      (V.prod U) (Measure.infinitePi fun _ : I ⊕ PUnit => ν) := by
    have hh := measurePreserving_sumRows (I := I) (J := PUnit) ν ν
    rw [show (Sum.elim (fun _ : I => ν) (fun _ : PUnit => ν)) = fun _ => ν by
      funext i; cases i <;> rfl] at hh
    exact hh
  let e := Equiv.optionEquivSumPUnit I
  have he : MeasurePreserving (fun p : (I ⊕ PUnit) → E => p ∘ e)
      (Measure.infinitePi fun _ : I ⊕ PUnit => ν) (Measure.infinitePi fun _ : Option I => ν) :=
    ⟨Measurable.of_eval (fun i => measurable_pi_apply (e i)),
      Measure.map_infinitePi_infinitePi_of_inj e.injective⟩
  have h := he.comp (hs.comp (((MeasurePreserving.id V).prod hc).comp
    (Measure.measurePreserving_swap (μ := ν) (ν := V))))
  convert h using 1
  funext p i
  cases i <;> rfl

/-- Reindex the daughter rows on either side of the marked split and
adjoin the daughter's own row. -/
theorem measurePreserving_reflectionRows (ν : Measure DrivingArray) [IsProbabilityMeasure ν] :
    let N := Measure.infinitePi fun _ : ℕ => ν
    MeasurePreserving (fun p : DrivingArray × (ℕ → DrivingArray) × (ℕ → DrivingArray) =>
      fun i : Option CutDaughter => i.elim p.1 (Sum.elim p.2.1 p.2.2))
      (ν.prod (N.prod N)) (Measure.infinitePi fun _ : Option CutDaughter => ν) := by
  intro N
  have hs : MeasurePreserving
      (fun p : (ℕ → DrivingArray) × (ℕ → DrivingArray) => Sum.elim p.1 p.2)
      (N.prod N) (Measure.infinitePi fun _ : CutDaughter => ν) := by
    have hh := measurePreserving_sumRows (I := ℕ) (J := ℕ) ν ν
    rw [show (Sum.elim (fun _ : ℕ => ν) (fun _ : ℕ => ν)) = fun _ => ν by
      funext i; cases i <;> rfl] at hh
    exact hh
  exact (measurePreserving_optionRows ν).comp ((MeasurePreserving.id ν).prod hs)

/-- Insert the two marked branches at the front of the ordinary branch array. -/
def prependReflectionRows {E : Type*} (p : E × E × (ℕ → E)) : ℕ → E
  | 0 => p.1
  | 1 => p.2.1
  | j + 2 => p.2.2 j

theorem measurePreserving_prependReflectionRows {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] :
    MeasurePreserving (prependReflectionRows (E := E))
      (ν.prod (ν.prod (Measure.infinitePi fun _ : ℕ => ν))) (Measure.infinitePi fun _ : ℕ => ν) := by
  let e : ℕ ≃ Option ℕ :=
    Equiv.natEquivNatSumPUnit.{0}.trans (Equiv.optionEquivSumPUnit ℕ).symm
  have he : MeasurePreserving (fun p : Option ℕ → E => p ∘ e)
      (Measure.infinitePi fun _ : Option ℕ => ν) (Measure.infinitePi fun _ : ℕ => ν) :=
    ⟨Measurable.of_eval (fun i => measurable_pi_apply (e i)),
      Measure.map_infinitePi_infinitePi_of_inj e.injective⟩
  have hc : MeasurePreserving (fun p : E × (ℕ → E) => fun i : ℕ => (e i).elim p.1 p.2)
      (ν.prod (Measure.infinitePi fun _ : ℕ => ν)) (Measure.infinitePi fun _ : ℕ => ν) :=
    he.comp (measurePreserving_optionRows ν)
  have hh := hc.comp ((MeasurePreserving.id ν).prod hc)
  convert hh using 1
  funext p i
  rcases i with _ | _ | i <;> rfl

end GrowthFragmentationMartingales.C67
