/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P41.GenHistory
public import GrowthFragmentationMartingales.Proofs.L32.SumRows

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N20

open N6

/-- Resampling one coordinate of an independent array preserves its law. -/
theorem measurePreserving_update_row {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] (j : ℕ) :
    MeasurePreserving (fun p : (ℕ → E) × E => Function.update p.1 j p.2)
      ((Measure.infinitePi fun _ : ℕ => ν).prod ν) (Measure.infinitePi fun _ : ℕ => ν) := by
  let N := Measure.infinitePi fun _ : ℕ => ν
  let U := Measure.infinitePi fun _ : Unit => ν
  let e (i : ℕ) : ℕ ⊕ Unit := if i = j then .inr () else .inl i
  have he : Function.Injective e := by
    intro a b hab
    by_cases ha : a = j <;> by_cases hb : b = j <;> simp_all [e]
  let W (p : (ℕ → E) × (Unit → E)) := (p.1, p.2 ())
  have hW : Measurable W := measurable_fst.prodMk ((measurable_pi_apply ()).comp measurable_snd)
  have hWlaw : (N.prod U).map W = N.prod ν := by
    change (N.prod U).map (Prod.map id (fun f => f ())) = _
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply ()), Measure.map_id,
      Measure.infinitePi_map_eval]
  let R (p : (ℕ → E) × E) := Function.update p.1 j p.2
  have hR : Measurable R := Measurable.of_eval fun i => by
    by_cases hi : i = j
    · simpa [R, hi] using (measurable_snd : Measurable (Prod.snd : (ℕ → E) × E → E))
    · simp only [R, Function.update_of_ne hi]
      exact (measurable_pi_apply i).comp measurable_fst
  refine ⟨hR, ?_⟩
  rw [← hWlaw, Measure.map_map hR hW]
  let V (p : (ℕ → E) × (Unit → E)) := Sum.elim p.1 p.2
  have hV : MeasurePreserving V (N.prod U) (Measure.infinitePi fun _ : ℕ ⊕ Unit => ν) := by
    simpa only [show Sum.elim (fun _ : ℕ => ν) (fun _ : Unit => ν) = fun _ => ν from
      funext fun i => by cases i <;> rfl] using measurePreserving_sumRows (I := ℕ) (J := Unit) ν ν
  have hcomp : R ∘ W = (fun f : ℕ ⊕ Unit → E => f ∘ e) ∘ V := by
    funext p i
    by_cases hi : i = j <;> simp [R, W, V, e, hi, Function.comp_def]
  have hEval : Measurable (fun f : ℕ ⊕ Unit → E => f ∘ e) :=
    Measurable.of_eval fun i => measurable_pi_apply (e i)
  rw [hcomp, ← Measure.map_map hEval hV.measurable, hV.map_eq]
  exact Measure.map_infinitePi_infinitePi_of_inj he

theorem lintegral_update_row {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (j : ℕ) {F : (ℕ → E) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ D, F D ∂Measure.infinitePi (fun _ : ℕ => ν)) =
      ∫⁻ D, ∫⁻ U, F (Function.update D j U) ∂ν ∂Measure.infinitePi (fun _ : ℕ => ν) := by
  have h := measurePreserving_update_row ν j
  rw [← h.lintegral_comp hF]
  exact lintegral_prod (fun p => F (Function.update p.1 j p.2)) (hF.comp h.measurable).aemeasurable

/-- The observed history of a root driver assembled together with its daughter rows. -/
noncomputable def cutPast (α x : ℝ) (t : ℝ≥0) (d : KilledDriver)
    (D : ℕ → DrivingArray) (s : Iic t) : Measure (ℝ × ℕ) :=
  let X := motherPath α x d
  assemblePopulation α (negJumpTime X) (negJumpSize X) D (X s) s

theorem measurable_cutPast {A : Type*} [MeasurableSpace A] {x : A → ℝ}
    {d : A → KilledDriver} {D : A → ℕ → DrivingArray}
    (hx : Measurable x) (hd : Measurable d) (hD : Measurable D) (α : ℝ) (t : ℝ≥0) :
    Measurable (fun a => cutPast α (x a) t (d a) (D a)) := by
  have hr (j : ℕ) := measurable_ranked_cellProcess hx hd.fst hd.snd α j
  exact Measurable.of_eval fun s => measurable_assemblePopulation
    (fun j => (hr j).1) (fun j => (hr j).2) (fun j => hD.eval (a := j))
    (measurable_cellProcess_eval hx hd.fst hd.snd measurable_const α) measurable_const α

/-- Replacing a daughter born after the cut has no effect on the observed history. -/
theorem cutPast_update_future (α x : ℝ) (t : ℝ≥0) (d : KilledDriver) (D : ℕ → DrivingArray)
    (j : ℕ) (U : DrivingArray) (hj : (t : ℝ≥0∞) < negJumpTime (motherPath α x d) j) :
    cutPast α x t d (Function.update D j U) = cutPast α x t d D := by
  funext s
  simp only [cutPast, assemblePopulation]
  congr 1
  apply Measure.sum_congr
  intro i
  by_cases hi : i = j
  · subst i
    have hs : (s.1 : ℝ≥0∞) < negJumpTime (motherPath α x d) j :=
      (ENNReal.coe_le_coe.mpr s.2).trans_lt hj
    simp [daughterContribution, hs.not_ge]
  · rw [Function.update_of_ne hi]

/-- The contribution of a single daughter row to the past can be supplied as a history
in the daughter's age, independently of her other driver data. -/
noncomputable def replaceDaughterPast (α x : ℝ) (t : ℝ≥0) (d : KilledDriver)
    (D : ℕ → DrivingArray) (j : ℕ)
    (H : Iic (t - (negJumpTime (motherPath α x d) j).toNNReal) → Measure (ℝ × ℕ))
    (s : Iic t) : Measure (ℝ × ℕ) :=
  let X := motherPath α x d
  rootAtom (X s) + Measure.sum fun i : ℕ =>
    if i = j then
      if negJumpTime X j ≤ (s.1 : ℝ≥0∞) then
        (H ⟨s.1 - (negJumpTime X j).toNNReal, tsub_le_tsub_right (show (s : ℝ≥0) ≤ t from s.2) (negJumpTime X j).toNNReal⟩).map (shiftGen 1) else 0
    else daughterContribution α (negJumpTime X i) (negJumpSize X i) (D i) s

theorem measurable_replaceDaughterPast (α x : ℝ) (t : ℝ≥0) (d : KilledDriver)
    (D : ℕ → DrivingArray) (j : ℕ) : Measurable (replaceDaughterPast α x t d D j) := by
  classical
  apply Measurable.of_eval
  intro s
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp only [replaceDaughterPast, Measure.add_apply, Measure.sum_apply _ hS]
  apply Measurable.add measurable_const
  apply Measurable.tsum
  intro i
  by_cases hi : i = j
  · subst i
    by_cases hb : negJumpTime (motherPath α x d) j ≤ (s.1 : ℝ≥0∞)
    · simp only [ite_true, hb]
      exact (Measure.measurable_coe hS).comp ((Measure.measurable_map _ (measurable_shiftGen 1)).comp
        (measurable_pi_apply _))
    · simp [hb]
  · simp [hi]

theorem replaceDaughterPast_eq (α x : ℝ) (t : ℝ≥0) (d : KilledDriver)
    (D : ℕ → DrivingArray) (j : ℕ) (U : DrivingArray) :
    replaceDaughterPast α x t d D j (fun s => enrichedPop α (negJumpSize (motherPath α x d) j)
      (fun u => (U u).1.1) (fun u => (U u).2) s) = cutPast α x t d (Function.update D j U) := by
  funext s
  simp only [replaceDaughterPast, cutPast, assemblePopulation]
  congr 1
  apply Measure.sum_congr
  intro i
  by_cases hi : i = j
  · subst i
    simp only [ite_true, Function.update_self, daughterContribution]
  · simp [hi]

end GrowthFragmentationMartingales.N20
