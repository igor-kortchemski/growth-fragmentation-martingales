/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.CycleLaw
public import GrowthFragmentationMartingales.Proofs.L32.CellRestart

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N17

universe u

/-- Finite ordered tuples in which the first draw is paired with all later draws. -/
@[expose] def CycleTuple (A : Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => A × CycleTuple A n

instance {A : Type*} [MeasurableSpace A] (n : ℕ) : MeasurableSpace (CycleTuple A n) :=
  match n with
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | n + 1 => @Prod.instMeasurableSpace A (CycleTuple A n) _ (instMeasurableSpaceCycleTuple n)

/-- Product law for the successive draws in a finite tuple. -/
@[expose] noncomputable def cycleTupleLaw {A : Type*} [MeasurableSpace A] (ν : Measure A) :
    (n : ℕ) → Measure (CycleTuple A n)
  | 0 => Measure.dirac PUnit.unit
  | n + 1 => ν.prod (cycleTupleLaw ν n)

instance {A : Type u} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν] (n : ℕ) :
    IsProbabilityMeasure (cycleTupleLaw ν n) := by
  induction n with
  | zero =>
      change IsProbabilityMeasure (Measure.dirac (PUnit.unit : PUnit.{u + 1}))
      exact Measure.dirac.isProbabilityMeasure
  | succ n ih =>
      change IsProbabilityMeasure (ν.prod (cycleTupleLaw ν n))
      let := ih
      infer_instance

abbrev CycleMark := ℝ × ℝ≥0∞ × Path

/-- Use each trigger on the residual path left by the preceding split. -/
@[expose] noncomputable def splitDriverCycles : (n : ℕ) →
    DLoc × CycleTuple ℝ n → CycleTuple CycleMark n × DLoc
  | 0 => Prod.swap
  | n + 1 => MeasurableEquiv.prodAssoc.symm ∘
      Prod.map id (splitDriverCycles n) ∘ MeasurableEquiv.prodAssoc ∘
      Prod.map splitDriverCycle id ∘ MeasurableEquiv.prodAssoc.symm

private theorem measurePreserving_prodMap {A B C D : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    {μ : Measure A} {ν : Measure B} [SFinite ν] {σ : Measure C} {τ : Measure D}
    {f : A → C} {g : B → D} (hf : MeasurePreserving f μ σ) (hg : MeasurePreserving g ν τ) :
    MeasurePreserving (Prod.map f g) (μ.prod ν) (σ.prod τ) := by
  refine ⟨hf.measurable.prodMap hg.measurable, ?_⟩
  rw [← Measure.map_prod_map _ _ hf.measurable hg.measurable, hf.map_eq, hg.map_eq]

/-- Successive stopped marks from an actual driver and independent triggers
have the product cycle law, jointly with the independent residual driver. -/
theorem measurePreserving_splitDriverCycles {Ω : Type*} [MeasurableSpace Ω]
    {c : Characteristics} {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) (hdrift : ∀ᵐ w ∂μ, ζ w = ⊤ ∧ Tendsto (y w) atTop atTop)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) :
    let D := μ.map (N4.driverPath hy)
    let M := (μ.prod ν).map (fun p : Ω × ℝ => passageMark p.2 (y p.1))
    MeasurePreserving (splitDriverCycles n) (D.prod (cycleTupleLaw ν n))
      ((cycleTupleLaw M n).prod D) := by
  dsimp only
  let _ := hy.isProbabilityMeasure
  let D := μ.map (N4.driverPath hy)
  let M := (μ.prod ν).map (fun p : Ω × ℝ => passageMark p.2 (y p.1))
  let _ : IsProbabilityMeasure D :=
    (Measure.isProbabilityMeasure_map_iff (N4.measurable_driverPath hy).aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_passageMark_dloc measurable_snd
        ((N4.measurable_driverPath hy).comp measurable_fst)).aemeasurable).2 inferInstance
  change MeasurePreserving (splitDriverCycles n) (D.prod (cycleTupleLaw ν n))
    ((cycleTupleLaw M n).prod D)
  induction n with
  | zero =>
      change MeasurePreserving Prod.swap (D.prod (Measure.dirac (PUnit.unit : PUnit)))
        ((Measure.dirac (PUnit.unit : PUnit)).prod D)
      exact Measure.measurePreserving_swap
  | succ n ih =>
      have h₁ := (measurePreserving_prodAssoc D ν (cycleTupleLaw ν n)).symm
        MeasurableEquiv.prodAssoc
      have h₂ := measurePreserving_prodMap (measurePreserving_splitDriverCycle hy hdrift ν)
        (MeasurePreserving.id (cycleTupleLaw ν n))
      have h₃ := measurePreserving_prodAssoc M D (cycleTupleLaw ν n)
      have h₄ := measurePreserving_prodMap (MeasurePreserving.id M) ih
      have h₅ := (measurePreserving_prodAssoc M (cycleTupleLaw M n) D).symm
        MeasurableEquiv.prodAssoc
      rw [splitDriverCycles, cycleTupleLaw, cycleTupleLaw]
      exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

/-- The stopped mark and the residual driver determine the original path
pointwise, including at the split time. -/
theorem splitDriverCycle_reconstruct (p : DLoc × ℝ) (t : ℝ≥0) :
    let m := (splitDriverCycle p).1
    let T := m.2.1.toNNReal
    p.1.1 t = if t ≤ T then m.2.2 t
      else markTerminalValue m + (splitDriverCycle p).2.1 (t - T) := by
  dsimp only [splitDriverCycle, passageMark]
  let T := (upperPassage p.2 p.1.1).toNNReal
  change p.1.1 t = if t ≤ T then p.1.1 (min t T)
    else markTerminalValue (passageMark p.2 p.1.1) + (DLoc.shift T p.1).1 (t - T)
  split_ifs with h
  · rw [min_eq_left h]
  · rw [markTerminalValue_passageMark]
    change p.1.1 t = p.1.1 T + (p.1.1 (T + (t - T)) - p.1.1 T)
    rw [add_tsub_cancel_of_le (le_of_not_ge h)]
    ring


/-- At the physical time of the cycle boundary, the positive-start cell
restarts with the residual driver and the mass encoded by the terminal mark. -/
theorem cellProcess_restart_splitDriverCycle {α x : ℝ} (hx : 0 < x)
    (p : DLoc × ℝ) (s : ℝ≥0) :
    let m := (splitDriverCycle p).1
    let T := m.2.1.toNNReal
    cellProcess α x p.1.1 ⊤ (N5.eventTime α x p.1.1 T + s) =
      cellProcess α (x * Real.exp (markTerminalValue m)) (splitDriverCycle p).2.1 ⊤ s := by
  let T := (upperPassage p.2 p.1.1).toNNReal
  change cellProcess α x p.1.1 ⊤ (N5.eventTime α x p.1.1 T + s) =
    cellProcess α (x * Real.exp (markTerminalValue (passageMark p.2 p.1.1))) (DLoc.shift T p.1).1 ⊤ s
  rw [markTerminalValue_passageMark]
  have h := N6.cellProcess_restart_eventTime (α := α) (ζ := ⊤) p.1.2 hx (a := T) ENNReal.coe_lt_top s
  rw [ENNReal.top_sub_coe] at h
  have he : (DLoc.shift T p.1).1 =
      PlanarMapsGrowthFragmentations.TailAtomless.futurePath p.1.1 T := by
    funext t
    rfl
  rw [he]
  exact h

end GrowthFragmentationMartingales.N17
