/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.LabelIndexObservation

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

local instance populationObservationUlamMeasurable : MeasurableSpace Ulam := ⊤
local instance populationObservationUlamSingleton : MeasurableSingletonClass Ulam := ⟨fun _ => trivial⟩

/-- Recover absolute birth times from the ranked relative ages of cell
paths. -/
@[expose] noncomputable def observedBirthTime (B : ℕ → Path → ℝ≥0∞)
    (X : Ulam → Path) : Ulam → ℝ≥0∞
  | [] => 0
  | j :: u => observedBirthTime B X u + B j (X u)

theorem measurable_observedBirthTime (B : ℕ → Path → ℝ≥0∞) (hB : ∀ j, Measurable (B j))
    (u : Ulam) : Measurable (fun X => observedBirthTime B X u) := by
  induction u with
  | nil => exact measurable_const
  | cons j u ih => exact ih.add ((hB j).comp (measurable_pi_apply u))

theorem observedBirthTime_eq_birthTime {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    (B : ℕ → Path → ℝ≥0∞)
    (hB : ∀ u j, B j (cell α x y ζ u) = negJumpTime (cell α x y ζ u) j) (u : Ulam) :
    observedBirthTime B (cell α x y ζ) u = birthTime α x y ζ u := by
  induction u with
  | nil => rfl
  | cons j u ih => simp only [observedBirthTime, birthTime, ih, hB]

/-- Recover a cell's position at an absolute time on the observation space. -/
@[expose] noncomputable def observedCellAt (B : ℕ → Path → ℝ≥0∞) (E : Path × ℝ≥0 → ℝ)
    (X : Ulam → Path) (u : Ulam) (t : ℝ≥0) : ℝ :=
  if observedBirthTime B X u ≤ (t : ℝ≥0∞) then
    E (X u, t - (observedBirthTime B X u).toNNReal) else 0

theorem measurable_observedCellAt {B : ℕ → Path → ℝ≥0∞} (hB : ∀ j, Measurable (B j))
    {E : Path × ℝ≥0 → ℝ} (hE : Measurable E) (u : Ulam) :
    Measurable (fun p : (Ulam → Path) × ℝ≥0 => observedCellAt B E p.1 u p.2) := by
  have hb : Measurable (fun p : (Ulam → Path) × ℝ≥0 => observedBirthTime B p.1 u) :=
    (measurable_observedBirthTime B hB u).comp measurable_fst
  exact (hE.comp (((measurable_pi_apply u).comp measurable_fst).prodMk
    (measurable_snd.sub hb.ennreal_toNNReal))).ite
    (measurableSet_le hb (measurable_coe_nnreal_ennreal.comp measurable_snd)) measurable_const

theorem observedCellAt_eq_cellAt {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    (B : ℕ → Path → ℝ≥0∞) (E : Path × ℝ≥0 → ℝ)
    (hB : ∀ u j, B j (cell α x y ζ u) = negJumpTime (cell α x y ζ u) j)
    (hE : ∀ u t, E (cell α x y ζ u, t) = cell α x y ζ u t) (u : Ulam) (t : ℝ≥0) :
    observedCellAt B E (cell α x y ζ) u t = cellAt α x y ζ u t := by
  rw [observedCellAt, cellAt, observedBirthTime_eq_birthTime B hB, hE]

/-- Contribution of one observed cell at its measured mass. -/
@[expose] noncomputable def observedAtom (z : ℝ) : Measure ℝ :=
  if 0 < z then Measure.dirac z else 0

theorem measurable_observedAtom : Measurable observedAtom :=
  Measure.measurable_dirac.ite (measurableSet_lt measurable_const measurable_id) measurable_const

/-- Measure of the cells with the given suffix, constructed on path
observations. -/
@[expose] noncomputable def observedSubtreePop (B : ℕ → Path → ℝ≥0∞) (E : Path × ℝ≥0 → ℝ)
    (X : Ulam → Path) (u : Ulam) (t : ℝ≥0) : Measure ℝ :=
  Measure.sum fun v : {v : Ulam // u <:+ v} => observedAtom (observedCellAt B E X v t)

theorem measurable_observedSubtreePop {B : ℕ → Path → ℝ≥0∞} (hB : ∀ j, Measurable (B j))
    {E : Path × ℝ≥0 → ℝ} (hE : Measurable E) :
    Measurable (fun p : ((Ulam → Path) × ℝ≥0) × Ulam => observedSubtreePop B E p.1.1 p.2 p.1.2) := by
  apply measurable_from_prod_countable_left
  intro u
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp only [observedSubtreePop, Measure.sum_apply _ hS]
  exact Measurable.tsum fun v => (Measure.measurable_coe hS).comp
    (measurable_observedAtom.comp (measurable_observedCellAt hB hE v))

theorem observedSubtreePop_eq_subtreePop {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    (B : ℕ → Path → ℝ≥0∞) (E : Path × ℝ≥0 → ℝ)
    (hB : ∀ u j, B j (cell α x y ζ u) = negJumpTime (cell α x y ζ u) j)
    (hE : ∀ u t, E (cell α x y ζ u, t) = cell α x y ζ u t) (u : Ulam) (t : ℝ≥0) :
    observedSubtreePop B E (cell α x y ζ) u t = subtreePop α x y ζ u t := by
  unfold observedSubtreePop subtreePop
  congr 1
  funext v
  rw [observedCellAt_eq_cellAt B E hB hE, observedAtom]

/-- The measured side of the tag switch, with the mother at the cut and all
her later-born subtrees. -/
@[expose] noncomputable def observedSwitchPop (B : ℕ → Path → ℝ≥0∞) (E : Path × ℝ≥0 → ℝ)
    (X : Ulam → Path) (u : Ulam) (s t : ℝ≥0) : Measure ℝ :=
  observedAtom (observedCellAt B E X u (s + t)) +
    Measure.sum (fun k : ℕ => if (s : ℝ≥0∞) < observedBirthTime B X (k :: u) then
      observedSubtreePop B E X (k :: u) (s + t) else 0)

theorem measurable_observedSwitchPop {B : ℕ → Path → ℝ≥0∞} (hB : ∀ j, Measurable (B j))
    {E : Path × ℝ≥0 → ℝ} (hE : Measurable E) :
    Measurable (fun p : ((Ulam → Path) × (ℝ≥0 × ℝ≥0)) × Ulam =>
      observedSwitchPop B E p.1.1 p.2 p.1.2.1 p.1.2.2) := by
  apply measurable_from_prod_countable_left
  intro u
  let V := (Ulam → Path) × (ℝ≥0 × ℝ≥0)
  have ht : Measurable (fun p : V => (p.1, p.2.1 + p.2.2)) :=
    measurable_fst.prodMk (measurable_snd.fst.add measurable_snd.snd)
  have ha := measurable_observedAtom.comp ((measurable_observedCellAt hB hE u).comp ht)
  have hp (k : ℕ) : Measurable (fun p : V =>
      if (p.2.1 : ℝ≥0∞) < observedBirthTime B p.1 (k :: u) then
        observedSubtreePop B E p.1 (k :: u) (p.2.1 + p.2.2) else 0) :=
    ((measurable_observedSubtreePop hB hE).comp (ht.prodMk measurable_const)).ite
      (measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_snd.fst)
        ((measurable_observedBirthTime B hB (k :: u)).comp measurable_fst)) measurable_const
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [observedSwitchPop, Measure.add_apply, Measure.sum_apply _ hA]
  exact ((Measure.measurable_coe hA).comp ha).add
    (Measurable.tsum fun k => (Measure.measurable_coe hA).comp (hp k))

theorem observedSwitchPop_eq {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    (B : ℕ → Path → ℝ≥0∞) (E : Path × ℝ≥0 → ℝ)
    (hB : ∀ u j, B j (cell α x y ζ u) = negJumpTime (cell α x y ζ u) j)
    (hE : ∀ u t, E (cell α x y ζ u, t) = cell α x y ζ u t) (u : Ulam) (s t : ℝ≥0) :
    observedSwitchPop B E (cell α x y ζ) u s t =
      observedAtom (cellAt α x y ζ u (s + t)) +
      Measure.sum (fun k : {k : ℕ // (s : ℝ≥0∞) < birthTime α x y ζ (k :: u)} =>
        subtreePop α x y ζ (k.1 :: u) (s + t)) := by
  rw [observedSwitchPop, observedCellAt_eq_cellAt B E hB hE]
  congr 1
  ext A hA
  simp only [Measure.sum_apply _ hA, observedBirthTime_eq_birthTime B hB, observedSubtreePop_eq_subtreePop B E hB hE]
  let S : Set ℕ := {k | (s : ℝ≥0∞) < birthTime α x y ζ (k :: u)}
  change _ = ∑' k : S, subtreePop α x y ζ (k.1 :: u) (s + t) A
  rw [tsum_subtype S (fun k => subtreePop α x y ζ (k :: u) (s + t) A)]
  apply tsum_congr
  intro k
  by_cases hk : (s : ℝ≥0∞) < birthTime α x y ζ (k :: u)
  · rw [ite_eq_left hk, indicator_of_mem (show k ∈ {k : ℕ | (s : ℝ≥0∞) <
      birthTime α x y ζ (k :: u)} from hk)]
  · rw [ite_eq_right hk, indicator_of_notMem (show k ∉ {k : ℕ | (s : ℝ≥0∞) <
      birthTime α x y ζ (k :: u)} from hk)]
    simp

end GrowthFragmentationMartingales.N21
