/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.DriverLaw
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N6

/-- Starting size of the cell rooted at the given tree address. -/
noncomputable def initialSize (α x : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) : Ulam → ℝ
  | [] => x
  | j :: u => negJumpSize (cell α x y l u) j

/-- The subtree at `v` has the cell paths obtained from the drivers ending in `v`. -/
theorem cell_subtree (α x : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) (v u : Ulam) :
    cell α x y l (u ++ v) =
      cell α (initialSize α x y l v) (fun w => y (w ++ v)) (fun w => l (w ++ v)) u := by
  induction u with
  | nil => cases v <;> rfl
  | cons j u ih =>
    rw [List.cons_append, cell, cell, ← ih]
    rfl

/-- Birth times in a subtree differ from its own birth times by the root birth time. -/
theorem birthTime_subtree (α x : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) (v u : Ulam) :
    birthTime α x y l (u ++ v) = birthTime α x y l v +
      birthTime α (initialSize α x y l v) (fun w => y (w ++ v)) (fun w => l (w ++ v)) u := by
  induction u with
  | nil => simp only [List.nil_append, birthTime, add_zero]
  | cons j u ih =>
    rw [List.cons_append, birthTime, birthTime, ih, cell_subtree, add_assoc]

/-- A subtree rooted at a cell with finite birth time is observed in its own time
by subtracting that root birth time. -/
theorem cellAt_subtree (α x : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) (v u : Ulam)
    (hv : birthTime α x y l v ≠ ⊤) (s : ℝ≥0) :
    cellAt α x y l (u ++ v) ((birthTime α x y l v).toNNReal + s) =
      cellAt α (initialSize α x y l v) (fun w => y (w ++ v)) (fun w => l (w ++ v)) u s := by
  classical
  rw [cellAt, cellAt, birthTime_subtree, cell_subtree]
  let b := birthTime α x y l v
  let d := birthTime α (initialSize α x y l v) (fun w => y (w ++ v)) (fun w => l (w ++ v)) u
  have he : b + d ≤ ((b.toNNReal + s : ℝ≥0) : ℝ≥0∞) ↔ d ≤ (s : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal hv, ENNReal.add_le_add_iff_left hv]
  by_cases hd : d ≤ (s : ℝ≥0∞)
  · rw [ite_eq_left (he.mpr hd), ite_eq_left hd,
      ENNReal.toNNReal_add hv (ne_top_of_le_ne_top ENNReal.coe_ne_top hd), add_tsub_add_eq_tsub_left]
  · rw [ite_eq_right (mt he.mp hd), ite_eq_right hd]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- Restricting the drivers to a deterministic subtree preserves the cell-driving law. -/
theorem isCellDriving_subtree (h : IsCellDriving c ξ ζ μ) (v : Ulam) :
    IsCellDriving c (fun w u => ξ w (u ++ v)) (fun w u => ζ w (u ++ v)) μ where
  isDriver u := h.isDriver (u ++ v)
  indep := h.indep.precomp (fun _ _ huv => List.append_cancel_right huv)

private theorem measurable_driverPair (h : IsCellDriving c ξ ζ μ) (u : Ulam) :
    Measurable (fun w => (ξ w u, ζ w u)) :=
  (measurable_pi_iff.mpr (h.isDriver u).measurable).prodMk (h.isDriver u).measurable_lifetime

/-- Any disjoint deterministic blocks of tree addresses carry independent tuples of
drivers. In particular this applies to subtrees at incomparable roots. -/
theorem indepFun_driverBlocks (h : IsCellDriving c ξ ζ μ)
    {I J : Type*} (p : I → Ulam) (q : J → Ulam) (hpq : Disjoint (range p) (range q)) :
    IndepFun (fun w i => (ξ w (p i), ζ w (p i)))
      (fun w j => (ξ w (q j), ζ w (q j))) μ := by
  let p' (i : I) : range p := ⟨p i, mem_range_self i⟩
  let q' (j : J) : range q := ⟨q j, mem_range_self j⟩
  have hp : Measurable (fun (f : range p → Path × ℝ≥0∞) i => f (p' i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (p' i)
  have hq : Measurable (fun (f : range q → Path × ℝ≥0∞) j => f (q' j)) :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply (q' j)
  exact (h.indep.indepFun_set _ _ hpq (measurable_driverPair h)).comp hp hq

/-- Joint law of the independent path/lifetime pairs on all tree addresses. -/
theorem map_cellDriving (h : IsCellDriving c ξ ζ μ) :
    μ.map (fun w u => (ξ w u, ζ w u)) =
      Measure.infinitePi (fun u => μ.map (fun w => (ξ w u, ζ w u))) :=
  h.indep.map_fun_eq_infinitePi_map (measurable_driverPair h)

end GrowthFragmentationMartingales.N6
