/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.Subtree
public import GrowthFragmentationMartingales.Defs.Population

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N6

private def daughterAddress (p : ℕ × Ulam) : {v : Ulam // v ≠ []} :=
  ⟨p.2 ++ [p.1], by simp⟩

private theorem bijective_daughterAddress : Function.Bijective daughterAddress := by
  constructor
  · intro p q h
    have hh := congrArg (fun v : {v : Ulam // v ≠ []} => v.val.reverse) h
    simp only [daughterAddress, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.cons.injEq] at hh
    exact Prod.ext hh.1 (List.reverse_injective hh.2)
  · rintro ⟨u, hu⟩
    induction u using List.reverseRecOn with
    | nil => exact (hu rfl).elim
    | append_singleton u j _ => exact ⟨(j, u), rfl⟩

theorem sum_daughters {E : Type*} [MeasurableSpace E] (M : Ulam → Measure E) :
    Measure.sum M = M [] + Measure.sum (fun j : ℕ => Measure.sum (fun u : Ulam => M (u ++ [j]))) := by
  classical
  ext S hS
  rw [Measure.sum_sum, Measure.sum_apply _ hS, Measure.add_apply,
    Measure.sum_apply _ hS, ENNReal.tsum_eq_add_tsum_ite ([] : Ulam)]
  congr 1
  let e := Equiv.ofBijective _ bijective_daughterAddress
  have he := e.tsum_eq (fun v : {u : Ulam // u ≠ []} => M v S)
  change (∑' u : ℕ × Ulam, M (u.2 ++ [u.1]) S) =
    ∑' u : {u : Ulam // u ≠ []}, M u S at he
  rw [he]
  have hsub := tsum_subtype {u : Ulam | u ≠ []} (fun u => M u S)
  refine Eq.trans ?_ hsub.symm
  apply tsum_congr
  intro u
  by_cases hu : u = [] <;> simp [hu, Set.indicator]

theorem measurable_shiftGen (n : ℕ) : Measurable (shiftGen n) :=
  measurable_fst.prodMk (measurable_of_countable (fun k : ℕ => k + n) |>.comp measurable_snd)

private noncomputable def atom (z : ℝ) (n : ℕ) : Measure (ℝ × ℕ) :=
  if 0 < z then Measure.dirac (z, n) else 0

/-- At each time the enriched population is the root contribution plus the
age-shifted populations of the daughter subtrees already born. -/
theorem enrichedPop_firstGeneration (α x : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) (t : ℝ≥0) :
    enrichedPop α x y l t =
      (if 0 < cellProcess α x (y []) (l []) t then
        Measure.dirac (cellProcess α x (y []) (l []) t, 0) else 0) +
      Measure.sum fun j : ℕ =>
        let b := birthTime α x y l [j]
        if b ≤ (t : ℝ≥0∞) then
          (enrichedPop α (initialSize α x y l [j]) (fun u => y (u ++ [j]))
            (fun u => l (u ++ [j])) (t - b.toNNReal)).map (shiftGen 1)
        else 0 := by
  classical
  change Measure.sum (fun v => atom (cellAt α x y l v t) v.length) = _
  rw [sum_daughters]
  have hroot : cellAt α x y l [] t = cellProcess α x (y []) (l []) t := by
    simp [cellAt, birthTime, cell]
  rw [hroot]
  congr 1
  apply Measure.sum_congr
  intro j
  dsimp only
  let b := birthTime α x y l [j]
  by_cases hb : b ≤ (t : ℝ≥0∞)
  · rw [ite_eq_left hb]
    have hfin : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hb
    have hbt : b.toNNReal ≤ t := by
      rwa [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin]
    have he (u : Ulam) := cellAt_subtree α x y l [j] u hfin (t - b.toNNReal)
    have he' : (birthTime α x y l [j]).toNNReal + (t - b.toNNReal) = t := add_tsub_cancel_of_le hbt
    have hu (u : Ulam) :
        cellAt α x y l (u ++ [j]) t =
          cellAt α (initialSize α x y l [j]) (fun w => y (w ++ [j]))
            (fun w => l (w ++ [j])) u (t - b.toNNReal) := by
      simpa only [he'] using he u
    ext S hS
    rw [Measure.map_apply (measurable_shiftGen 1) hS,
      enrichedPop, Measure.sum_apply _ hS, Measure.sum_apply _ ((measurable_shiftGen 1) hS)]
    apply tsum_congr
    intro u
    rw [hu u]
    simp only [atom, List.length_append, List.length_singleton]
    split_ifs
    · rw [Measure.dirac_apply' _ hS, Measure.dirac_apply' _ ((measurable_shiftGen 1) hS)]
      rfl
    · rfl
  · rw [ite_eq_right hb]
    apply Measure.sum_eq_zero.mpr
    intro u
    have hbu : ¬ birthTime α x y l (u ++ [j]) ≤ (t : ℝ≥0∞) := by
      rw [birthTime_subtree]
      exact fun he => hb (le_self_add.trans he)
    simp [cellAt, hbu, atom]

end GrowthFragmentationMartingales.N6
