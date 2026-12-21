/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.DriverArrays
public import GrowthFragmentationMartingales.Proofs.L32.FirstGeneration

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N6

/-- The population measure contributed by the mother. -/
@[expose] noncomputable def rootAtom (z : ℝ) : Measure (ℝ × ℕ) :=
  open Classical in
  if 0 < z then Measure.dirac (z, 0) else 0

theorem measurable_rootAtom : Measurable rootAtom :=
  (Measure.measurable_dirac.comp (measurable_id.prodMk measurable_const)).ite
    (measurableSet_lt measurable_const measurable_id) measurable_const

/-- The contribution of a daughter with birth time `b`, evaluated at mother's age `s`. -/
@[expose] noncomputable def daughterContribution (α : ℝ) (b : ℝ≥0∞) (z : ℝ) (D : DrivingArray) (s : ℝ≥0) :
    Measure (ℝ × ℕ) :=
  open Classical in
  if b ≤ (s : ℝ≥0∞) then
    (enrichedPop α z (fun u => (D u).1.1) (fun u => (D u).2) (s - b.toNNReal)).map (shiftGen 1)
  else 0

theorem measurable_daughterContribution {Ω : Type*} [MeasurableSpace Ω] {b : Ω → ℝ≥0∞}
    {z : Ω → ℝ} {D : Ω → DrivingArray} {s : Ω → ℝ≥0} (hb : Measurable b) (hz : Measurable z)
    (hD : Measurable D) (hs : Measurable s) (α : ℝ) :
    Measurable (fun w => daughterContribution α (b w) (z w) (D w) (s w)) := by
  have hpop : Measurable (fun w => enrichedPop α (z w)
      (fun u => (D w u).1.1) (fun u => (D w u).2) (s w - (b w).toNNReal)) :=
    measurable_enrichedPop_eval_param (x := z) (y := fun w u => (D w u).1)
      (l := fun w u => (D w u).2) hz (fun u => (hD.eval (a := u)).fst)
      (fun u => (hD.eval (a := u)).snd) α (hs.sub hb.ennreal_toNNReal)
  have hshift : Measurable (shiftGen 1) :=
    measurable_fst.prodMk ((measurable_of_countable (fun n : ℕ => n + 1)).comp measurable_snd)
  exact ((Measure.measurable_map _ hshift).comp hpop).ite
    (measurableSet_le hb (measurable_coe_nnreal_ennreal.comp hs)) measurable_const

/-- Assemble the root and her daughter subtrees from birth times and birth sizes. -/
@[expose] noncomputable def assemblePopulation (α : ℝ) (b : ℕ → ℝ≥0∞) (z : ℕ → ℝ)
    (D : ℕ → DrivingArray) (rootSize : ℝ) (s : ℝ≥0) : Measure (ℝ × ℕ) :=
  rootAtom rootSize + Measure.sum fun j => daughterContribution α (b j) (z j) (D j) s

theorem measurable_assemblePopulation {Ω : Type*} [MeasurableSpace Ω]
    {b : Ω → ℕ → ℝ≥0∞} {z : Ω → ℕ → ℝ} {D : Ω → ℕ → DrivingArray}
    {r : Ω → ℝ} {s : Ω → ℝ≥0} (hb : ∀ j, Measurable fun w => b w j)
    (hz : ∀ j, Measurable fun w => z w j) (hD : ∀ j, Measurable fun w => D w j)
    (hr : Measurable r) (hs : Measurable s) (α : ℝ) :
    Measurable (fun w => assemblePopulation α (b w) (z w) (D w) (r w) (s w)) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp only [assemblePopulation, Measure.add_apply, Measure.sum_apply _ hS]
  exact ((Measure.measurable_coe hS).comp (measurable_rootAtom.comp hr)).add
    (Measurable.tsum fun j => (Measure.measurable_coe hS).comp
      (measurable_daughterContribution (hb j) (hz j) (hD j) hs α))

/-- Extract the original population from the root path, its birth marks and the
driver arrays below the root. -/
theorem enrichedPop_eq_assemblePopulation (α x : ℝ) (Y : DrivingArray) (s : ℝ≥0) :
    let f := cellProcess α x (Y []).1.1 (Y []).2
    enrichedPop α x (fun u => (Y u).1.1) (fun u => (Y u).2) s =
      assemblePopulation α (negJumpTime f) (negJumpSize f) (fun j u => Y (u ++ [j])) (f s) s := by
  dsimp only
  rw [enrichedPop_firstGeneration, assemblePopulation, rootAtom]
  congr 1
  apply Measure.sum_congr
  intro j
  simp only [birthTime, initialSize, cell, zero_add, daughterContribution]

/-- Before the cut, the assembled population is unaffected by any relabeling
that matches the birth marks and the driver arrays of all daughters born by then. -/
theorem assemblePopulation_congr_prefix {α : ℝ} {b b' : ℕ → ℝ≥0∞} {z z' : ℕ → ℝ}
    {D D' : ℕ → DrivingArray} {r : ℝ} {s t : ℝ≥0} (hst : s ≤ t)
    (e : {j : ℕ // b' j ≠ ⊤} ≃ {j : ℕ // b j ≤ (t : ℝ≥0∞)})
    (hb : ∀ j, b (e j) = b' j) (hz : ∀ j, z (e j) = z' j) (hD : ∀ j, D (e j) = D' j) :
    assemblePopulation α b z D r s = assemblePopulation α b' z' D' r s := by
  classical
  ext S hS
  simp only [assemblePopulation, Measure.add_apply, Measure.sum_apply _ hS]
  congr 1
  let v (j : ℕ) := daughterContribution α (b j) (z j) (D j) s S
  let v' (j : ℕ) := daughterContribution α (b' j) (z' j) (D' j) s S
  change (∑' j, v j) = ∑' j, v' j
  have h₁ : (∑' j : {j : ℕ | b j ≤ (t : ℝ≥0∞)}, v j) = ∑' j, v j := by
    rw [tsum_subtype]
    apply tsum_congr
    intro j
    by_cases hj : b j ≤ (t : ℝ≥0∞)
    · rw [indicator_of_mem (show j ∈ {j : ℕ | b j ≤ (t : ℝ≥0∞)} from hj)]
    · rw [indicator_of_notMem (show j ∉ {j : ℕ | b j ≤ (t : ℝ≥0∞)} from hj)]
      exact (by simp [v, daughterContribution, show ¬ b j ≤ (s : ℝ≥0∞) from
        fun h => hj (h.trans (ENNReal.coe_le_coe.mpr hst))])
  have h₂ : (∑' j : {j : ℕ | b' j ≠ ⊤}, v' j) = ∑' j, v' j := by
    rw [tsum_subtype]
    apply tsum_congr
    intro j
    by_cases hj : b' j = ⊤
    · simp [v', daughterContribution, hj, Set.indicator, ENNReal.coe_ne_top]
    · rw [indicator_of_mem (show j ∈ {j : ℕ | b' j ≠ ⊤} from hj)]
  rw [← h₁, ← h₂]
  change (∑' j : {j : ℕ // b j ≤ (t : ℝ≥0∞)}, v j) =
    ∑' j : {j : ℕ // b' j ≠ ⊤}, v' j
  rw [← e.tsum_eq (fun j => v j)]
  apply tsum_congr
  intro j
  dsimp only [v, v']
  rw [hb j, hz j, hD j]

end GrowthFragmentationMartingales.N6
