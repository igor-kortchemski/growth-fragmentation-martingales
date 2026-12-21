/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.CutPrefix
public import GrowthFragmentationMartingales.Proofs.L32.DaughterLaws
public import GrowthFragmentationMartingales.Proofs.L32.TemporalDecomposition

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N6

abbrev PopulationPath := ℝ≥0 → Measure (ℝ × ℕ)

abbrev CutObservation (t : ℝ≥0) := (Iic t → Measure (ℝ × ℕ)) × PopulationPath

/-- Assemble the joint past and truncated future from the mother's contribution
and the daughter observations already shifted to the mother's generations. -/
@[expose] noncomputable def joinCutRows {t : ℝ≥0} (b : ℕ → ℝ≥0∞) (r : Iic t → ℝ)
    (C : PopulationPath) (Y : ℕ → CutObservation t) : CutObservation t :=
  open Classical in
  (fun s => rootAtom (r s) + Measure.sum fun j =>
      if b j ≤ (t : ℝ≥0∞) then (Y j).1 s else 0,
    fun s => C s + Measure.sum fun j => if b j ≤ (t : ℝ≥0∞) then (Y j).2 s else 0)

theorem measurable_joinCutRows {A : Type*} [MeasurableSpace A] {t : ℝ≥0}
    {b : A → ℕ → ℝ≥0∞} {r : A → Iic t → ℝ} {C : A → PopulationPath}
    {Y : A → ℕ → CutObservation t} (hb : ∀ j, Measurable (fun a => b a j))
    (hr : Measurable r) (hC : Measurable C) (hY : ∀ j, Measurable (fun a => Y a j)) :
    Measurable (fun a => joinCutRows (b a) (r a) (C a) (Y a)) := by
  classical
  have hm j : MeasurableSet {a | b a j ≤ (t : ℝ≥0∞)} :=
    measurableSet_le (hb j) measurable_const
  apply Measurable.prodMk <;> apply Measurable.of_eval <;> intro s <;>
    apply Measure.measurable_of_measurable_coe <;> intro S hS <;>
    simp only [Measure.add_apply, Measure.sum_apply _ hS]
  · exact ((Measure.measurable_coe hS).comp (measurable_rootAtom.comp (hr.eval (a := s)))).add
      (Measurable.tsum fun j => (Measure.measurable_coe hS).comp
        (((hY j).fst.eval (a := s)).ite (hm j) measurable_const))
  · exact ((Measure.measurable_coe hS).comp (hC.eval (a := s))).add
      (Measurable.tsum fun j => (Measure.measurable_coe hS).comp
        (((hY j).snd.eval (a := s)).ite (hm j) measurable_const))

/-- The actual observation of a daughter, shifted to her mother's time and
generation coordinates. -/
@[expose] noncomputable def actualCutRow (α z : ℝ) (t b : ℝ≥0) (n : ℕ) (D : DrivingArray) :
    CutObservation t :=
  let X := enrichedPop α z (fun u => (D u).1.1) (fun u => (D u).2)
  (extendDaughterPast t b (fun s => X s),
    shiftGenerations 1 (truncateGenerations n (fun s => X (t - b + s))))

/-- The corresponding daughter observation with independent copies for
the continuation of every cell alive at her cut. -/
@[expose] noncomputable def branchingCutRow (α z : ℝ) (t b : ℝ≥0) (n : ℕ)
    (p : DrivingArray × (Ulam → DrivingArray)) : CutObservation t :=
  let X := enrichedPop α z (fun u => (p.1 u).1.1) (fun u => (p.1 u).2)
  (extendDaughterPast t b (fun s => X s),
    shiftGenerations 1 (truncateGenerations n (branchingPopulationFrom α z
      (fun D u => (D u).1.1) (fun D u => (D u).2) (fun D u => (D u).1.1) (fun D u => (D u).2)
      (t - b) p)))

/-- The actual observation with variable daughter size and birth age is
measurable in the driver data and the two parameters. -/
theorem measurable_actualCutRow {A : Type*} [MeasurableSpace A]
    {z : A → ℝ} {b : A → ℝ≥0} {D : A → DrivingArray}
    (hz : Measurable z) (hb : Measurable b) (hD : Measurable D)
    (α : ℝ) (t : ℝ≥0) (n : ℕ) :
    Measurable (fun a => actualCutRow α (z a) t (b a) n (D a)) := by
  have hm {s : A → ℝ≥0} (hs : Measurable s) :
      Measurable (fun a => enrichedPop α (z a) (fun u => (D a u).1.1)
        (fun u => (D a u).2) (s a)) :=
    measurable_enrichedPop_eval_param (y := fun a u => (D a u).1) hz
      (fun u => (hD.eval (a := u)).fst) (fun u => (hD.eval (a := u)).snd) α hs
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro s
    exact ((Measure.measurable_map _ (measurable_shiftGen 1)).comp
      (hm (measurable_const.sub hb))).ite (measurableSet_le hb measurable_const) measurable_const
  · exact (measurable_shiftGenerations 1).comp ((measurable_truncateGenerations n).comp
      (Measurable.of_eval fun _ => hm ((measurable_const.sub hb).add_const _)))

/-- The restarted forest is measurable for measurable families of indexed
càdlàg data, without any independence assumptions. -/
theorem measurable_branchingPopulationFrom_array {A : Type*} [MeasurableSpace A]
    {z : A → ℝ} {a : A → ℝ≥0} {p : A → DrivingArray × (Ulam → DrivingArray)}
    (hz : Measurable z) (ha : Measurable a) (hp : Measurable p) (α : ℝ) :
    Measurable (fun w => branchingPopulationFrom α (z w)
      (fun D u => (D u).1.1) (fun D u => (D u).2) (fun D u => (D u).1.1) (fun D u => (D u).2)
      (a w) (p w)) := by
  classical
  apply Measurable.of_eval
  intro s
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp only [branchingPopulationFrom, Measure.sum_apply _ hS]
  apply Measurable.tsum
  intro v
  let y (w : A) := cellAt α (z w) (fun u => ((p w).1 u).1.1)
    (fun u => ((p w).1 u).2) v (a w)
  have hy : Measurable y :=
    measurable_cellAt_param (x := z) (y := fun w u => ((p w).1 u).1) hz
      (fun u => (hp.fst.eval (a := u)).fst) (fun u => (hp.fst.eval (a := u)).snd) α v ha
  have hw : Measurable (fun w => (p w).2 v) := hp.snd.eval (a := v)
  have hpop := measurable_enrichedPop_eval_param (x := y) (y := fun w u => ((p w).2 v u).1)
    hy (fun u => (hw.eval (a := u)).fst) (fun u => (hw.eval (a := u)).snd) α
    (measurable_const (a := s))
  exact (Measure.measurable_coe hS).comp
    (((Measure.measurable_map _ (measurable_shiftGen v.length)).comp hpop).ite
      (measurableSet_lt measurable_const hy) measurable_const)

theorem measurable_branchingCutRow {A : Type*} [MeasurableSpace A]
    {z : A → ℝ} {b : A → ℝ≥0} {p : A → DrivingArray × (Ulam → DrivingArray)}
    (hz : Measurable z) (hb : Measurable b) (hp : Measurable p)
    (α : ℝ) (t : ℝ≥0) (n : ℕ) :
    Measurable (fun w => branchingCutRow α (z w) t (b w) n (p w)) :=
  (measurable_actualCutRow hz hb hp.fst α t n).fst.prodMk
    ((measurable_shiftGenerations 1).comp ((measurable_truncateGenerations n).comp
      (measurable_branchingPopulationFrom_array hz (measurable_const.sub hb) hp α)))

/-- A positive fallback size for unused daughter positions. -/
@[expose] noncomputable def cutRowSize (f : Path) (j : ℕ) : ℝ :=
  if 0 < negJumpSize f j then negJumpSize f j else 1

theorem cutRowSize_pos (f : Path) (j : ℕ) : 0 < cutRowSize f j := by
  unfold cutRowSize
  split_ifs with h
  · exact h
  · exact zero_lt_one

theorem cutRowSize_eq {f : Path} {j : ℕ} (hj : negJumpTime f j ≠ ⊤) :
    cutRowSize f j = negJumpSize f j := by
  obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp hj
  have hp := hs.1
  rw [← negJumpSize_of_rank hs] at hp
  rw [cutRowSize, ite_eq_left hp]

theorem measurable_cutRowSize {A : Type*} [MeasurableSpace A] {f : A → Path} {j : ℕ}
    (h : Measurable (fun a => negJumpSize (f a) j)) :
    Measurable (fun a => cutRowSize (f a) j) :=
  h.ite (measurableSet_lt measurable_const h) measurable_const

/-- The restarted mother contributes her population with daughters born
after the cut. For an absorbed mother this term is empty. -/
@[expose] noncomputable def cutRootFuture (α : ℝ) (n : ℕ) (z : ℝ)
    (d : KilledDriver) (D : ℕ → DrivingArray) : PopulationPath :=
  let f := motherPath α z d
  open Classical in
  if 0 < z then
    truncateGenerations (n + 1) (fun s =>
      assemblePopulation α (negJumpTime f) (negJumpSize f) D (f s) s)
  else 0

theorem measurable_cutRootFuture {A : Type*} [MeasurableSpace A] {z : A → ℝ}
    {d : A → KilledDriver} {D : A → ℕ → DrivingArray}
    (hz : Measurable z) (hd : Measurable d) (hD : ∀ j, Measurable (fun a => D a j))
    (α : ℝ) (n : ℕ) :
    Measurable (fun a => cutRootFuture α n (z a) (d a) (D a)) := by
  have hr j := measurable_ranked_cellProcess hz hd.fst hd.snd α j
  exact ((measurable_truncateGenerations (n + 1)).comp (Measurable.of_eval fun _ =>
    measurable_assemblePopulation (fun j => (hr j).1) (fun j => (hr j).2) hD
      (measurable_cellProcess_eval hz hd.fst hd.snd measurable_const α) measurable_const α)).ite
    (measurableSet_lt measurable_const hz) measurable_const

private theorem actualCutRow_past (α z : ℝ) (t : ℝ≥0) (b : ℝ≥0∞) (hb : b ≠ ⊤)
    (n : ℕ) (D : DrivingArray) (s : Iic t) :
    (actualCutRow α z t b.toNNReal n D).1 s = daughterContribution α b z D s := by
  have he : b.toNNReal ≤ (s : ℝ≥0) ↔ b ≤ ((s : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hb]
  simp only [actualCutRow, extendDaughterPast, daughterContribution, he, daughterLocalAge]

private theorem actualCutRow_future (α z : ℝ) (t : ℝ≥0)
    (b : ℝ≥0∞) (hb : b ≤ (t : ℝ≥0∞)) (n : ℕ) (D : DrivingArray) (s : ℝ≥0) :
    (actualCutRow α z t b.toNNReal n D).2 s =
      (daughterContribution α b z D (t + s)).restrict {p | p.2 ≤ n + 1} := by
  have hbt : b.toNNReal ≤ t := by
    rwa [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top hb)]
  have hs : b ≤ ((t + s : ℝ≥0) : ℝ≥0∞) := hb.trans (ENNReal.coe_le_coe.mpr le_self_add)
  rw [daughterContribution, ite_eq_left hs, restrict_shiftGen]
  simp only [actualCutRow, shiftGenerations, truncateGenerations_apply]
  rw [add_comm t s, add_tsub_assoc_of_le hbt, add_comm s]

theorem assemblePopulation_past_cutRows {α x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    (t : ℝ≥0) (d : KilledDriver) (hf : jumpPowerSum (motherPath α x d) q ⊤ ≠ ⊤)
    (D : ℕ → DrivingArray) (n : ℕ) (s : Iic t) :
    let f := motherPath α x d
    let g := cutPrefix (α := α) hx t d
    assemblePopulation α (negJumpTime f) (negJumpSize f) D (f s) s =
      (joinCutRows (negJumpTime g) (fun v => f v) 0 (fun j =>
        actualCutRow α (cutRowSize g j) t (negJumpTime g j).toNNReal n
          (D (cutPrefixRank (α := α) hx t d j)))).1 s := by
  classical
  let f := motherPath α x d
  let g := cutPrefix (α := α) hx t d
  dsimp only
  rw [assemblePopulation, joinCutRows]
  congr 1
  let F (b : ℝ≥0∞) (z : ℝ) (j : ℕ) := daughterContribution α b z (D j) s
  have hsum : Measure.sum (fun j => F (negJumpTime f j) (negJumpSize f j) j) =
      Measure.sum fun j => if negJumpTime f j ≤ (t : ℝ≥0∞) then
        F (negJumpTime f j) (negJumpSize f j) j else 0 := by
    apply Measure.sum_congr
    intro j
    by_cases hj : negJumpTime f j ≤ (t : ℝ≥0∞)
    · rw [ite_eq_left hj]
    · rw [ite_eq_right hj]
      exact ite_eq_right (fun hs => hj (hs.trans (ENNReal.coe_le_coe.mpr s.2)))
  rw [hsum, sum_cutPrefix hx hq t d hf F]
  apply Measure.sum_congr
  intro j
  by_cases hj : negJumpTime g j ≤ (t : ℝ≥0∞)
  · have hfin := ne_top_of_le_ne_top ENNReal.coe_ne_top hj
    rw [ite_eq_left hj, ite_eq_left hj, cutRowSize_eq hfin, actualCutRow_past α _ _ _ hfin]
  · rw [ite_eq_right hj, ite_eq_right hj]

/-- At the next cutoff, the retained old rows contribute their truncated
futures alongside the mother's restarted population. -/
theorem assemblePopulation_future_cutRows {α x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    (t : ℝ≥0) (d : KilledDriver) (hf : jumpPowerSum (motherPath α x d) q ⊤ ≠ ⊤)
    (D : ℕ → DrivingArray) (n : ℕ) (s : ℝ≥0) :
    let f := motherPath α x d
    let g := cutPrefix (α := α) hx t d
    truncateGenerations (n + 1)
      (fun v => assemblePopulation α (negJumpTime f) (negJumpSize f) D (f (t + v)) (t + v)) s =
      (joinCutRows (negJumpTime g) (fun v => f v)
        (cutRootFuture α n (f t) (motherRestartDriver α x t d) (fun j => D (futureRank α x t d j)))
        (fun j => actualCutRow α (cutRowSize g j) t (negJumpTime g j).toNNReal n
          (D (cutPrefixRank (α := α) hx t d j)))).2 s := by
  classical
  let f := motherPath α x d
  let g := cutPrefix (α := α) hx t d
  let S : Set (ℝ × ℕ) := {p | p.2 ≤ n + 1}
  have hS : MeasurableSet S := measurableSet_le measurable_snd measurable_const
  let F (b : ℝ≥0∞) (z : ℝ) (j : ℕ) := daughterContribution α b z (D j) (t + s)
  have he :
      (Measure.sum (fun j => if negJumpTime f j ≤ (t : ℝ≥0∞) then
        F (negJumpTime f j) (negJumpSize f j) j else 0)).restrict S =
      Measure.sum fun j => if negJumpTime g j ≤ (t : ℝ≥0∞) then
        (actualCutRow α (cutRowSize g j) t (negJumpTime g j).toNNReal n
          (D (cutPrefixRank (α := α) hx t d j))).2 s else 0 := by
    rw [sum_cutPrefix hx hq t d hf F, Measure.restrict_sum _ hS]
    apply Measure.sum_congr
    intro j
    by_cases hj : negJumpTime g j ≤ (t : ℝ≥0∞)
    · have hfin := ne_top_of_le_ne_top ENNReal.coe_ne_top hj
      rw [ite_eq_left hj, ite_eq_left hj, cutRowSize_eq hfin, actualCutRow_future α _ _ _ hj]
    · rw [ite_eq_right hj, ite_eq_right hj, Measure.restrict_zero]
  dsimp only
  rw [truncateGenerations_apply, joinCutRows, cutRootFuture]
  dsimp only
  by_cases hlive : 0 < f t
  · rw [ite_eq_left hlive, assemblePopulation_after_cut hx hq d hlive hf, Measure.restrict_add,
      he]
    rfl
  · rw [ite_eq_right hlive, Pi.zero_apply, zero_add,
      assemblePopulation_after_cut_of_dead hx d hlive, he]

end GrowthFragmentationMartingales.N6
