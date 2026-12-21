/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.CutDriverRows

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open PlanarMapsGrowthFragmentations.TailAtomless (matchingRank matchingRank_spec measurable_matchingRank)

namespace GrowthFragmentationMartingales.N21

open N6

/-- The tagged daughter and the daughters born strictly before and strictly
after the cut, in their respective local ranks. -/
inductive SwitchSlot
  | tagged
  | early (k : ℕ)
  | late (k : ℕ)

instance : Countable SwitchSlot := by
  let code : SwitchSlot → ℕ ⊕ (ℕ ⊕ ℕ)
    | .tagged => .inl 0
    | .early k => .inr (.inl k)
    | .late k => .inr (.inr k)
  exact Function.Injective.countable (f := code) (by intro a b h; cases a <;> cases b <;> simp_all [code])

instance : MeasurableSpace SwitchSlot := ⊤

instance : MeasurableSingletonClass SwitchSlot := ⟨fun _ => trivial⟩

/-- Original birth age for each slot, with missing slots sent to infinity. -/
@[expose] noncomputable def switchTarget (s : ℝ≥0) (before after : Path) (i : SwitchSlot) : ℝ≥0∞ :=
  match i with
  | .tagged => s
  | .early k =>
    if negJumpTime before k < (s : ℝ≥0∞) then negJumpTime before k else ⊤
  | .late k => (s : ℝ≥0∞) + negJumpTime after k

private theorem negJumpTime_pos (f : Path) (j : ℕ) : 0 < negJumpTime f j := by
  by_cases h : negJumpTime f j ≠ ⊤
  · obtain ⟨t, ht⟩ := negJumpTime_ne_top_iff.mp h
    rw [negJumpTime_of_rank ht]
    apply ENNReal.coe_pos.mpr
    by_contra! hle
    have hh := ht.1
    rw [le_antisymm hle zero_le, negJump_zero] at hh
    exact (lt_irrefl _) hh
  · simp [not_ne_iff.mp h]

/-- Every finite target belongs to exactly one switch slot. -/
theorem switchTarget_injOn (s : ℝ≥0) (before after : Path) :
    InjOn (switchTarget s before after) {i | switchTarget s before after i ≠ ⊤} := by
  have hbefore {j : ℕ} (hj : switchTarget s before after (.early j) ≠ ⊤) :
      negJumpTime before j < (s : ℝ≥0∞) := by
    by_contra! hn
    exact hj (by simp [switchTarget, not_lt_of_ge hn])
  have hafter (j : ℕ) :
      (s : ℝ≥0∞) < switchTarget s before after (.late j) := by
    simp only [switchTarget]
    exact ENNReal.lt_add_right ENNReal.coe_ne_top (negJumpTime_pos _ _).ne'
  have hearly {j : ℕ} (hj : switchTarget s before after (.early j) ≠ ⊤) :
      switchTarget s before after (.early j) < (s : ℝ≥0∞) := by
    simp [switchTarget, hbefore hj]
  intro i hi j hj hij
  change switchTarget s before after i ≠ ⊤ at hi
  change switchTarget s before after j ≠ ⊤ at hj
  cases i with
  | tagged =>
    cases j with
    | tagged => rfl
    | early j => exact ((ne_of_gt (hearly hj)) hij).elim
    | late j => exact ((ne_of_lt (hafter j)) hij).elim
  | early i =>
    cases j with
    | tagged => exact ((ne_of_lt (hearly hi)) hij).elim
    | early j =>
      have hi' := hbefore hi
      have hj' := hbefore hj
      simp only [switchTarget, hi', hj', ite_true] at hij
      exact congrArg SwitchSlot.early (rank_eq_of_time_eq (ne_top_of_lt hi') hij)
    | late j => exact ((ne_of_lt ((hearly hi).trans (hafter j))) hij).elim
  | late i =>
    cases j with
    | tagged => exact ((ne_of_gt (hafter i)) hij).elim
    | early j => exact ((ne_of_gt ((hearly hj).trans (hafter i))) hij).elim
    | late j =>
      simp only [switchTarget] at hi hij
      exact congrArg SwitchSlot.late (rank_eq_of_time_eq
        (ENNReal.add_ne_top.mp hi).2 ((ENNReal.add_right_inj ENNReal.coe_ne_top).mp hij))

/-- Recover the rank with a given finite birth age using the common birth code. -/
@[expose] noncomputable def alignedRank (time : ℕ → ℝ≥0∞) (b : ℝ≥0∞) : ℕ :=
  matchingRank (fun k => birthCode (time k)) (birthCode b)

theorem alignedRank_spec {time : ℕ → ℝ≥0∞} {b : ℝ≥0∞} (h : ∃ k, time k = b) :
    time (alignedRank time b) = b := by
  obtain ⟨k, hk⟩ := h
  apply birthCode_injective
  change (fun j => birthCode (time j))
    (matchingRank (fun j => birthCode (time j)) (birthCode b)) = birthCode b
  exact matchingRank_spec (b := fun j => birthCode (time j)) ⟨k, congrArg birthCode hk⟩

theorem measurable_alignedRank {A : Type*} [MeasurableSpace A] {time : A → ℕ → ℝ≥0∞}
    {b : A → ℝ≥0∞} (ht : ∀ k, Measurable (fun a => time a k)) (hb : Measurable b) :
    Measurable (fun a => alignedRank (time a) (b a)) :=
  measurable_matchingRank (fun k => measurable_birthCode.comp (ht k))
    (measurable_birthCode.comp hb)

theorem measurableSet_hasAlignedRank {A : Type*} [MeasurableSpace A] {time : A → ℕ → ℝ≥0∞}
    {b : A → ℝ≥0∞} (ht : ∀ k, Measurable (fun a => time a k)) (hb : Measurable b) :
    MeasurableSet {a | b a ≠ ⊤ ∧ ∃ k, time a k = b a} := by
  have hex : MeasurableSet {a | ∃ k, time a k = b a} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun k => measurableSet_eq_fun (ht k) hb
  exact (measurableSet_eq_fun hb measurable_const).compl.inter hex

/-- Aligning observed times with original daughter ranks selects distinct rows
for the tagged daughter and both collections of side daughters. -/
theorem injOn_alignedSwitchRank (s : ℝ≥0) (before after : Path) (time : ℕ → ℝ≥0∞) :
    InjOn (fun i => alignedRank time (switchTarget s before after i))
      {i | switchTarget s before after i ≠ ⊤ ∧ ∃ k, time k = switchTarget s before after i} := by
  intro i hi j hj h
  have hi' : switchTarget s before after i ≠ ⊤ ∧ ∃ k, time k = switchTarget s before after i := hi
  have hj' : switchTarget s before after j ≠ ⊤ ∧ ∃ k, time k = switchTarget s before after j := hj
  exact switchTarget_injOn s before after hi'.1 hj'.1
    ((alignedRank_spec hi'.2).symm.trans ((congrArg time h).trans (alignedRank_spec hj'.2)))

theorem measurable_switchTarget {A : Type*} [MeasurableSpace A] {s : A → ℝ≥0}
    {before after : A → Path} (hs : Measurable s)
    (hb : ∀ k, Measurable (fun a => negJumpTime (before a) k))
    (ha : ∀ k, Measurable (fun a => negJumpTime (after a) k)) (i : SwitchSlot) :
    Measurable (fun a => switchTarget (s a) (before a) (after a) i) := by
  have hc := measurable_coe_nnreal_ennreal.comp hs
  cases i with
  | tagged => exact hc
  | early k => exact (hb k).ite (measurableSet_lt (hb k) hc) measurable_const
  | late k => exact hc.add (ha k)

/-- The birth age is present in the original ranks and belongs to this slot. -/
@[expose] def switchSelected (s : ℝ≥0) (before after : Path) (time : ℕ → ℝ≥0∞) (i : SwitchSlot) : Prop :=
  switchTarget s before after i ≠ ⊤ ∧ ∃ k, time k = switchTarget s before after i

/-- Fill unused slots with a common default. -/
@[expose] noncomputable def maskSwitchRows {E : Type*} (e : E)
    (s : ℝ≥0) (before after : Path) (time : ℕ → ℝ≥0∞) (R : SwitchSlot → E) : SwitchSlot → E :=
  fun i => open Classical in if switchSelected s before after time i then R i else e

/-- Select the original daughter rows by their birth ages in the three
collections at a switch. -/
@[expose] noncomputable def selectSwitchRows {E : Type*} (e : E)
    (s : ℝ≥0) (before after : Path) (time : ℕ → ℝ≥0∞) (D : ℕ → E) : SwitchSlot → E :=
  maskSwitchRows e s before after time (fun i => D (alignedRank time (switchTarget s before after i)))

theorem measurable_selectSwitchRows {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (e : E) {s : A → ℝ≥0} {before after : A → Path} {time : A → ℕ → ℝ≥0∞}
    (hs : Measurable s) (hb : ∀ k, Measurable (fun a => negJumpTime (before a) k))
    (ha : ∀ k, Measurable (fun a => negJumpTime (after a) k))
    (ht : ∀ k, Measurable (fun a => time a k)) :
    Measurable (fun p : A × (ℕ → E) =>
      selectSwitchRows e (s p.1) (before p.1) (after p.1) (time p.1) p.2) := by
  apply measurable_pi_iff.mpr
  intro i
  have hm := measurable_switchTarget hs hb ha i
  have hr := measurable_alignedRank ht hm
  have hD : MeasurableSet {a | switchSelected (s a) (before a) (after a) (time a) i} :=
    measurableSet_hasAlignedRank ht hm
  have hev : Measurable (fun p : (ℕ → E) × ℕ => p.1 p.2) :=
    measurable_from_prod_countable_left fun k => measurable_pi_apply k
  exact (hev.comp (measurable_snd.prodMk (hr.comp measurable_fst))).ite
    (measurable_fst hD) measurable_const

/-- Conditional on the original mother, the original daughter rows at distinct
switch slots have the fresh product law, with the same unused slots on both
sides. -/
theorem map_selectSwitchRows {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (μ : Measure A) (ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (e : E) {s : A → ℝ≥0} {before after : A → Path} {time : A → ℕ → ℝ≥0∞}
    (hs : Measurable s) (hb : ∀ k, Measurable (fun a => negJumpTime (before a) k))
    (ha : ∀ k, Measurable (fun a => negJumpTime (after a) k))
    (ht : ∀ k, Measurable (fun a => time a k)) :
    (μ.prod (Measure.infinitePi fun _ : ℕ => ν)).map
        (fun p => (p.1, selectSwitchRows e (s p.1) (before p.1) (after p.1) (time p.1) p.2)) =
      (μ.prod (Measure.infinitePi fun _ : SwitchSlot => ν)).map
        (fun p => (p.1, maskSwitchRows e (s p.1) (before p.1) (after p.1) (time p.1) p.2)) :=
  map_prod_select_masked μ ν
    (fun a i => alignedRank (time a) (switchTarget (s a) (before a) (after a) i))
    (fun i => measurable_alignedRank ht (measurable_switchTarget hs hb ha i))
    (fun a i => switchSelected (s a) (before a) (after a) (time a) i)
    (fun i => measurableSet_hasAlignedRank ht (measurable_switchTarget hs hb ha i))
    (fun a => injOn_alignedSwitchRank (s a) (before a) (after a) (time a)) e

end GrowthFragmentationMartingales.N21
