/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.CellEvalObservation
public import Mathlib.MeasureTheory.MeasurableSpace.NCard

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

/-- Predecessor set for P7 labels as a function of the birth times, branch
sizes and the chosen cut. -/
@[expose] def sidePredecessors (b : ℕ → ℝ≥0∞) (z : ℕ → ℝ) (s : ℝ≥0∞) (k : ℕ) : Set ℕ :=
  {i | b i ≤ s ∧ (z k < z i ∨ (z i = z k ∧ b k < b i))}

theorem measurable_sidePredecessors {A : Type*} [MeasurableSpace A]
    {b : A → ℕ → ℝ≥0∞} {z : A → ℕ → ℝ} {s : A → ℝ≥0∞}
    (hb : ∀ i, Measurable (fun a => b a i))
    (hz : ∀ i, Measurable (fun a => z a i)) (hs : Measurable s) (k : ℕ) :
    Measurable (fun a => sidePredecessors (b a) (z a) (s a) k) := by
  apply Measurable.of_mem
  intro i
  exact ((measurableSet_le (hb i) hs).inter
    ((measurableSet_lt (hz k) (hz i)).union
      ((measurableSet_eq_fun (hz i) (hz k)).inter (measurableSet_lt (hb k) (hb i))))).mem

/-- Encoded original daughter index at a P7 label. Zero denotes the missing
label. Positive values are one plus the original index. -/
@[expose] noncomputable def sideIndex (b : ℕ → ℝ≥0∞) (z : ℕ → ℝ) (s : ℝ≥0∞) (j : ℕ) : ℕ :=
  open Classical in
  if h : ∃ k, b k ≤ s ∧ (sidePredecessors b z s k).encard = j then h.choose + 1 else 0

private theorem sidePredecessors_ssubset {b : ℕ → ℝ≥0∞} {z : ℕ → ℝ} {s : ℝ≥0∞}
    {k l : ℕ} (h : l ∈ sidePredecessors b z s k) :
    sidePredecessors b z s l ⊂ sidePredecessors b z s k := by
  refine Set.ssubset_iff_exists.mpr ⟨?_, l, h, ?_⟩
  · intro w hw
    rcases h with ⟨_, h | ⟨h, ht⟩⟩ <;> rcases hw with ⟨hw, hh | ⟨hh, ht'⟩⟩
    · exact ⟨hw, Or.inl (h.trans hh)⟩
    · exact ⟨hw, Or.inl (hh ▸ h)⟩
    · exact ⟨hw, Or.inl (h ▸ hh)⟩
    · exact ⟨hw, Or.inr ⟨hh.trans h, ht.trans ht'⟩⟩
  · simp [sidePredecessors]

/-- At realized birth times the finite label rank is unique. -/
theorem eq_of_sideRank {b : ℕ → ℝ≥0∞} {z : ℕ → ℝ} {s : ℝ≥0∞}
    {j k l : ℕ} (hb : InjOn b {i | b i ≤ s}) (hk : b k ≤ s) (hl : b l ≤ s)
    (hkr : (sidePredecessors b z s k).encard = j)
    (hlr : (sidePredecessors b z s l).encard = j) : k = l := by
  have hc {v w : ℕ} (hv : (sidePredecessors b z s v).encard = j)
      (hw : (sidePredecessors b z s w).encard = j) (h : w ∈ sidePredecessors b z s v) :
      False := ((finite_of_encard_eq_coe hw).encard_lt_encard (sidePredecessors_ssubset h)).ne
        (hw.trans hv.symm)
  rcases lt_trichotomy (z k) (z l) with h | h | h
  · exact (hc hkr hlr ⟨hl, Or.inl h⟩).elim
  · rcases lt_trichotomy (b k) (b l) with h' | h' | h'
    · exact (hc hkr hlr ⟨hl, Or.inr ⟨h.symm, h'⟩⟩).elim
    · exact hb hk hl h'
    · exact (hc hlr hkr ⟨hk, Or.inr ⟨h, h'⟩⟩).elim
  · exact (hc hlr hkr ⟨hk, Or.inl h⟩).elim

theorem sideIndex_eq_succ_iff {b : ℕ → ℝ≥0∞} {z : ℕ → ℝ} {s : ℝ≥0∞}
    {j k : ℕ} (hb : InjOn b {i | b i ≤ s}) :
    sideIndex b z s j = k + 1 ↔ b k ≤ s ∧ (sidePredecessors b z s k).encard = j := by
  unfold sideIndex
  split_ifs with h
  · constructor
    · intro he
      rw [← Nat.succ.inj he]
      exact h.choose_spec
    · rintro ⟨hk, hj⟩
      rw [eq_of_sideRank hb h.choose_spec.1 hk h.choose_spec.2 hj]
  · exact ⟨False.elim, fun hk => (h ⟨k, hk⟩).elim⟩

theorem measurable_sideIndex {A : Type*} [MeasurableSpace A]
    {b : A → ℕ → ℝ≥0∞} {z : A → ℕ → ℝ} {s : A → ℝ≥0∞}
    (hb : ∀ i, Measurable (fun a => b a i)) (hz : ∀ i, Measurable (fun a => z a i))
    (hs : Measurable s) (j : ℕ)
    (hinj : ∀ a, InjOn (b a) {i | b a i ≤ s a}) :
    Measurable (fun a => sideIndex (b a) (z a) (s a) j) := by
  have hm (k : ℕ) : MeasurableSet {a | b a k ≤ s a ∧ (sidePredecessors (b a) (z a) (s a) k).encard = j} :=
    (measurableSet_le (hb k) hs).inter (measurableSet_eq_fun
      (measurable_encard.comp (measurable_sidePredecessors hb hz hs k)) measurable_const)
  apply measurable_to_countable'
  intro k
  cases k with
  | zero =>
    have hguard : MeasurableSet {a | ∃ k, b a k ≤ s a ∧
        (sidePredecessors (b a) (z a) (s a) k).encard = j} := by
      simp only [Set.ofPred_exists]
      exact MeasurableSet.iUnion hm
    convert hguard.compl using 1
    ext a
    change sideIndex (b a) (z a) (s a) j = 0 ↔ ¬ _
    unfold sideIndex
    split_ifs <;> simp_all
  | succ k =>
    convert hm k using 1
    ext a
    exact sideIndex_eq_succ_iff (hinj a)

/-- A measurable representative of the side index on arbitrary input data.
On realized prefixes the rank condition has at most one solution. -/
@[expose] noncomputable def observedSideIndex (b : ℕ → ℝ≥0∞) (z : ℕ → ℝ) (s : ℝ≥0∞)
    (r : ℕ) : ℕ :=
  open Classical in
  if h : ∃ k, b k ≤ s ∧ (sidePredecessors b z s k).encard = r then Nat.find h + 1 else 0

theorem observedSideIndex_eq {b : ℕ → ℝ≥0∞} {z : ℕ → ℝ} {s : ℝ≥0∞} (r : ℕ)
    (hinj : InjOn b {i | b i ≤ s}) :
    observedSideIndex b z s r = sideIndex b z s r := by
  unfold observedSideIndex sideIndex
  split_ifs with h
  · have hh := Nat.find_spec h
    rw [eq_of_sideRank hinj hh.1 h.choose_spec.1 hh.2 h.choose_spec.2]
  · rfl

theorem measurable_observedSideIndex {A : Type*} [MeasurableSpace A]
    {b : A → ℕ → ℝ≥0∞} {z : A → ℕ → ℝ} {s : A → ℝ≥0∞}
    (hb : ∀ i, Measurable (fun a => b a i)) (hz : ∀ i, Measurable (fun a => z a i))
    (hs : Measurable s) (r : ℕ) :
    Measurable (fun a => observedSideIndex (b a) (z a) (s a) r) := by
  classical
  let S (k : ℕ) : Set A := {a | b a k ≤ s a ∧ (sidePredecessors (b a) (z a) (s a) k).encard = r}
  have hm (k : ℕ) : MeasurableSet (S k) :=
    (measurableSet_le (hb k) hs).inter (measurableSet_eq_fun
      (measurable_encard.comp (measurable_sidePredecessors hb hz hs k)) measurable_const)
  apply measurable_to_countable'
  intro k
  cases k with
  | zero =>
    convert (MeasurableSet.iUnion hm).compl using 1
    ext a
    change (observedSideIndex (b a) (z a) (s a) r = 0) ↔ a ∈ (⋃ k, S k)ᶜ
    simp only [mem_compl_iff, mem_iUnion]
    unfold observedSideIndex
    split_ifs <;> simp_all [S]
  | succ k =>
    convert (hm k).inter (MeasurableSet.iInter fun i : Fin k => (hm i).compl) using 1
    ext a
    change (observedSideIndex (b a) (z a) (s a) r = k + 1) ↔
      a ∈ S k ∧ a ∈ ⋂ i : Fin k, (S i)ᶜ
    simp only [mem_iInter, mem_compl_iff]
    unfold observedSideIndex
    split_ifs with h
    · simp only [Nat.succ.injEq, Nat.find_eq_iff]
      exact and_congr_right fun _ => ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i, hi⟩⟩
    · exact ⟨False.elim, fun hk => (h ⟨k, hk.1⟩).elim⟩

end GrowthFragmentationMartingales.N21
