/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.ReassembledReadback
public import Mathlib.Data.Finset.Preimage

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

/-- Labels of the first tagged generation. -/
@[expose] def firstLabel : ℕ ↪ ℕ × ℕ :=
  ⟨fun r => (0, r), fun _ _ h => congrArg Prod.snd h⟩

/-- A label in the selected daughter's tree viewed in the original tree. -/
@[expose] def laterLabel : (ℕ × ℕ) ↪ (ℕ × ℕ) :=
  ⟨fun l => (l.1 + 1, l.2), by
    intro a b h
    have h₁ := congrArg (fun p : ℕ × ℕ => p.1) h
    have h₂ := congrArg (fun p : ℕ × ℕ => p.2) h
    exact Prod.ext (Nat.succ.inj h₁) h₂⟩

@[expose] noncomputable def firstLabels (S : Finset (ℕ × ℕ)) : Finset ℕ :=
  S.preimage firstLabel firstLabel.injective.injOn

@[expose] noncomputable def laterLabels (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  S.preimage laterLabel laterLabel.injective.injOn

theorem mem_laterLabels {S : Finset (ℕ × ℕ)} {l : ℕ × ℕ} :
    l ∈ laterLabels S ↔ laterLabel l ∈ S := Finset.mem_preimage

/-- Split a finite product between generation zero and the shifted later
generations. Each label occurs once. -/
theorem prod_split_generation {A : Type*} [CommMonoid A] (S : Finset (ℕ × ℕ))
    (f : ℕ × ℕ → A) :
    (∏ l ∈ S, f l) =
      (∏ r ∈ firstLabels S, f (firstLabel r)) *
        ∏ l ∈ laterLabels S, f (laterLabel l) := by
  classical
  have he : (firstLabels S).map firstLabel ∪ (laterLabels S).map laterLabel = S := by
    ext ⟨n, r⟩
    constructor
    · simp only [Finset.mem_union, Finset.mem_map, firstLabels, laterLabels, Finset.mem_preimage]
      rintro (⟨a, ha, h⟩ | ⟨a, ha, h⟩)
      · exact h ▸ ha
      · exact h ▸ ha
    · intro h
      cases n with
      | zero => exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨r, Finset.mem_preimage.mpr h, rfl⟩)
      | succ n =>
        exact Finset.mem_union_right _
          (Finset.mem_map.mpr ⟨(n, r), Finset.mem_preimage.mpr h, rfl⟩)
  have hd : Disjoint ((firstLabels S).map firstLabel) ((laterLabels S).map laterLabel) := by
    apply Finset.disjoint_left.mpr
    intro l hl hr
    obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hl
    obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hr
    exact (Nat.succ_ne_zero k.1) (congrArg Prod.fst hk)
  calc
    _ = ∏ l ∈ (firstLabels S).map firstLabel ∪ (laterLabels S).map laterLabel, f l := by rw [he]
    _ = _ := by rw [Finset.prod_union hd, Finset.prod_map, Finset.prod_map]

/-- Prepend the first physical segment to a daughter's sequence. -/
@[expose] def prependSegment (p : TagSegment × (ℕ → TagSegment)) : ℕ → TagSegment
  | 0 => p.1
  | n + 1 => p.2 n

theorem measurable_prependSegment : Measurable prependSegment := by
  apply Measurable.of_eval
  intro n
  cases n with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

@[simp] theorem prependSegment_head_tail (v : ℕ → TagSegment) :
    prependSegment (v 0, fun n => v (n + 1)) = v := by
  funext n
  cases n <;> rfl

end GrowthFragmentationMartingales.N21
