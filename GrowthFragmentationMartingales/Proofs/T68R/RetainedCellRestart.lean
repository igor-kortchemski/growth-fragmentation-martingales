/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.BirthAddresses
public import GrowthFragmentationMartingales.Proofs.L32.Subtree

public section

open Set PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68R

open N6

private theorem cellRetainedAtAge_iff_own_and_birth
    (α x b : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (v : Ulam) (s : ℝ≥0) :
    cellRetainedAtAge α x y ζ b v s ↔
      (∀ r ≤ s, b < cell α x y ζ v r) ∧ cellRetainedAtAge α x y ζ b v 0 := by
  cases v with
  | nil =>
    exact ⟨fun h => ⟨h, fun r hr => h r (hr.trans bot_le)⟩, And.left⟩
  | cons j u =>
    exact ⟨fun h => ⟨h.1, fun r hr => h.1 r (hr.trans bot_le), h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-- The restarted daughter subtree uses the same cutoff in absolute
size. The inherited condition is exactly survival of the root at birth. -/
theorem cellRetainedAtAge_subtree
    (α x b : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (v u : Ulam) (s : ℝ≥0) :
    cellRetainedAtAge α x y ζ b (u ++ v) s ↔
      cellRetainedAtAge α (initialSize α x y ζ v)
        (fun w => y (w ++ v)) (fun w => ζ (w ++ v)) b u s ∧
        cellRetainedAtAge α x y ζ b v 0 := by
  induction u generalizing s with
  | nil =>
    rw [List.nil_append, cellRetainedAtAge_iff_own_and_birth α x b y ζ v s, cellRetainedAtAge]
    rw [← cell_subtree α x y ζ v [], List.nil_append]
  | cons j u ih =>
    have H := cell_subtree α x y ζ v (j :: u)
    rw [List.cons_append] at H
    rw [List.cons_append, cellRetainedAtAge, cellRetainedAtAge, H,
      ← cell_subtree α x y ζ v u, ih]
    exact and_assoc.symm

/-- Retained births in the restarted daughter subtree are precisely
the later ambient retained births with that Ulam suffix. -/
theorem mem_retainedBirths_subtree_iff
    (α x b : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (v u : Ulam) (s : ℝ≥0)
    (hu : u ≠ []) (hv : birthTime α x y ζ v ≠ ⊤)
    (hret : cellRetainedAtAge α x y ζ b v 0) :
    u ++ v ∈ retainedBirths α x b y ζ ((birthTime α x y ζ v).toNNReal + s) ↔
      u ∈ retainedBirths α (initialSize α x y ζ v) b
        (fun w => y (w ++ v)) (fun w => ζ (w ++ v)) s := by
  have hne : u ++ v ≠ [] := fun he => hu (List.append_eq_nil_iff.mp he).1
  simp only [retainedBirths, mem_ofPred_eq, birthTime_subtree, ENNReal.coe_add,
    ENNReal.coe_toNNReal hv, ENNReal.add_le_add_iff_left hv, cellRetainedAtAge_subtree, hret, and_true]
  exact and_congr_left' (iff_of_true hne hu)

/-- At a living daughter birth the restarted age readout is exactly
the retained size of the corresponding ambient descendant. -/
theorem retainedCellAt_subtree
    (α x b : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (v u : Ulam) (s : ℝ≥0)
    (hv : birthTime α x y ζ v ≠ ⊤) (hret : cellRetainedAtAge α x y ζ b v 0) :
    retainedCellAt α x b y ζ ((birthTime α x y ζ v).toNNReal + s) (u ++ v) =
      retainedCellAt α (initialSize α x y ζ v) b
        (fun w => y (w ++ v)) (fun w => ζ (w ++ v)) s u := by
  let W := birthTime α x y ζ v
  let D := birthTime α (initialSize α x y ζ v) (fun w => y (w ++ v)) (fun w => ζ (w ++ v)) u
  by_cases hd : D = ⊤
  · have H : birthTime α x y ζ (u ++ v) = ⊤ := by
      rw [birthTime_subtree, show birthTime α (initialSize α x y ζ v)
        (fun w => y (w ++ v)) (fun w => ζ (w ++ v)) u = ⊤ from hd, add_top]
    have hzero : cellAt α x y ζ (u ++ v) (W.toNNReal + s) = 0 := by
      rw [cellAt, H, ite_eq_right (not_le_of_gt ENNReal.coe_lt_top)]
    have hzero' : cellAt α (initialSize α x y ζ v)
        (fun w => y (w ++ v)) (fun w => ζ (w ++ v)) u s = 0 := by
      rw [cellAt, show birthTime α (initialSize α x y ζ v) (fun w => y (w ++ v))
        (fun w => ζ (w ++ v)) u = ⊤ from hd, ite_eq_right (not_le_of_gt ENNReal.coe_lt_top)]
    unfold retainedCellAt
    rw [hzero, hzero']
    simp
  · have he : W.toNNReal + s - (birthTime α x y ζ (u ++ v)).toNNReal = s - D.toNNReal := by
      rw [birthTime_subtree]
      change W.toNNReal + s - (W + D).toNNReal = _
      rw [ENNReal.toNNReal_add hv hd, add_tsub_add_eq_tsub_left]
    have he' := cellAt_subtree α x y ζ v u hv s
    unfold retainedCellAt
    rw [he, he']
    have H := cellRetainedAtAge_subtree α x b y ζ v u (s - D.toNNReal)
    by_cases hr : cellRetainedAtAge α (initialSize α x y ζ v)
        (fun w => y (w ++ v)) (fun w => ζ (w ++ v)) b u (s - D.toNNReal)
    · rw [ite_eq_left (H.mpr ⟨hr, hret⟩), ite_eq_left hr]
    · rw [ite_eq_right (fun hs => hr (H.mp hs).1), ite_eq_right hr]

end GrowthFragmentationMartingales.T68R
