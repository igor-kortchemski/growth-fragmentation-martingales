/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Defs.Spine
public import GrowthFragmentationMartingales.Proofs.P41.CutMass

/-!
# Subtrees of the Eve daughters in a system with a given Eve path

For the cell system whose Eve cell has a given path `e` (`cellE`, `birthTimeE`), the subtree rooted
at the daughter `[j]` of the Eve cell is an ordinary cell system started from the size of that
daughter, driven by the drivers of the subtree and shifted in time by the birth time
`eveJumpTime e j`. Consequently `F_q(𝐗(t))` is the Eve term plus the populations of the subtrees
of the daughters born by time `t` (`popSumE_eq_eve_add_daughters`).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N28

/-- The initial size of the daughter `[j]` of the Eve cell with path `e` (`0` if there is no
such daughter). -/
noncomputable def eveDaughterSize (e : Path) (j : ℕ) : ℝ :=
  open Classical in if eveJumpTime e j < ⊤ then negJump e (eveJumpTime e j).toNNReal else 0

/-- The cells of the subtree of the Eve daughter `[j]` are those of an ordinary cell system. -/
theorem cellE_daughter (α : ℝ) (e : Path) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (j : ℕ)
    (v : Ulam) :
    cellE α e y ζ (v ++ [j]) =
      cell α (eveDaughterSize e j) (fun w => y (w ++ [j])) (fun w => ζ (w ++ [j])) v := by
  induction v with
  | nil => rfl
  | cons k v ih =>
    obtain ⟨i, u, hiu⟩ : ∃ i u, v ++ [j] = i :: u := List.exists_cons_of_ne_nil (by simp)
    rw [List.cons_append, hiu, cellE, ← hiu, ih, cell]
    rfl

/-- Birth times in the subtree of the Eve daughter `[j]` are shifted by her birth time. -/
theorem birthTimeE_daughter (α : ℝ) (e : Path) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (j : ℕ)
    (v : Ulam) :
    birthTimeE α e y ζ (v ++ [j]) = eveJumpTime e j +
      birthTime α (eveDaughterSize e j) (fun w => y (w ++ [j])) (fun w => ζ (w ++ [j])) v := by
  induction v with
  | nil => simp [birthTimeE, birthTime]
  | cons k v ih =>
    obtain ⟨i, u, hiu⟩ : ∃ i u, v ++ [j] = i :: u := List.exists_cons_of_ne_nil (by simp)
    rw [List.cons_append, hiu, birthTimeE, ← hiu, ih, cellE_daughter, birthTime, add_assoc]

end GrowthFragmentationMartingales.N28
