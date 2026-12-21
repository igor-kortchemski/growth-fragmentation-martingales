/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Defs.Spine
public import GrowthFragmentationMartingales.Proofs.L32.Subtree

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

variable {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}

/-- Observe an ancestral subtree in its own time and with its restricted drivers. -/
theorem subtreePop_eq_pop {u : Ulam} (hu : birthTime α x y ζ u ≠ ⊤) (t : ℝ≥0) :
    subtreePop α x y ζ u ((birthTime α x y ζ u).toNNReal + t) =
      pop α (N6.initialSize α x y ζ u) (fun v => y (v ++ u)) (fun v => ζ (v ++ u)) t := by
  let e : Ulam ≃ {v : Ulam // u <:+ v} :=
    Equiv.ofBijective (fun v => ⟨v ++ u, List.suffix_append v u⟩)
      ⟨fun _ _ h => List.append_cancel_right (congrArg Subtype.val h),
        fun v => by obtain ⟨w, hw⟩ := v.2; exact ⟨w, Subtype.ext hw⟩⟩
  ext A hA
  rw [pop, Measure.map_apply measurable_fst hA, enrichedPop, subtreePop,
    Measure.sum_apply _ hA, Measure.sum_apply _ (measurable_fst hA), ← e.tsum_eq]
  apply tsum_congr
  intro v
  let a := cellAt α (N6.initialSize α x y ζ u) (fun w => y (w ++ u)) (fun w => ζ (w ++ u)) v t
  change (if 0 < cellAt α x y ζ (v ++ u) ((birthTime α x y ζ u).toNNReal + t) then
    Measure.dirac (cellAt α x y ζ (v ++ u) ((birthTime α x y ζ u).toNNReal + t)) else 0) A =
      (if 0 < a then Measure.dirac (a, v.length) else 0) (Prod.fst ⁻¹' A)
  rw [N6.cellAt_subtree α x y ζ u v hu]
  by_cases ha : 0 < a
  · rw [ite_eq_left ha, ite_eq_left ha]
    rw [Measure.dirac_apply' _ hA, Measure.dirac_apply' _ (measurable_fst hA)]
    rfl
  · rw [ite_eq_right ha, ite_eq_right ha]
    simp

/-- At a nonswitch jump the side family is the newborn daughter's
growth-fragmentation with its subtree drivers and its own time origin. -/
theorem sideFamily_eq_pop_of_nonswitch {ℓ : ℕ → ℕ} {n j k : ℕ}
    (hk : labelDaughter α x y ζ ℓ n j = some k) (hne : k ≠ ℓ n)
    (hb : birthTime α x y ζ (k :: leafAncestor ℓ n) ≠ ⊤) :
    sideFamily α x y ζ ℓ n j =
      pop α (labelJumpSize α x y ζ ℓ n j)
        (fun v => y (v ++ k :: leafAncestor ℓ n)) (fun v => ζ (v ++ k :: leafAncestor ℓ n)) := by
  funext t
  simp only [sideFamily, hk, ite_eq_right hne, labelJumpSize, taggedJumpSize]
  exact subtreePop_eq_pop hb t

end GrowthFragmentationMartingales.N21
