/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.TreeSampling
public import GrowthFragmentationMartingales.Proofs.T42.SideFamily
public import GrowthFragmentationMartingales.Proofs.T42.TaggedObservation

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

open N6 (initialSize cell_subtree birthTime_subtree cellAt_subtree)

/-- Population readback below an arbitrary address of a subtree, in the
subtree's time coordinate. -/
theorem subtreePop_append {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {v : Ulam} (hv : birthTime α x y ζ v ≠ ⊤) (u : Ulam) (t : ℝ≥0) :
    subtreePop α x y ζ (u ++ v) ((birthTime α x y ζ v).toNNReal + t) =
      subtreePop α (initialSize α x y ζ v) (fun w => y (w ++ v))
        (fun w => ζ (w ++ v)) u t := by
  let e : {w : Ulam // u <:+ w} ≃ {w : Ulam // u ++ v <:+ w} :=
    Equiv.ofBijective (fun w => ⟨w.1 ++ v, by
      obtain ⟨p, hp⟩ := w.2
      exact ⟨p, by rw [← hp, List.append_assoc]⟩⟩) ⟨
        fun _ _ h => Subtype.ext (List.append_cancel_right (congrArg Subtype.val h)),
        fun w => by
          obtain ⟨p, hp⟩ := w.2
          exact ⟨⟨p ++ u, List.suffix_append p u⟩,
            Subtype.ext (by change (p ++ u) ++ v = w.1; rw [List.append_assoc, hp])⟩⟩
  ext A hA
  simp only [subtreePop, Measure.sum_apply _ hA]
  rw [← e.tsum_eq]
  apply tsum_congr
  intro w
  have he : (e w).1 = w.1 ++ v := rfl
  rw [he, cellAt_subtree α x y ζ v w.1 hv]

variable {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
variable (j : ℕ) (ℓ : ℕ → ℕ)

local notation "z" => initialSize α x y ζ [j]
local notation "y'" => (fun w => y (w ++ [j]))
local notation "ζ'" => (fun w => ζ (w ++ [j]))

/-- The suffix of the segment sequence is the selected daughter's
segment sequence. -/
theorem taggedSegment_prependTag (n : ℕ) :
    taggedSegment α x y ζ (prependTag j ℓ) (n + 1) = taggedSegment α z y' ζ' ℓ n := by
  unfold taggedSegment
  rw [leafAncestor_prependTag, cell_subtree]
  rfl

theorem labelSet_prependTag (n : ℕ) :
    labelSet α x y ζ (prependTag j ℓ) (n + 1) = labelSet α z y' ζ' ℓ n := by
  unfold labelSet
  rw [leafAncestor_prependTag, cell_subtree]
  rfl

theorem taggedJumpSize_prependTag (n k : ℕ) :
    taggedJumpSize α x y ζ (prependTag j ℓ) (n + 1) k = taggedJumpSize α z y' ζ' ℓ n k := by
  unfold taggedJumpSize
  rw [leafAncestor_prependTag, cell_subtree]
  rfl

theorem labelRank_prependTag (n k : ℕ) :
    labelRank α x y ζ (prependTag j ℓ) (n + 1) k = labelRank α z y' ζ' ℓ n k := by
  unfold labelRank
  simp_rw [labelSet_prependTag, taggedJumpSize_prependTag, leafAncestor_prependTag, cell_subtree]

theorem labelDaughter_prependTag (n r : ℕ) :
    labelDaughter α x y ζ (prependTag j ℓ) (n + 1) r = labelDaughter α z y' ζ' ℓ n r := by
  classical
  have he : (fun k => k ∈ labelSet α x y ζ (prependTag j ℓ) (n + 1) ∧
      labelRank α x y ζ (prependTag j ℓ) (n + 1) k = r) =
      (fun k => k ∈ labelSet α z y' ζ' ℓ n ∧ labelRank α z y' ζ' ℓ n k = r) := by
    funext k
    rw [labelSet_prependTag, labelRank_prependTag]
  exact congrArg (fun p : ℕ → Prop => if h : ∃ k, p k then some h.choose else none) he

theorem labelJumpSize_prependTag (n r : ℕ) :
    labelJumpSize α x y ζ (prependTag j ℓ) (n + 1) r = labelJumpSize α z y' ζ' ℓ n r := by
  unfold labelJumpSize
  rw [labelDaughter_prependTag]
  split <;> simp only [taggedJumpSize_prependTag]

/-- Side populations after the first switch are the corresponding frozen
labels of the selected daughter, with her own time origin. -/
theorem sideFamily_prependTag (n r : ℕ)
    (hj : birthTime α x y ζ [j] ≠ ⊤)
    (hn : birthTime α z y' ζ' (leafAncestor ℓ (n + 1)) ≠ ⊤) :
    sideFamily α x y ζ (prependTag j ℓ) (n + 1) r = sideFamily α z y' ζ' ℓ n r := by
  classical
  funext t
  unfold sideFamily
  rw [labelDaughter_prependTag]
  cases hD : labelDaughter α z y' ζ' ℓ n r with
  | none => rfl
  | some k =>
    have hm : k ∈ labelSet α z y' ζ' ℓ n := by
      unfold labelDaughter at hD
      split_ifs at hD with h
      exact (Option.some.inj hD) ▸ h.choose_spec.1
    let u := leafAncestor ℓ n
    let b := birthTime α x y ζ [j]
    let s := birthTime α z y' ζ' (ℓ n :: u)
    have hs : s ≠ ⊤ := by simpa only [s, u, leafAncestor_succ] using hn
    have hk : birthTime α z y' ζ' (k :: u) ≠ ⊤ := by
      have hh : birthTime α z y' ζ' (k :: u) ≤ s :=
        add_le_add_right (show negJumpTime (cell α z y' ζ' u) k ≤ _ from hm) _
      exact ne_top_of_le_ne_top hs hh
    change (if k = ℓ n then _ else _) = (if k = ℓ n then _ else _)
    by_cases htag : k = ℓ n
    · simp only [htag, ite_true]
      rw [leafAncestor_prependTag j ℓ n, leafAncestor_prependTag j ℓ (n + 1),
        birthTime_subtree α x y ζ, leafAncestor_succ ℓ n]
      have hbs : (b + s).toNNReal = b.toNNReal + s.toNNReal := ENNReal.toNNReal_add hj hs
      have hsum : ∀ i : ℕ, (↑(b + s).toNNReal : ℝ≥0∞) <
          birthTime α x y ζ (i :: (u ++ [j])) ↔
          (s.toNNReal : ℝ≥0∞) < birthTime α z y' ζ' (i :: u) := by
        intro i
        rw [← List.cons_append, birthTime_subtree, hbs, ENNReal.coe_add, ENNReal.coe_toNNReal hj,
          ENNReal.add_lt_add_iff_left hj]
      change
        (if 0 < cellAt α x y ζ (u ++ [j]) ((b + s).toNNReal + t) then _ else _) +
          (Measure.sum fun i : {i : ℕ // (↑(b + s).toNNReal : ℝ≥0∞) <
              birthTime α x y ζ (i :: (u ++ [j]))} => _) = _
      have ht : (b + s).toNNReal + t = b.toNNReal + (s.toNNReal + t) := by rw [hbs, add_assoc]
      rw [ht]
      rw [cellAt_subtree α x y ζ [j] u hj]
      congr 1
      ext A hA
      simp only [Measure.sum_apply _ hA]
      let e : {i : ℕ // (s.toNNReal : ℝ≥0∞) < birthTime α z y' ζ' (i :: u)} ≃
          {i : ℕ // (↑(b + s).toNNReal : ℝ≥0∞) <
            birthTime α x y ζ (i :: (u ++ [j]))} :=
        ⟨fun i => ⟨i.1, (hsum i).mpr i.2⟩, fun i => ⟨i.1, (hsum i).mp i.2⟩,
          fun _ => rfl, fun _ => rfl⟩
      rw [← e.tsum_eq]
      apply tsum_congr
      intro i
      change subtreePop α x y ζ (i.1 :: (u ++ [j])) (b.toNNReal + (s.toNNReal + t)) A = _
      rw [← List.cons_append, subtreePop_append hj]
    · simp only [htag, ite_false, leafAncestor_prependTag]
      rw [← List.cons_append, birthTime_subtree]
      change subtreePop α x y ζ ((k :: u) ++ [j])
        ((b + birthTime α z y' ζ' (k :: u)).toNNReal + t) = _
      rw [ENNReal.toNNReal_add hj hk, add_assoc, subtreePop_append hj]

end GrowthFragmentationMartingales.N21
