/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.SideFamily
public import GrowthFragmentationMartingales.Proofs.T42.TaggedPath
public import GrowthFragmentationMartingales.Proofs.S42.EveDecomposition

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N28

open N6 N20 N21

/-- The point mass of a living cell. -/
noncomputable def liveAtom (z : ℝ) : Measure ℝ :=
  open Classical in
  if 0 < z then Measure.dirac z else 0

variable {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}

/-- Every cell in a subtree is its root or belongs to exactly one direct daughter's subtree. -/
theorem subtreePop_eq_atom_add_daughters (u : Ulam) (t : ℝ≥0) :
    subtreePop α x y ζ u t =
      liveAtom (cellAt α x y ζ u t) + Measure.sum (fun j => subtreePop α x y ζ (j :: u) t) := by
  classical
  let he (v : Ulam) : Ulam ≃ {w : Ulam // v <:+ w} :=
    Equiv.ofBijective (fun w => ⟨w ++ v, List.suffix_append w v⟩)
      ⟨fun _ _ h => List.append_cancel_right (congrArg Subtype.val h),
        fun w => by obtain ⟨p, hp⟩ := w.2; exact ⟨p, Subtype.ext hp⟩⟩
  ext S hS
  have hsub (v : Ulam) : subtreePop α x y ζ v t S =
      ∑' w : Ulam, liveAtom (cellAt α x y ζ (w ++ v) t) S := by
    rw [subtreePop, Measure.sum_apply _ hS, ← (he v).tsum_eq]
    apply tsum_congr
    intro w
    rfl
  rw [hsub, Measure.add_apply, Measure.sum_apply _ hS, tsum_root_add_rows]
  congr 1
  apply tsum_congr
  intro j
  rw [hsub]
  apply tsum_congr
  intro w
  rw [List.append_assoc]
  rfl

/-- The subtree vanishes before its root is born, even when the birth time is infinite. -/
theorem subtreePop_eq_zero_before_birth {u : Ulam} {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < birthTime α x y ζ u) : subtreePop α x y ζ u t = 0 := by
  unfold subtreePop
  apply Measure.sum_eq_zero.mpr
  intro w
  obtain ⟨v, hv⟩ := w.2
  have hb : (t : ℝ≥0∞) < birthTime α x y ζ w.1 := by
    rw [← hv, birthTime_subtree]
    exact ht.trans_le (le_add_right le_rfl)
  simp [cellAt, hb.not_ge]

/-- At each ancestral generation, group the mother and the later daughters at the
switch time. Each earlier daughter contributes its own subtree at its birth time. -/
noncomputable def sidePopulationAt (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞)
    (ℓ : ℕ → ℕ) (n : ℕ) (t : ℝ≥0) : Measure ℝ :=
  let u := leafAncestor ℓ n
  let b := birthTime α x y ζ (leafAncestor ℓ (n + 1))
  let early := Measure.sum fun j : {j : ℕ // j ≠ ℓ n ∧ birthTime α x y ζ (j :: u) ≤ b} =>
    subtreePop α x y ζ (j.1 :: u) t
  if b ≤ (t : ℝ≥0∞) then
    (liveAtom (cellAt α x y ζ u t) +
      Measure.sum fun j : {j : ℕ // b < birthTime α x y ζ (j :: u)} =>
        subtreePop α x y ζ (j.1 :: u) t) + early
  else early

/-- The switch partitions a subtree into the continuation and the side population. -/
theorem subtreePop_eq_side_add_continuation (ℓ : ℕ → ℕ) (n : ℕ) (t : ℝ≥0)
    (hb : birthTime α x y ζ (leafAncestor ℓ (n + 1)) ≤ (t : ℝ≥0∞)) :
    subtreePop α x y ζ (leafAncestor ℓ n) t =
      sidePopulationAt α x y ζ ℓ n t + subtreePop α x y ζ (leafAncestor ℓ (n + 1)) t := by
  classical
  let u := leafAncestor ℓ n
  let b := birthTime α x y ζ (leafAncestor ℓ (n + 1))
  let F (j : ℕ) := subtreePop α x y ζ (j :: u) t
  let A : Set ℕ := {j | j ≠ ℓ n ∧ birthTime α x y ζ (j :: u) ≤ b}
  let B : Set ℕ := {j | b < birthTime α x y ζ (j :: u)}
  simp only [sidePopulationAt, hb, ite_true]
  rw [subtreePop_eq_atom_add_daughters]
  change liveAtom (cellAt α x y ζ u t) + Measure.sum F =
    ((liveAtom (cellAt α x y ζ u t) + Measure.sum (fun j : B => F j)) +
      Measure.sum (fun j : A => F j)) + _
  rw [N21.leafAncestor_succ]
  ext S hS
  simp only [Measure.add_apply, Measure.sum_apply _ hS]
  rw [tsum_subtype B (fun j => F j S), tsum_subtype A (fun j => F j S)]
  have hsum : (∑' j, F j S) = (∑' j, B.indicator (fun i => F i S) j) +
      (∑' j, A.indicator (fun i => F i S) j) + F (ℓ n) S := by
    have hsingle : (∑' j : ℕ, if j = ℓ n then F j S else 0) = F (ℓ n) S  := tsum_ite_eq (ℓ n) (fun j => F j S)
    nth_rw 1 [← hsingle]
    rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
    apply tsum_congr
    intro j
    have hcut : birthTime α x y ζ (ℓ n :: u) = b := by rw [← N21.leafAncestor_succ]
    by_cases hj : j = ℓ n
    · subst j
      simp [A, B, hcut]
    · rcases le_or_gt (birthTime α x y ζ (j :: u)) b with h | h
      · simp [A, B, hj, h, h.not_gt]
      · simp [A, B, hj, h, h.not_ge]
  rw [hsum]
  change _ = liveAtom (cellAt α x y ζ u t) S + _ + _ + F (ℓ n) S
  ac_rfl

/-- On the observed ancestral interval, the remaining mother is the tagged cell.
The daughters after the next switch have yet to be born. -/
theorem subtreePop_eq_tagged_add_side (ℓ : ℕ → ℕ) (n : ℕ) (t : ℝ≥0)
    (hb : birthTime α x y ζ (leafAncestor ℓ n) ≤ t)
    (ht : (t : ℝ≥0∞) < birthTime α x y ζ (leafAncestor ℓ (n + 1))) :
    subtreePop α x y ζ (leafAncestor ℓ n) t =
      liveAtom (taggedPath α x y ζ ℓ t).1 + sidePopulationAt α x y ζ ℓ n t := by
  classical
  let u := leafAncestor ℓ n
  let b := birthTime α x y ζ (leafAncestor ℓ (n + 1))
  let F (j : ℕ) := subtreePop α x y ζ (j :: u) t
  let A : Set ℕ := {j | j ≠ ℓ n ∧ birthTime α x y ζ (j :: u) ≤ b}
  rw [subtreePop_eq_atom_add_daughters, taggedPath_eq_of_birthInterval hb ht]
  simp only [sidePopulationAt, ht.not_ge, ite_false]
  apply congrArg (liveAtom (cellAt α x y ζ u t) + ·)
  change Measure.sum F = Measure.sum (fun j : A => F j)
  ext S hS
  rw [Measure.sum_apply _ hS, Measure.sum_apply _ hS, tsum_subtype A (fun j => F j S)]
  apply tsum_congr
  intro j
  by_cases hj : j ∈ A
  · rw [indicator_of_mem hj]
  · rw [indicator_of_notMem hj]
    have hbefore : (t : ℝ≥0∞) < birthTime α x y ζ (j :: u) := by
      by_cases h : j = ℓ n
      · rw [h, ← N21.leafAncestor_succ]
        exact ht
      · exact ht.trans (lt_of_not_ge (fun hh => hj ⟨h, hh⟩))
    simp [F, subtreePop_eq_zero_before_birth hbefore]

/-- A population observation is the tagged cell and the side populations along
the finite observed part of the ancestral line. -/
theorem pop_eq_tagged_add_side (ℓ : ℕ → ℕ) (n : ℕ) (t : ℝ≥0)
    (hb : birthTime α x y ζ (leafAncestor ℓ n) ≤ t)
    (ht : (t : ℝ≥0∞) < birthTime α x y ζ (leafAncestor ℓ (n + 1))) :
    pop α x y ζ t = liveAtom (taggedPath α x y ζ ℓ t).1 +
      ∑ i ∈ Finset.range (n + 1), sidePopulationAt α x y ζ ℓ i t := by
  classical
  have hroot : pop α x y ζ t = subtreePop α x y ζ [] t := by
    have hz : birthTime α x y ζ [] ≠ ⊤ := by simp [birthTime]
    simpa [birthTime, initialSize] using (subtreePop_eq_pop (α := α) (x := x)
      (y := y) (ζ := ζ) hz t).symm
  have htel (m : ℕ) (hm : m ≤ n) :
      pop α x y ζ t = (∑ i ∈ Finset.range m, sidePopulationAt α x y ζ ℓ i t) +
        subtreePop α x y ζ (leafAncestor ℓ m) t := by
    induction m with
    | zero => simpa using hroot
    | succ k ih =>
      rw [ih (Nat.le_of_succ_le hm), subtreePop_eq_side_add_continuation ℓ k t
        ((N21.monotone_leafAncestor_birthTime hm).trans hb), Finset.sum_range_succ, add_assoc]
  rw [htel n le_rfl, subtreePop_eq_tagged_add_side ℓ n t hb ht, Finset.sum_range_succ]
  ac_rfl

end GrowthFragmentationMartingales.N28
