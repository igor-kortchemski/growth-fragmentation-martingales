/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.LargestRows
public import SelfSimilarMarkovChains.Proofs.ChainBasic

public section

open Set MeasureTheory Filter SelfSimilarMarkovChains ProbabilityTheory
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P66

/-- After translating the perimeter by one, the cemetery state is
absorbing. -/
theorem perimeterKernel_one_apply_of_ne {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (rule : PerimeterRule) {k : ℕ+} (hk : k ≠ 1) :
    perimeterKernel hq rule 1 k = 0 := by
  have he : (k : ℕ) - 1 ≠ 0 := by
    intro he
    apply hk
    apply Subtype.ext
    have := k.pos
    change (k : ℕ) = 1
    omega
  simp [perimeterKernel_apply, shiftedPerimeterAtom, perimeterAtom, he]

/-- A chain with a zero probability of leaving state one stays at one
almost surely whenever it reaches that state. -/
theorem ae_absorb_one_of_isChain {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℕ+ → PMF ℕ+} {n : ℕ+} {X : ℕ → Ω → ℕ+} (hX : IsChain p n X μ)
    (habs : ∀ k : ℕ+, k ≠ 1 → p 1 k = 0) :
    ∀ᵐ w ∂μ, ∀ i j : ℕ, i ≤ j → X i w = 1 → X j w = 1 := by
  classical
  have hstep (i : ℕ) : ∀ᵐ w ∂μ, X i w = 1 → X (i + 1) w = 1 := by
    let B (x : Fin (i + 2) → ℕ+) := {w : Ω | ∀ k (hk : k ≤ i + 1), X k w = x ⟨k, by omega⟩}
    have hB (x : Fin (i + 2) → ℕ+) (hi : x ⟨i, by omega⟩ = 1)
        (hj : x ⟨i + 1, by omega⟩ ≠ 1) : μ (B x) = 0 := by
      let z (k : ℕ) := if h : k < i + 2 then x ⟨k, h⟩ else 1
      have he : B x = {w : Ω | ∀ k ≤ i + 1, X k w = z k} := by
        ext w
        constructor <;> intro H k hk <;> simpa only [z, dite_eq_left (by omega : k < i + 2)] using H k hk
      rw [he, hX.step i z]
      have he₁ : z i = 1 := by simpa only [z, dite_eq_left (by omega : i < i + 2)] using hi
      have he₂ : z (i + 1) ≠ 1 := by
        simpa only [z, dite_eq_left (by omega : i + 1 < i + 2)] using hj
      rw [he₁, habs _ he₂, mul_zero]
    rw [ae_iff]
    let J := {x : Fin (i + 2) → ℕ+ // x ⟨i, by omega⟩ = 1 ∧ x ⟨i + 1, by omega⟩ ≠ 1}
    have hsub : {w : Ω | ¬ (X i w = 1 → X (i + 1) w = 1)} ⊆ ⋃ x : J, B x := by
      intro w hw
      have he := not_imp.mp hw
      let x : J := ⟨fun k => X k.val w, he⟩
      exact mem_iUnion.mpr ⟨x, fun _ _ => rfl⟩
    exact measure_mono_null hsub (measure_iUnion_null fun x => hB x x.2.1 x.2.2)
  filter_upwards [ae_all_iff.mpr hstep] with w hw
  intro i j hij hi
  induction j, hij using Nat.le_induction with
  | base => exact hi
  | succ j _ ih => exact hw j ih

/-- On a path that stays at one after reaching it, stopping at one has no
effect. -/
theorem stoppedChain_one_eq_of_absorb {Ω : Type*} {X : ℕ → Ω → ℕ+} {w : Ω}
    (h : ∀ i j : ℕ, i ≤ j → X i w = 1 → X j w = 1) :
    ∀ k, stoppedChain X 1 k w = X k w := by
  intro k
  by_cases hk : (k : ℕ∞) ≤ returnTime X 1 w
  · simp [stoppedChain, min_eq_left hk]
  · have hk' : returnTime X 1 w < (k : ℕ∞) := lt_of_not_ge hk
    have hf := ne_top_of_lt hk'
    have he : returnTime X 1 w = hittingAfter X (Iic (1 : ℕ+)) 1 w :=
      ChainBasic.returnTime_eq_hittingAfter X 1 w
    have hhit : hittingAfter X (Iic (1 : ℕ+)) 1 w ≠ ⊤ := he ▸ hf
    have hmem := hittingAfter_mem_set_of_ne_top hhit
    let j := (returnTime X 1 w).toNat
    have hj : (j : ℕ∞) = returnTime X 1 w := ENat.natCast_toNat hf
    have hj' : ((j : ℕ) : WithTop ℕ) = returnTime X 1 w := hj
    rw [← he, ← hj'] at hmem
    simp only [mem_Iic] at hmem
    have hj₁ : X j w = 1 := le_antisymm hmem one_le
    have hjk : j ≤ k := ENat.toNat_le_of_le_natCast hk'.le
    rw [stoppedChain, min_eq_right hk'.le]
    exact hj₁.trans (h j k hjk hj₁).symm

/-- The stopped and original perimeter chains agree almost surely. -/
theorem ae_stoppedChain_perimeterKernel_eq {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : PerimeterRule)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ+} {X : ℕ → Ω → ℕ+}
    (hX : IsChain (perimeterKernel hq rule) n X μ) :
    ∀ᵐ w ∂μ, ∀ k, stoppedChain X 1 k w = X k w :=
  (ae_absorb_one_of_isChain hX (fun _ => perimeterKernel_one_apply_of_ne hq rule)).mono
    fun _ h => stoppedChain_one_eq_of_absorb h

end GrowthFragmentationMartingales.P66
