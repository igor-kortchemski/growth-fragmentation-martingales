/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.PrefixTurn
public import GrowthFragmentationMartingales.Proofs.T68.ReferencePrefix
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Integral.Indicator

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68

/-- The signed walk reconstructed from the categorical observations. -/
@[expose] def prefixSignedPerimeter {p : ℕ} (w : TurnPrefix p) (i : ℕ) : ℤ :=
  (p : ℤ) + ∑ j ∈ Finset.range i, (prefixLetter w j).increment

@[expose] def prefixPerimeter {p : ℕ} (w : TurnPrefix p) (i : ℕ) : ℕ :=
  (prefixSignedPerimeter w i).toNat

/-- Admissibility and uniform perimeter localization of a complete word. -/
@[expose] def turnWindow (δ : ℝ) (p : ℕ) : Set (TurnPrefix p) :=
  {w | 0 < p ∧ (∀ i, (w i).isSome) ∧
    (∀ i ≤ 2*p, 3*p ≤ 4 * (prefixPerimeter w i) ∧ 4 * (prefixPerimeter w i) ≤ 5*p) ∧
    ∀ i ≤ 2*p, |(prefixPerimeter w i : ℝ) / p - 1| ≤ δ}


theorem prefixPerimeter_zero {p : ℕ} (w : TurnPrefix p) : prefixPerimeter w 0 = p := by
  simp [prefixPerimeter, prefixSignedPerimeter]

theorem prefixSignedPerimeter_nonneg {δ : ℝ} {p : ℕ} {w : TurnPrefix p}
    (hw : w ∈ turnWindow δ p) {i : ℕ} (hi : i ≤ 2*p) :
    0 ≤ prefixSignedPerimeter w i := by
  have H := (hw.2.2.1 i hi).1
  unfold prefixPerimeter at H
  have hp := hw.1
  omega

theorem prefixPerimeter_succ {δ : ℝ} {p : ℕ} {w : TurnPrefix p}
    (hw : w ∈ turnWindow δ p) {i : ℕ} (hi : i < 2*p) :
    (prefixPerimeter w (i + 1) : ℤ) = prefixPerimeter w i + (prefixLetter w i).increment := by
  unfold prefixPerimeter
  rw [Int.toNat_of_nonneg (prefixSignedPerimeter_nonneg hw hi.le),
    Int.toNat_of_nonneg (prefixSignedPerimeter_nonneg hw (Nat.succ_le_of_lt hi))]
  simp only [prefixSignedPerimeter, Finset.sum_range_succ, add_assoc]

theorem prefixLetter_observed {δ : ℝ} {p : ℕ} {w : TurnPrefix p}
    (hw : w ∈ turnWindow δ p) (i : Fin (2*p)) : w i = some (prefixLetter w i.val) := by
  have H := hw.2.1 i
  cases h : w i with
  | none => simp [h] at H
  | some a => simp [prefixLetter, i.isLt, h]

private theorem signedPerimeter_reference {Ω : Type*} (Z : ℕ → Ω → ℤ × Bool) (x : Ω)
    {p i : ℕ} (hi : i ≤ 2*p) :
    (prefixSignedPerimeter (referenceTurnPrefix Z p x) i : ℝ) =
      p + partialSum (fun j => ((Z j x).1 : ℝ)) i := by
  simp only [prefixSignedPerimeter, Int.cast_add, Int.cast_natCast, Int.cast_sum, partialSum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [reference_prefixLetter Z p x j ((Finset.mem_range.mp hj).trans_le hi), ofReference_increment]

private theorem reference_mem_window {Ω : Type*} (Z : ℕ → Ω → ℤ × Bool) (x : Ω)
    {δ : ℝ} {p : ℕ} (hp : 0 < p)
    (hδ : ∀ i ≤ 2*p, |partialSum (fun j => ((Z j x).1 : ℝ)) i| ≤ min (1/4) δ * p) :
    referenceTurnPrefix Z p x ∈ turnWindow δ p := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have H (i : ℕ) (hi : i ≤ 2*p) := signedPerimeter_reference Z x hi
  have hb (i : ℕ) (hi : i ≤ 2*p) :
      |partialSum (fun j => ((Z j x).1 : ℝ)) i| ≤ (1/4) * p :=
    (hδ i hi).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hp'.le)
  have hc (i : ℕ) (hi : i ≤ 2*p) :
      (prefixPerimeter (referenceTurnPrefix Z p x) i : ℝ) =
        p + partialSum (fun j => ((Z j x).1 : ℝ)) i := by
    have hh := (abs_le.mp (hb i hi)).1
    have hpos : (0 : ℝ) ≤ (prefixSignedPerimeter (referenceTurnPrefix Z p x) i : ℝ) := by
      rw [H i hi]
      linarith
    have hn : (0 : ℤ) ≤ prefixSignedPerimeter (referenceTurnPrefix Z p x) i := by
      exact_mod_cast hpos
    rw [prefixPerimeter, ← Int.cast_natCast, Int.toNat_of_nonneg hn, H i hi]
  refine ⟨hp, fun _ => rfl, ?_, ?_⟩
  · intro i hi
    have hh := abs_le.mp (hb i hi)
    have hl : (3:ℝ)*p ≤ 4 * (prefixPerimeter (referenceTurnPrefix Z p x) i : ℝ) := by rw [hc i hi]; linarith [hh.1]
    have hu : (4:ℝ) * (prefixPerimeter (referenceTurnPrefix Z p x) i : ℝ) ≤ 5*p := by rw [hc i hi]; linarith [hh.2]
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  · intro i hi
    rw [hc i hi, add_div, div_self hp'.ne', add_comm 1, add_sub_cancel_right, abs_div, abs_of_pos hp',
      div_le_iff₀ hp']
    exact (hδ i hi).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hp'.le)

theorem tendsto_reference_window {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (Z : ℕ → Ω → ℤ × Bool)
    (hi : Integrable (fun x => ((Z 0 x).1 : ℝ)) μ)
    (hind : Pairwise fun i j => IndepFun (Z i) (Z j) μ)
    (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hc : ∫ x, ((Z 0 x).1 : ℝ) ∂μ = 0)
    (hm : ∀ i, Measurable (Z i)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun p => μ (referenceTurnPrefix Z p ⁻¹' (turnWindow δ p)ᶜ)) atTop (𝓝 0) := by
  have hme (p : ℕ) : MeasurableSet (referenceTurnPrefix Z p ⁻¹' (turnWindow δ p)ᶜ) :=
    (measurable_pi_iff.mpr fun (i : Fin (2*p)) => (measurable_of_countable (fun z =>
      some (OrientedStep.ofReference z))).comp (hm i.val)) (Set.to_countable _).measurableSet
  rw [← measure_empty (μ := μ)]
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty hme
  let f : ℤ × Bool → ℝ := fun z => z.1
  have hf : Measurable f := measurable_of_countable f
  filter_upwards [ae_eventually_perimeter_window (fun i x => f (Z i x)) hi
    (fun i j h => (hind h).comp hf hf) (fun i => (hid i).comp hf) hc
    (lt_min (by norm_num : (0:ℝ) < 1/4) hδ)] with x hx
  filter_upwards [hx, eventually_gt_atTop (0 : ℕ)] with p hp hp0
  simpa only [mem_empty_iff_false, iff_false, mem_preimage, mem_compl_iff, not_not] using
    reference_mem_window Z x hp0 hp

end GrowthFragmentationMartingales.T68
