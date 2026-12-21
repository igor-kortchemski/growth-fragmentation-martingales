/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.Series
public import GrowthFragmentationMartingales.Proofs.T68.Turn
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace GrowthFragmentationMartingales.T68

/-- Consumption at an oriented step of the reference perimeter walk. The orientation
`true` means that a negative increment removes edges from the low side. -/
@[expose] def orientedConsumption (k : ℤ) (towardLow : Bool) : ℝ :=
  if towardLow = true ∧ k < 0 then -2 * k else 1

theorem one_le_orientedConsumption (k : ℤ) (b : Bool) : 1 ≤ orientedConsumption k b := by
  unfold orientedConsumption
  split
  · have hk : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith
  · exact le_rfl

/-- Averaging over a fair orientation gives a linear expression in the increment
and a correction supported on discoveries. -/
theorem orientedConsumption_average (k : ℤ) :
    (orientedConsumption k false + orientedConsumption k true) / 2 =
      1 / 2 - k + (if 0 ≤ k then (k : ℝ) + 1 / 2 else 0) := by
  by_cases hk : 0 ≤ k <;> simp [orientedConsumption, hk, not_lt.mpr, not_le.mp] <;> ring

/-- The fair-orientation mean for the paper's reference mass function, given its
normalization and its summable centered first moment. -/
theorem fairConsumptionMean_eq_aq {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    (hν : Summable (stepLaw q γ)) (hν₁ : ∑' k : ℤ, stepLaw q γ k = 1)
    (hM : Summable (fun k : ℤ => (k : ℝ) * stepLaw q γ k))
    (hM₀ : ∑' k : ℤ, (k : ℝ) * stepLaw q γ k = 0) :
    (∑' k : ℤ, ((orientedConsumption k false + orientedConsumption k true) / 2) *
      stepLaw q γ k) = aq q γ := by
  let corr : ℤ → ℝ := fun k =>
    (if 0 ≤ k then (k : ℝ) + 1 / 2 else 0) * stepLaw q γ k
  have hpos : (fun k : ℕ => corr k) =
      fun k : ℕ => (1 / 2) * ((2 * (k : ℝ) + 1) * stepLaw q γ k) := by
    funext k
    simp only [corr, Int.natCast_nonneg, ite_true, Int.cast_natCast]
    ring
  have hneg : (fun k : ℕ => corr (-(k + 1))) = fun _ : ℕ => 0 := by
    funext k
    have hk : ¬ (0 : ℤ) ≤ -(k + 1) := by omega
    simp only [corr, ite_eq_right hk, zero_mul]
  have hposSum : Summable (fun k : ℕ => corr k) := by
    rw [hpos]
    exact (summable_aqTerms hq hθ).mul_left _
  have hnegSum : Summable (fun k : ℕ => corr (-(k + 1))) := by
    rw [hneg]
    exact summable_zero
  have hsplit (k : ℤ) :
      ((orientedConsumption k false + orientedConsumption k true) / 2) * stepLaw q γ k =
        (1 / 2 * stepLaw q γ k - (k : ℝ) * stepLaw q γ k) + corr k := by
    rw [orientedConsumption_average]
    dsimp [corr]
    ring
  simp only [hsplit]
  rw [((hν.mul_left _).sub hM).tsum_add (.of_nat_of_neg_add_one hposSum hnegSum),
    (hν.mul_left _).tsum_sub hM, tsum_mul_left, hν₁, hM₀,
    tsum_of_nat_of_neg_add_one hposSum hnegSum, hpos, hneg, tsum_zero, tsum_mul_left,
    aq_eq_tsum hq hθ]
  ring

private theorem integral_of_fair_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℤ × Bool} (hZ : Measurable Z) {ν : ℤ → ℝ}
    (hLaw : ∀ k b, (μ.map Z).real {(k, b)} = ν k / 2)
    (f : ℤ × Bool → ℝ) (hf : Integrable (f ∘ Z) μ) :
    Summable (fun k : ℤ => ((f (k, false) + f (k, true)) / 2) * ν k) ∧
      (∫ w, f (Z w) ∂μ) = ∑' k : ℤ, ((f (k, false) + f (k, true)) / 2) * ν k := by
  let η := μ.map Z
  have hm : Measurable f := measurable_of_countable f
  have hη : Integrable f η := (integrable_map_measure hm.aestronglyMeasurable hZ.aemeasurable).2 hf
  let g : ℤ × Bool → ℝ := fun x => η.real {x} * f x
  have hg : Summable g := by
    have hh := hη
    rw [← Measure.sum_smul_dirac η] at hh
    apply Summable.of_norm_bounded (g := fun x => η.real {x} * ‖f x‖)
    · exact hh.summable_of_dirac
    · intro x
      simp only [g, norm_mul, Real.norm_of_nonneg measureReal_nonneg, le_refl]
  have hsum (k : ℤ) : (∑' b : Bool, g (k, b)) =
      ((f (k, false) + f (k, true)) / 2) * ν k := by
    simp only [tsum_fintype, Fintype.sum_bool, g, η, hLaw]
    ring
  exact ⟨hg.prod.congr hsum, by
    rw [← integral_map hZ.aemeasurable hm.aestronglyMeasurable, integral_countable hη]
    change (∑' x : ℤ × Bool, g x) = _
    rw [hg.tsum_prod]
    exact tsum_congr hsum⟩

/-- The one-turn estimate for the centered integrable reference walk with independent fair
orientations. The one-step law is specified by its joint masses. -/
theorem tendstoInMeasure_referenceTurn {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : ℕ → Ω → ℤ × Bool) (hm : ∀ i, Measurable (Z i))
    (hind : Pairwise fun i j => IndepFun (Z i) (Z j) μ)
    (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hLaw : ∀ k b, (μ.map (Z 0)).real {(k, b)} = stepLaw q γ k / 2)
    (hXi : Integrable (fun w => ((Z 0 w).1 : ℝ)) μ)
    (hX₀ : ∫ w, ((Z 0 w).1 : ℝ) ∂μ = 0) :
    TendstoInMeasure μ (fun p : ℕ => fun w =>
      (turnTime p (partialSum fun i => ((Z i w).1 : ℝ))
        (fun i => orientedConsumption (Z i w).1 (Z i w).2)
        (fun _i => one_le_orientedConsumption _ _) : ℝ) / p)
      atTop (fun _ => 2 / aq q γ) := by
  let fX : ℤ × Bool → ℝ := fun z => z.1
  let fC : ℤ × Bool → ℝ := fun z => orientedConsumption z.1 z.2
  have hmX : Measurable fX := measurable_of_countable fX
  have hmC : Measurable fC := measurable_of_countable fC
  have hCi : Integrable (fC ∘ Z 0) μ := by
    apply Integrable.mono' ((integrable_const 1).add (hXi.norm.const_mul 2))
      (hmC.comp (hm 0)).aestronglyMeasurable
    apply ae_of_all
    intro w
    change ‖orientedConsumption (Z 0 w).1 (Z 0 w).2‖ ≤ 1 + 2 * ‖((Z 0 w).1 : ℝ)‖
    rw [Real.norm_of_nonneg (zero_le_one.trans (one_le_orientedConsumption _ _))]
    unfold orientedConsumption
    split
    · rw [Real.norm_eq_abs]
      linarith [neg_abs_le ((Z 0 w).1 : ℝ)]
    · linarith [norm_nonneg ((Z 0 w).1 : ℝ)]
  obtain ⟨hν, hν₁⟩ := integral_of_fair_pair (hm 0) hLaw (fun _ => 1) (integrable_const 1)
  have he1 (k : ℤ) : (((1 : ℝ) + 1) / 2) * stepLaw q γ k = stepLaw q γ k := by ring
  simp only [he1, integral_const, probReal_univ, one_smul] at hν hν₁
  obtain ⟨hM, hM₀⟩ := integral_of_fair_pair (hm 0) hLaw fX hXi
  have heX (k : ℤ) : (((k : ℝ) + k) / 2) * stepLaw q γ k =
      (k : ℝ) * stepLaw q γ k := by ring
  simp only [fX, heX, hX₀] at hM hM₀
  have hCmean := (integral_of_fair_pair (hm 0) hLaw fC hCi).2
  change _ = ∑' k : ℤ, ((orientedConsumption k false + orientedConsumption k true) / 2) *
    stepLaw q γ k at hCmean
  rw [fairConsumptionMean_eq_aq hq hθ hν hν₁.symm hM hM₀.symm] at hCmean
  exact tendstoInMeasure_turnTime (fun i => fX ∘ Z i) (fun i => fC ∘ Z i)
    (fun _ _ => one_le_orientedConsumption _ _)
    (fun i => hmX.comp (hm i)) (fun i => hmC.comp (hm i)) hXi hCi
    (fun i j hij => (hind hij).comp hmX hmX) (fun i j hij => (hind hij).comp hmC hmC)
    (fun i => (hid i).comp hmX) (fun i => (hid i).comp hmC)
    hX₀ (by unfold aq; positivity) hCmean

end GrowthFragmentationMartingales.T68
