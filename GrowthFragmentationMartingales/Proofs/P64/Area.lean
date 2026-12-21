/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P64.History
public import GrowthFragmentationMartingales.Proofs.P64.Limit
public import GrowthFragmentationMartingales.Proofs.P63.PointedLaw

public section

open MeasureTheory Filter Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P64

/-- All cycle values are nonnegative, including on maps outside the finite law. -/
theorem cycleMart_nonneg (A : EdgePeelingAlgorithm) {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (n : ℕ) (m : BMap) : 0 ≤ A.cycleMart q γ n m := by
  unfold EdgePeelingAlgorithm.cycleMart
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  have hg := hq.2.2.1
  apply Finset.sum_nonneg
  intro i _
  unfold fUp hUp hDown
  positivity

/-- All area values are nonnegative, including on maps outside the finite law. -/
theorem areaMart_nonneg (A : EdgePeelingAlgorithm) {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (n : ℕ) (m : BMap) : 0 ≤ A.areaMart q γ n m := by
  unfold EdgePeelingAlgorithm.areaMart
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  refine add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => ?_)
  have hg := hq.2.2.1
  unfold fDown hDown
  positivity

/-- On a finite-reference exploration event the volume integral agrees with
the area's predicted value times the event's probability. -/
theorem setIntegral_card_vertex_explore {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ) (A : EdgePeelingAlgorithm)
    {m : BMap} [Finite m.Dart] (hp : m.perimeter = 2 * ℓ) (n : ℕ) :
    let S := {u | (A.explore m n).Same (A.explore u n)}
    ∫ u in S, (Nat.card u.Vertex : ℝ) ∂boltzmannLaw q ℓ =
      (boltzmannLaw q ℓ).real S * A.areaMart q γ n m := by
  intro S
  have hS := A.filtration.le n _ (measurableSet_filtration_explore A m n)
  have h := P63.pointedBoltzmannLaw_explore hq A n ℓ hp
  have he : pointedBoltzmannLaw q ℓ {p | p.map ∈ S} =
      ENNReal.ofReal (A.areaMart q γ n m / fDown q γ ℓ) * boltzmannLaw q ℓ S := by
    unfold EdgePeelingAlgorithm.areaMart
    rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
    exact h
  have hpos := P63.fDown_pos hq hℓ
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => Nat.cast_nonneg _)
      (integrable_card_vertex hq hℓ).integrableOn.aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast]
  rw [lintegral_card_vertex_eq_pointed hq hℓ hS, he]
  simp only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos.le,
    ENNReal.toReal_ofReal (div_nonneg (areaMart_nonneg A hq n m) hpos.le)]
  field_simp

/-- At each positive-mass exploration event the conditional expectation agrees
at the finite reference map with the area value. -/
theorem areaMart_eq_condExp_of_explore_pos {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ) (A : EdgePeelingAlgorithm)
    {m : BMap} [Finite m.Dart] (hp : m.perimeter = 2 * ℓ) (n : ℕ)
    (hpos : 0 < boltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u n)}) :
    A.areaMart q γ n m =
      (boltzmannLaw q ℓ)[(fun u => (Nat.card u.Vertex : ℝ)) | A.filtration n] m := by
  let μ := boltzmannLaw q ℓ
  let : IsProbabilityMeasure μ := isProbabilityMeasure_boltzmannLaw hq hℓ
  let V (u : BMap) : ℝ := Nat.card u.Vertex
  let g := μ[V | A.filtration n]
  let S := {u | (A.explore m n).Same (A.explore u n)}
  have hS : MeasurableSet[A.filtration n] S := measurableSet_filtration_explore A m n
  have hg : StronglyMeasurable[A.filtration n] g := stronglyMeasurable_condExp
  have hgS : ∀ u ∈ S, g u = g m := by
    intro u hu
    exact (mem_filtration_iff_of_explore_same A hu
      (hg.measurable (measurableSet_singleton (g m)))).mp (mem_singleton _)
  have he : ∫ u in S, g u ∂μ = ∫ _ in S, g m ∂μ :=
    setIntegral_congr_fun (A.filtration.le n _ hS) hgS
  rw [setIntegral_const, smul_eq_mul] at he
  rw [setIntegral_condExp (A.filtration.le n) (integrable_card_vertex hq hℓ) hS,
    setIntegral_card_vertex_explore hq hℓ A hp n] at he
  have hreal : 0 < μ.real S := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  exact mul_left_cancel₀ hreal.ne' he

/-- The area observable is the conditional expectation of the volume. -/
theorem ae_areaMart_eq_condExp {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ) (A : EdgePeelingAlgorithm) (n : ℕ) :
    A.areaMart q γ n =ᵐ[boltzmannLaw q ℓ]
      (boltzmannLaw q ℓ)[(fun u => (Nat.card u.Vertex : ℝ)) | A.filtration n] := by
  filter_upwards [ae_finiteDart_perimeter_boltzmannLaw q ℓ, ae_exists_positive_class q ℓ]
    with m ⟨hm, hp⟩ ⟨x, hw, hxm⟩
  let : Finite m.Dart := hm
  let m₀ := Quotient.out x.val
  let : Finite m₀.Dart := P63.allMapClasses_out_finite x
  let S := {u | (A.explore m n).Same (A.explore u n)}
  have h₀ : m₀ ∈ S := by
    apply same_symm (P63.valid_of_edgeReachable (P63.perimeter_pos m₀)
      (P63.explore_reachable A m₀ n)) (P63.valid_of_edgeReachable (P63.perimeter_pos m)
      (P63.explore_reachable A m n))
    exact P63.explore_same_of_finiteIso A hxm n
  have hS := A.filtration.le n _ (measurableSet_filtration_explore A m n)
  apply areaMart_eq_condExp_of_explore_pos hq hℓ A hp n
  change 0 < boltzmannLaw q ℓ S
  rw [boltzmannLaw, Measure.sum_apply _ hS]
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum x)
  rw [Measure.smul_apply, Measure.dirac_apply' _ hS, indicator_of_mem h₀, smul_eq_mul, Pi.one_apply, mul_one]
  exact ENNReal.div_pos hw.ne' (P63.partWfull_ne_top hq hℓ)

/-- The area observable is integrable at every exploration time. -/
theorem integrable_areaMart {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (A : EdgePeelingAlgorithm) (n : ℕ) :
    Integrable (A.areaMart q γ n) (boltzmannLaw q ℓ) :=
  integrable_condExp.congr (ae_areaMart_eq_condExp hq hℓ A n).symm

/-- The area observable satisfies the martingale conditional-expectation identity. -/
theorem condExp_areaMart {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (A : EdgePeelingAlgorithm) {i j : ℕ} (hij : i ≤ j) :
    (boltzmannLaw q ℓ)[A.areaMart q γ j | A.filtration i] =ᵐ[boltzmannLaw q ℓ]
      A.areaMart q γ i := by
  let : IsProbabilityMeasure (boltzmannLaw q ℓ) := isProbabilityMeasure_boltzmannLaw hq hℓ
  exact (condExp_congr_ae (ae_areaMart_eq_condExp hq hℓ A j)).trans <|
    (condExp_condExp_of_le (A.filtration.mono hij) (A.filtration.le j)).trans <|
      (ae_areaMart_eq_condExp hq hℓ A i).symm

end GrowthFragmentationMartingales.P64
