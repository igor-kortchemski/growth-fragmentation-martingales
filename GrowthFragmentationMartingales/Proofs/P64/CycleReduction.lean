/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P64.Adapted

public section

open MeasureTheory Set Filter PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Function

namespace GrowthFragmentationMartingales.P64

/-- Under the finite law, every filtration event is a countable union of
finite-reference state events up to a null set. Equality of nonnegative
integrals on those state events thus implies equality on the filtration. -/
theorem setLIntegral_eq_of_explore_events {q : ℕ → ℝ≥0} {ℓ : ℕ}
    (A : EdgePeelingAlgorithm) (n : ℕ) {f g : BMap → ℝ≥0∞}
    (h : ∀ (m : BMap) [Finite m.Dart], m.perimeter = 2 * ℓ →
      let S := {u | (A.explore m n).Same (A.explore u n)}
      (∫⁻ u in S, f u ∂boltzmannLaw q ℓ) = ∫⁻ u in S, g u ∂boltzmannLaw q ℓ)
    {T : Set BMap} (hT : MeasurableSet[A.filtration n] T) :
    (∫⁻ u in T, f u ∂boltzmannLaw q ℓ) = ∫⁻ u in T, g u ∂boltzmannLaw q ℓ := by
  let μ := boltzmannLaw q ℓ
  let : Countable (allMapClasses ℓ) := P63.countable_allMapClasses ℓ
  let E (m : BMap) : Set BMap := {u | (A.explore m n).Same (A.explore u n)}
  let : Countable (range (fun x : allMapClasses ℓ => E (Quotient.out x.val))) :=
    (countable_range _).to_subtype
  let X := {s : range (fun x : allMapClasses ℓ => E (Quotient.out x.val)) // s.val ⊆ T}
  let : Countable X := inferInstanceAs (Countable {s : range (fun x : allMapClasses ℓ =>
    E (Quotient.out x.val)) // s.val ⊆ T})
  let U := ⋃ x : X, x.val.val
  have hvalid (v : BMap) := P63.valid_of_edgeReachable (P63.perimeter_pos v)
    (P63.explore_reachable A v n)
  have heq {m v u : BMap} (hm : u ∈ E m) (hv : u ∈ E v) : E m = E v := by
    have hmv := same_trans (hvalid m) hm (same_symm (hvalid v) (hvalid u) hv)
    ext w
    exact ⟨fun hw => same_trans (hvalid v) (same_symm (hvalid m) (hvalid v) hmv) hw,
      fun hw => same_trans (hvalid m) hmv hw⟩
  have hU : U =ᵐ[μ] T := by
    filter_upwards [ae_exists_positive_class q ℓ] with m ⟨x, _, hm⟩
    let m₀ := Quotient.out x.val
    let : Finite m₀.Dart := P63.allMapClasses_out_finite x
    have hx : m ∈ E m₀ := P63.explore_same_of_finiteIso A hm n
    apply propext
    refine ⟨fun hh => ?_, fun hh => ?_⟩
    · obtain ⟨a, ha⟩ := mem_iUnion.mp hh
      exact a.property ha
    · have h₀ : m₀ ∈ T := (mem_filtration_iff_of_explore_same A hx hT).mpr hh
      have hsub : E m₀ ⊆ T := fun _ hu => (mem_filtration_iff_of_explore_same A hu hT).mp h₀
      exact mem_iUnion.mpr ⟨⟨⟨E m₀, ⟨x, rfl⟩⟩, hsub⟩, hx⟩
  have hmeas (a : X) : MeasurableSet a.val.val := by
    obtain ⟨x, hx⟩ := a.val.property
    let : Finite (Quotient.out x.val).Dart := P63.allMapClasses_out_finite x
    rw [← hx]
    exact A.filtration.le n _ (measurableSet_filtration_explore A _ n)
  have hdis : Pairwise (Disjoint on fun a : X => a.val.val) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro u hua hub
    obtain ⟨x, hx⟩ := a.val.property
    obtain ⟨y, hy⟩ := b.val.property
    change u ∈ a.val.val at hua
    change u ∈ b.val.val at hub
    rw [← hx] at hua
    rw [← hy] at hub
    exact hab (Subtype.ext (Subtype.ext (hx.symm.trans ((heq hua hub).trans hy))))
  rw [← Measure.restrict_congr_set hU, lintegral_iUnion hmeas hdis, lintegral_iUnion hmeas hdis]
  apply tsum_congr
  intro a
  obtain ⟨x, hx⟩ := a.val.property
  let : Finite (Quotient.out x.val).Dart := P63.allMapClasses_out_finite x
  have hp : (Quotient.out x.val).perimeter = 2 * ℓ := by
    obtain ⟨k, hk⟩ := mem_iUnion.mp x.property
    exact (P61.mapClass_out_constraints (⟨x.val, hk⟩ : mapClasses ℓ k)).2.1
  rw [← hx]
  exact h _ hp

/-- To prove the cycle martingale, it suffices to check a single step in
integral form on each finite-reference exploration event. -/
theorem martingale_cycleMart_of_explore_integrals {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ) (A : EdgePeelingAlgorithm)
    (h : ∀ (n : ℕ) (m : BMap) [Finite m.Dart], m.perimeter = 2 * ℓ →
      let S := {u | (A.explore m n).Same (A.explore u n)}
      (∫⁻ u in S, ENNReal.ofReal (A.cycleMart q γ n u) ∂boltzmannLaw q ℓ) =
        ∫⁻ u in S, ENNReal.ofReal (A.cycleMart q γ (n + 1) u) ∂boltzmannLaw q ℓ) :
    Martingale (A.cycleMart q γ) A.filtration (boltzmannLaw q ℓ) := by
  let μ := boltzmannLaw q ℓ
  let : IsProbabilityMeasure μ := isProbabilityMeasure_boltzmannLaw hq hℓ
  have had := stronglyAdapted_cycleMart A q γ
  have hnn (n : ℕ) : 0 ≤ A.cycleMart q γ n := cycleMart_nonneg A hq n
  have heq (n : ℕ) (S : Set BMap) (hS : MeasurableSet[A.filtration n] S) :
      (∫⁻ u in S, ENNReal.ofReal (A.cycleMart q γ n u) ∂μ) =
        ∫⁻ u in S, ENNReal.ofReal (A.cycleMart q γ (n + 1) u) ∂μ :=
    setLIntegral_eq_of_explore_events A n (h n) hS
  have hi (n : ℕ) : Integrable (A.cycleMart q γ n) μ := by
    induction n with
    | zero =>
      apply (integrable_const (fUp q γ ℓ)).congr
      exact (ae_finiteDart_perimeter_boltzmannLaw q ℓ).mono fun _ hm =>
        (cycleMart_zero_of_perimeter A q γ hm.2).symm
    | succ n ih =>
      refine ⟨((had (n + 1)).mono (A.filtration.le _)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (hnn (n + 1)))]
      have ht := heq n univ MeasurableSet.univ
      rw [Measure.restrict_univ] at ht
      rw [← ht]
      exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (hnn n))).mp ih.2
  apply martingale_of_setIntegral_eq_succ had hi
  intro n S hS
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hnn n))
      (hi n).integrableOn.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hnn (n + 1)))
      (hi (n + 1)).integrableOn.aestronglyMeasurable, heq n S hS]

end GrowthFragmentationMartingales.P64
