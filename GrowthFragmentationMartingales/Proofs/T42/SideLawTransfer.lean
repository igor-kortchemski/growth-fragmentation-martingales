/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.SideObservation
public import GrowthFragmentationMartingales.Proofs.T42.LawTransfer
public import GrowthFragmentationMartingales.Proofs.T42.SwitchPopulation

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

open N6 (drivingArray)

theorem map_drivingArray_eq_of_isCellDriving
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} {c : Characteristics}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {ξ' : Ω' → Ulam → Path} {ζ' : Ω' → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) (h' : IsCellDriving c ξ' ζ' μ') :
    μ.map (drivingArray h) = μ'.map (drivingArray h') := by
  rw [show μ.map (drivingArray h) = Measure.infinitePi
        (fun u => μ.map (fun v => drivingArray h v u)) from
    (N6.iIndepFun_drivingArray h).map_fun_eq_infinitePi_map
      (fun u => (measurable_pi_apply u).comp (N6.measurable_drivingArray h))]
  rw [show μ'.map (drivingArray h') = Measure.infinitePi
        (fun u => μ'.map (fun v => drivingArray h' v u)) from
    (N6.iIndepFun_drivingArray h').map_fun_eq_infinitePi_map
      (fun u => (measurable_pi_apply u).comp (N6.measurable_drivingArray h'))]
  congr 1
  funext u
  exact N6.killedDriverLaw_eq (h.isDriver u) (h'.isDriver u)

/-- Joint measurable readback of the tagged path, the side families and
their starting masses under any tilted realization. -/
theorem exists_taggedSide_observation (α : ℝ) :
    ∃ A : TaggedCells → ((ℝ≥0 → ℝ × ℕ) × ((ℕ × ℕ) → ((ℝ≥0 → Measure ℝ) × ℝ))),
      Measurable A ∧ ∀ x y ζ ℓ, (∀ u, IsCadlag (y u)) →
      (∀ n, birthTime α x y ζ (leafAncestor ℓ n) ≠ ⊤) →
      A (cell α x y ζ, ℓ) =
        (taggedPath α x y ζ ℓ, fun l => (sideFamily α x y ζ ℓ l.1 l.2,
          labelJumpSize α x y ζ ℓ l.1 l.2)) := by
  obtain ⟨B, hB, hBe⟩ := exists_taggedPath_observation α
  choose D hD hDe using fun l : ℕ × ℕ => exists_sideFamily_observation α l.1 l.2
  exact ⟨fun p => (B p, fun l => D l p), hB.prodMk (Measurable.of_eval hD),
    fun x y ζ ℓ hy ht => Prod.ext (hBe x y ζ ℓ hy ht)
      (funext fun l => hDe l x y ζ ℓ hy (ht (l.1 + 1)))⟩

/-- The joint tagged observations have the same integrals under all
realizations of the tilt at the given mass. -/
theorem lintegral_taggedSide_eq_of_isCellDriving
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} {c : Characteristics}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {ξ' : Ω' → Ulam → Path} {ζ' : Ω' → Ulam → ℝ≥0∞}
    {P : Measure (Ω × (ℕ → ℕ))} {P' : Measure (Ω' × (ℕ → ℕ))}
    {α x q : ℝ} (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (h : IsCellDriving c ξ ζ μ) (h' : IsCellDriving c ξ' ζ' μ')
    (hP : IsTiltedLaw α x ξ ζ μ q P) (hP' : IsTiltedLaw α x ξ' ζ' μ' q P')
    {F : ((ℝ≥0 → ℝ × ℕ) × ((ℕ × ℕ) → ((ℝ≥0 → Measure ℝ) × ℝ))) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ p, F (taggedPath α x (ξ p.1) (ζ p.1) p.2,
      fun l => (sideFamily α x (ξ p.1) (ζ p.1) p.2 l.1 l.2,
        labelJumpSize α x (ξ p.1) (ζ p.1) p.2 l.1 l.2)) ∂P) =
    ∫⁻ p, F (taggedPath α x (ξ' p.1) (ζ' p.1) p.2,
      fun l => (sideFamily α x (ξ' p.1) (ζ' p.1) p.2 l.1 l.2,
        labelJumpSize α x (ξ' p.1) (ζ' p.1) p.2 l.1 l.2)) ∂P' := by
  obtain ⟨A, hA, hAe⟩ := exists_taggedSide_observation α
  calc
    _ = ∫⁻ p, (F ∘ A) (observe α x ξ ζ p) ∂P := by
        apply lintegral_congr_ae
        filter_upwards [ae_leafAncestor_birthTime_ne_top h hP] with p hp
        rw [Function.comp_apply, observe, hAe x (ξ p.1) (ζ p.1) p.2
          (fun u => (h.isDriver u).cadlag _) hp]
    _ = ∫⁻ p, (F ∘ A) (observe α x ξ' ζ' p) ∂P' := by
        rw [← lintegral_map (hF.comp hA) (measurable_observe h α x),
          map_taggedCells_eq_of_isCellDriving hx hq hneg h h' hP hP',
          lintegral_map (hF.comp hA) (measurable_observe h' α x)]
    _ = _ := by
        apply lintegral_congr_ae
        filter_upwards [ae_leafAncestor_birthTime_ne_top h' hP'] with p hp
        rw [Function.comp_apply, observe, hAe x (ξ' p.1) (ζ' p.1) p.2
          (fun u => (h'.isDriver u).cadlag _) hp]

end GrowthFragmentationMartingales.N21
