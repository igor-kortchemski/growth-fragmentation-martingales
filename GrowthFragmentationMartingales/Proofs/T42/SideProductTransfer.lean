/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.SideLawTransfer

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

/-- The finite P7 product identity is preserved by changing the driving
realization and tilted measure at a fixed initial mass. -/
theorem sideProduct_iff_of_isCellDriving
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} {c : Characteristics}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {ξ' : Ω' → Ulam → Path} {ζ' : Ω' → Ulam → ℝ≥0∞}
    {P : Measure (Ω × (ℕ → ℕ))} {P' : Measure (Ω' × (ℕ → ℕ))}
    {α x q : ℝ} (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (h : IsCellDriving c ξ ζ μ) (h' : IsCellDriving c ξ' ζ' μ')
    (hP : IsTiltedLaw α x ξ ζ μ q P) (hP' : IsTiltedLaw α x ξ' ζ' μ' q P')
    (S : Finset (ℕ × ℕ)) {G : (ℝ≥0 → ℝ × ℕ) → ℝ≥0∞} (hG : Measurable G)
    {H : ℕ × ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞} (hH : ∀ l, Measurable (H l)) :
    ((∫⁻ p, G (taggedPath α x (ξ p.1) (ζ p.1) p.2) *
      ∏ l ∈ S, H l (sideFamily α x (ξ p.1) (ζ p.1) p.2 l.1 l.2) ∂P) =
    (∫⁻ p, G (taggedPath α x (ξ p.1) (ζ p.1) p.2) *
      ∏ l ∈ S, ∫⁻ w, H l (pop α (labelJumpSize α x (ξ p.1) (ζ p.1) p.2 l.1 l.2)
        (ξ w) (ζ w)) ∂μ ∂P)) ↔
    ((∫⁻ p, G (taggedPath α x (ξ' p.1) (ζ' p.1) p.2) *
      ∏ l ∈ S, H l (sideFamily α x (ξ' p.1) (ζ' p.1) p.2 l.1 l.2) ∂P') =
    (∫⁻ p, G (taggedPath α x (ξ' p.1) (ζ' p.1) p.2) *
      ∏ l ∈ S, ∫⁻ w, H l (pop α (labelJumpSize α x (ξ' p.1) (ζ' p.1) p.2 l.1 l.2)
        (ξ' w) (ζ' w)) ∂μ' ∂P')) := by
  let M := μ.map (N6.drivingArray h)
  let := (h.isDriver []).isProbabilityMeasure
  let : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (μ.map _))
  have hm : μ'.map (N6.drivingArray h') = M := (map_drivingArray_eq_of_isCellDriving h h').symm
  let V := (ℝ≥0 → ℝ × ℕ) × ((ℕ × ℕ) → ((ℝ≥0 → Measure ℝ) × ℝ))
  have hL : Measurable (fun p : V => G p.1 * ∏ l ∈ S, H l (p.2 l).1) :=
    (hG.comp measurable_fst).mul (Finset.measurable_prod S fun l _ =>
      (hH l).comp (((measurable_pi_apply l).comp measurable_snd).fst))
  have hR : Measurable (fun p : V => G p.1 * ∏ l ∈ S, arrayPopMean α M (H l) (p.2 l).2) :=
    (hG.comp measurable_fst).mul (Finset.measurable_prod S fun l _ =>
      (measurable_arrayPopMean α M (hH l)).comp (((measurable_pi_apply l).comp measurable_snd).snd))
  have hl := lintegral_taggedSide_eq_of_isCellDriving hx hq hneg h h' hP hP' hL
  have hr := lintegral_taggedSide_eq_of_isCellDriving hx hq hneg h h' hP hP' hR
  have he (l : ℕ × ℕ) (z : ℝ) :
      arrayPopMean α M (H l) z = ∫⁻ w, H l (pop α z (ξ w) (ζ w)) ∂μ :=
    arrayPopMean_drivingArray_eq h α z (hH l)
  have he' (l : ℕ × ℕ) (z : ℝ) :
      arrayPopMean α M (H l) z = ∫⁻ w, H l (pop α z (ξ' w) (ζ' w)) ∂μ' := by
    rw [← hm]
    exact arrayPopMean_drivingArray_eq h' α z (hH l)
  simp only [← he, ← he']
  rw [hl, hr]

end GrowthFragmentationMartingales.N21
