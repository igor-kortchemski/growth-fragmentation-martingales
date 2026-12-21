/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Lemma2_1

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N17

/-- The analytic drift hypotheses of Lemma 2.1 hold for every shift at the admissible root. -/
theorem shift_positive_mean {c c' : Characteristics} {ωp : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp) :
    c'.killing = 0 ∧ c'.Psi 0 = 0 ∧
      ∃ d : ℝ, 0 < d ∧ HasDerivWithinAt (fun q => (c'.Psi q).toReal) d (Ici 0) 0 := by
  obtain ⟨c₀, _, _, _, hs₀, hzero, d, hd, _, hderiv⟩ := lemma2_1_analytic c ωp hc
  have he (q : ℝ) (hq : 0 ≤ q) : c'.Psi q = c₀.Psi q := (hs q hq).trans (hs₀ q hq).symm
  have hzero' : c'.Psi 0 = 0 := (he 0 le_rfl).trans hzero
  refine ⟨?_, hzero', d, hd, hderiv.congr (fun q hq => congrArg EReal.toReal (he q hq))
    (congrArg EReal.toReal (he 0 le_rfl))⟩
  have hk : (-(c'.killing : ℝ) : EReal) = 0 := by
    simpa [Characteristics.Psi] using hzero'
  exact NNReal.coe_eq_zero.mp (neg_eq_zero.mp (EReal.coe_eq_zero.mp hk))

/-- All drivers of a shift at the admissible root have infinite lifetime and drift to infinity. -/
theorem shifted_driver_tendsto_atTop {c c' : Characteristics} {ωp : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {η : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hη : IsDriver c' η ζ μ) : ∀ᵐ w ∂μ, ζ w = ⊤ ∧ Tendsto (η w) atTop atTop := by
  obtain ⟨hk, hzero, hd⟩ := shift_positive_mean hc hs
  exact driver_tendsto_atTop c' hk hzero hd μ η ζ hη

end GrowthFragmentationMartingales.N17
