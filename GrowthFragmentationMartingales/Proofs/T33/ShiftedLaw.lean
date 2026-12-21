/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.DriverArrays
public import GrowthFragmentationMartingales.Proofs.T33.DaughterMeasure
public import GrowthFragmentationMartingales.Proofs.T33.EsscherCharacteristics

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N13

open N2Shift

/-- A shift at a root has zero killing rate, regardless of the choice of characteristics. -/
theorem killing_eq_zero_of_shift {c c' : Characteristics} {w : ℝ} (hroot : c.kappa w = 0)
    (hs : c'.IsShiftOf c w) : c'.killing = 0 := by
  have he : c'.Psi 0 = 0 := by simpa [hroot] using hs 0 le_rfl
  have hm : largeMoment c' 0 = 0 := by simp [largeMoment]
  have hc := psi_toReal c' 0 (hm ▸ ENNReal.zero_ne_top)
  rw [he, hm] at hc
  simp only [EReal.toReal_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_div,
    add_zero, ENNReal.toReal_zero] at hc
  have hsmall : smallIntegrand 0 = 0 := by
    funext y
    simp [smallIntegrand]
  simpa [hsmall] using hc.symm

/-- Setting the mark-count parameter to one identifies the marginal driver of a marked spine. -/
theorem isDriver_of_isMarkedDriver {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {c c' : Characteristics} {w : ℝ} {η : Ω → Path} {N : Ω → ℝ≥0 → ℕ}
    (hroot : c.kappa w = 0) (hs : c'.IsShiftOf c w)
    (h : IsMarkedDriver c w η N ν) : IsDriver c' η (fun _ => ⊤) ν := by
  have hk := killing_eq_zero_of_shift hroot hs
  let := h.isProbabilityMeasure
  refine ⟨h.isProbabilityMeasure, h.measurable, measurable_const, h.cadlag, h.zero, ?_, ?_,
    indepFun_const_left ⊤ η, ?_⟩
  · exact h.indep.map' (f := AddMonoidHom.fst ℝ ℝ) measurable_fst
  · intro s t hst q hq hfin
    simpa [mgf, hk, hs q hq] using h.transform s t hst q hq (hs q hq ▸ hfin) 1 zero_le_one le_rfl
  · intro t
    simp [hk]

/-- The process law of a spine is the same for any two characteristics realizing the shift. -/
theorem shiftedKilledDriverLaw_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {c c₁ c₂ : Characteristics} {w : ℝ}
    {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} {η : Ω' → Path} {ζ' : Ω' → ℝ≥0∞}
    (hroot : c.kappa w = 0) (h₁ : c₁.IsShiftOf c w) (h₂ : c₂.IsShiftOf c w)
    (hξ : IsDriver c₁ ξ ζ μ) (hη : IsDriver c₂ η ζ' ν) :
    μ.map (fun v => (N4.driverPath hξ v, ζ v)) =
      ν.map (fun v => (N4.driverPath hη v, ζ' v)) := by
  have hk : c₁.killing = c₂.killing :=
    (killing_eq_zero_of_shift hroot h₁).trans (killing_eq_zero_of_shift hroot h₂).symm
  have hΨ (q : ℝ) (hq : 0 ≤ q) : c₁.Psi q = c₂.Psi q := (h₁ q hq).trans (h₂ q hq).symm
  let hξ' : IsDriver c₂ ξ ζ μ :=
    { hξ with
      laplace := fun s t hst q hq hqf => by
        rw [← hΨ q hq, ← hk]
        exact hξ.laplace s t hst q hq (hΨ q hq ▸ hqf)
      lifetime_gt := fun t => by rw [← hk]; exact hξ.lifetime_gt t }
  exact N6.killedDriverLaw_eq hξ' hη

/-- The contribution to the shifted exponent of the marks of an independent compound Poisson
process, written using their exponentially weighted moments. -/
theorem kappa_toReal_eq_esscher_add_daughter {c : Characteristics} {w q : ℝ}
    (hw : 0 < w) (hroot : c.kappa w = 0) (hexp) (hq : 0 ≤ q) (hQ : c.kappa (q + w) ≠ ⊤) :
    let a := esscherCharacteristics c w hw (hroot.symm ▸ EReal.zero_ne_top) hexp
    (c.kappa (q + w)).toReal = (a.Psi q).toReal +
      (∫⁻ z, ENNReal.ofReal (Real.exp (q * z)) ∂daughterLevy c w).toReal -
      (daughterLevy c w univ).toReal := by
  have hL := (psi_ne_top_iff c (q + w)).mpr (largeMoment_ne_top_of_kappa_ne_top hQ)
  have hN := negativeMoment_ne_top_of_kappa_ne_top hQ
  obtain ⟨_, _, hwPsi⟩ := N5.root_negativeMoment (show c.IsRoot w from ⟨hw.le, hroot⟩)
  obtain ⟨_, he⟩ :=
    esscherCharacteristics_psi hw (hroot.symm ▸ EReal.zero_ne_top) hexp hq hL
  dsimp only
  rw [he, lintegral_daughterLevy_exp, daughterLevy_univ, hwPsi]
  change (c.kappa (q + w)).toReal = (c.Psi (q + w)).toReal - -(negativeMoment c w).toReal +
    (negativeMoment c (q + w)).toReal - (negativeMoment c w).toReal
  rw [Characteristics.kappa, ← negativeMoment_def, EReal.toReal_add hL (psi_ne_bot c (q + w))
    (by simpa using hN) (EReal.coe_ennreal_ne_bot _), EReal.toReal_coe_ennreal]
  ring

end GrowthFragmentationMartingales.N13
