/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.ClockChange

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P52

open N6 (driverPast)
open N13 (esscherDensity measurable_esscherDensity)

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  {c d : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}

private theorem lintegral_live_history_factor (hξ : IsDriver c ξ ζ μ) (a : ℝ≥0)
    {G : (Iic a → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ ω in {v | (a : ℝ≥0∞) < ζ v}, G (driverPast ξ a ω) ∂μ) =
      ENNReal.ofReal (Real.exp (-(c.killing * a))) * ∫⁻ ω, G (driverPast ξ a ω) ∂μ := by
  let E := {v | (a : ℝ≥0∞) < ζ v}
  let f (z : ℝ≥0∞) := (Ioi (a : ℝ≥0∞)).indicator (1 : ℝ≥0∞ → ℝ≥0∞) z
  let g (p : Path) := G (fun s : Iic a => p s)
  have he : MeasurableSet E := measurableSet_lt measurable_const hξ.measurable_lifetime
  have hf : Measurable f := measurable_const.indicator measurableSet_Ioi
  have hg : Measurable g := hG.comp (measurable_pi_iff.mpr fun s => measurable_pi_apply s.1)
  have hi := hξ.indepFun_lifetime.comp hf hg
  have hfζ : Measurable (f ∘ ζ) := hf.comp hξ.measurable_lifetime
  have hgξ : Measurable (g ∘ ξ) := hg.comp (measurable_pi_iff.mpr hξ.measurable)
  have hh := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hfζ hgξ hi
  change (∫⁻ ω, E.indicator 1 ω * G (driverPast ξ a ω) ∂μ) =
    (∫⁻ ω, E.indicator 1 ω ∂μ) * ∫⁻ ω, G (driverPast ξ a ω) ∂μ at hh
  have hleft (ω : Ω) : E.indicator 1 ω * G (driverPast ξ a ω) =
      E.indicator (fun v => G (driverPast ξ a v)) ω := by
    by_cases hw : ω ∈ E <;> simp [hw]
  simp_rw [hleft] at hh
  rwa [lintegral_indicator he, lintegral_indicator_one he, hξ.lifetime_gt a] at hh

/-- For live horizon laws, the normalized increment tilt and exponential killing
cancel when the symbol has been shifted without changing its absolute level. -/
theorem lintegral_live_horizon_esscher_of_increment (hξ : IsDriver c ξ ζ μ)
    (hη : IsDriver d ξ ζ ν) (w : ℝ)
    (hinc : ∀ s t : ℝ≥0, s ≤ t →
      (μ.withDensity (fun v => esscherDensity w ((c.killing : ℝ) - d.killing)
        (t - s : ℝ) (ξ v t - ξ v s))).map (fun v => ξ v t - ξ v s) =
          ν.map (fun v => ξ v t - ξ v s))
    (a : ℝ≥0) (G : (Iic a → ℝ) → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ ω in {v | (a : ℝ≥0∞) < ζ v},
      ENNReal.ofReal (Real.exp (w * ξ ω a)) * G (driverPast ξ a ω) ∂μ) =
      ∫⁻ ω in {v | (a : ℝ≥0∞) < ζ v}, G (driverPast ξ a ω) ∂ν := by
  let b := (c.killing : ℝ) - d.killing
  let q : Iic a := ⟨a, le_rfl⟩
  let H (f : Iic a → ℝ) := ENNReal.ofReal (Real.exp (w * f q)) * G f
  have hE : Measurable (fun f : Iic a → ℝ => f q) := measurable_pi_apply q
  have hH : Measurable H := (hE.const_mul w).exp.ennreal_ofReal.mul hG
  have hY : Measurable (driverPast ξ a) := measurable_pi_iff.mpr fun s => hξ.measurable s
  have hGξ : Measurable (fun ω => G (driverPast ξ a ω)) := hG.comp hY
  have hD : Measurable (fun ω => esscherDensity w b a (ξ ω a)) :=
    (measurable_esscherDensity w b a).comp (hξ.measurable a)
  have he (ω : Ω) : ENNReal.ofReal (Real.exp (w * ξ ω a)) =
      ENNReal.ofReal (Real.exp ((a : ℝ) * b)) * esscherDensity w b a (ξ ω a) := by
    rw [esscherDensity, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  have hGtilt :
      (∫⁻ ω, esscherDensity w b a (ξ ω a) * G (driverPast ξ a ω) ∂μ) =
        ∫⁻ ω, G (driverPast ξ a ω) ∂ν := by
    change (∫⁻ ω, ((fun ω => esscherDensity w b a (ξ ω a)) *
      fun ω => G (driverPast ξ a ω)) ω ∂μ) = _
    have hmap : (μ.withDensity (fun ω => esscherDensity w b a (ξ ω a))).map
        (driverPast ξ a) = ν.map (driverPast ξ a) :=
      map_horizon_esscher_of_increment hξ hη hinc a
    rw [← lintegral_withDensity_eq_lintegral_mul _ hD hGξ, ← lintegral_map hG hY,
      hmap, lintegral_map hG hY]
  change (∫⁻ ω in {v | (a : ℝ≥0∞) < ζ v}, H (driverPast ξ a ω) ∂μ) = _
  rw [lintegral_live_history_factor hξ a hH, lintegral_live_history_factor hη a hG]
  dsimp only [H, q, driverPast]
  simp_rw [he, mul_assoc]
  have hprod : Measurable (fun ω => esscherDensity w b a (ξ ω a) * G (driverPast ξ a ω)) :=
    hD.mul hGξ
  rw [lintegral_const_mul _ hprod, hGtilt, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 3
  unfold b
  ring

/-- The finite-dimensional live path change of law at the inverse Lamperti clock
follows from the normalized Esscher relation for deterministic increments. -/
theorem map_cellPast_esscher_of_increment (hξ : IsDriver c ξ ζ μ) (hη : IsDriver d ξ ζ ν)
    {α x : ℝ} (hx : 0 < x) (w : ℝ) (t : ℝ≥0)
    (hinc : ∀ s u : ℝ≥0, s ≤ u →
      (μ.withDensity (fun v => esscherDensity w ((c.killing : ℝ) - d.killing)
        (u - s : ℝ) (ξ v u - ξ v s))).map (fun v => ξ v u - ξ v s) =
          ν.map (fun v => ξ v u - ξ v s)) :
    let E := {v | 0 < cellProcess α x (ξ v) (ζ v) t}
    let Y (v : Ω) (s : Iic t) := cellProcess α x (ξ v) ⊤ s
    let W (f : Iic t → ℝ) := if 0 < f ⟨t, le_rfl⟩ then
      ENNReal.ofReal ((f ⟨t, le_rfl⟩ / x) ^ w) else 1
    ((μ.restrict E).map Y).withDensity W = (ν.restrict E).map Y :=
  map_cellPast_esscher hξ hη hx w t (lintegral_live_horizon_esscher_of_increment hξ hη w hinc)

end GrowthFragmentationMartingales.P52
