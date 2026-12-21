/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.ClockEsscherDriver
public import GrowthFragmentationMartingales.Proofs.P52.KilledCharacteristics

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P52

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}

/-- Two drivers whose exponents agree after translating the moment argument have live history
laws related by the corresponding endpoint power at the inverse Lamperti clock. -/
theorem map_cellPast_esscher_of_psi {c₀ c₁ : Characteristics} {F : ℝ → ℝ} {e₀ e₁ R : ℝ}
    (hR₀ : e₀ < R) (hR₁ : e₁ < R)
    (hΨ₀ : ∀ q ≥ 0, e₀ + q < R → c₀.Psi q = (F (e₀ + q) : EReal))
    (hΨ₁ : ∀ q ≥ 0, e₁ + q < R → c₁.Psi q = (F (e₁ + q) : EReal))
    (hξ : IsDriver c₀ ξ ζ μ) (hη : IsDriver c₁ ξ ζ ν)
    {α x : ℝ} (hx : 0 < x) (t : ℝ≥0) :
    let E := {v | 0 < cellProcess α x (ξ v) (ζ v) t}
    let Y (v : Ω) (s : Iic t) := cellProcess α x (ξ v) ⊤ s
    let W (f : Iic t → ℝ) := if 0 < f ⟨t, le_rfl⟩ then
      ENNReal.ofReal ((f ⟨t, le_rfl⟩ / x) ^ (e₁ - e₀)) else 1
    ((μ.restrict E).map Y).withDensity W = (ν.restrict E).map Y := by
  let E := {v | 0 < cellProcess α x (ξ v) (ζ v) t}
  let Y (v : Ω) (s : Iic t) := cellProcess α x (ξ v) ⊤ s
  let W (w : ℝ) (f : Iic t → ℝ) := if 0 < f ⟨t, le_rfl⟩ then
    ENNReal.ofReal ((f ⟨t, le_rfl⟩ / x) ^ w) else 1
  let P := (μ.restrict E).map Y
  let Q := (ν.restrict E).map Y
  have forward {a b : ℝ} {c d : Characteristics} (hb : b < R) (hab : a ≤ b)
      (hc : ∀ q ≥ 0, a + q < R → c.Psi q = (F (a + q) : EReal))
      (hd : ∀ q ≥ 0, b + q < R → d.Psi q = (F (b + q) : EReal))
      {μ₀ μ₁ : Measure Ω}
      (h₀ : IsDriver c ξ ζ μ₀) (h₁ : IsDriver d ξ ζ μ₁) :
      ((μ₀.restrict E).map Y).withDensity (W (b - a)) = (μ₁.restrict E).map Y := by
    refine map_cellPast_esscher_of_increment h₀ h₁ hx (b - a) t ?_
    let r := (R - b) / 2
    have hr : 0 < r := by dsimp [r]; linarith
    intro s u hsu
    refine map_increment_esscher_of_mgf h₀ h₁ hr ?_ hsu
    intro q hq
    have hq₀ : 0 ≤ q + (b - a) := by linarith [hq.1]
    have hqr : q ≤ (R - b) / 2 := hq.2
    have hqb : b + q < R := by linarith
    have haΨ := hc _ hq₀ (show a + (q + (b - a)) < R by linarith)
    have hbΨ := hd _ hq.1 hqb
    refine ⟨hq₀, by rw [haΨ]; exact EReal.coe_ne_top _, by rw [hbΨ]; exact EReal.coe_ne_top _, ?_⟩
    rw [haΨ, hbΨ, EReal.toReal_coe, EReal.toReal_coe, show a + (q + (b - a)) = b + q by ring]
    ring
  change P.withDensity (W (e₁ - e₀)) = Q
  by_cases h : e₀ ≤ e₁
  · exact forward hR₁ h hΨ₀ hΨ₁ hξ hη
  · have H := forward hR₀ (le_of_not_ge h) hΨ₁ hΨ₀ hη hξ
    change Q.withDensity (W (e₀ - e₁)) = P at H
    rw [← H]
    have hmeas (w : ℝ) : Measurable (W w) := by
      have hm : Measurable (fun f : Iic t → ℝ => f ⟨t, le_rfl⟩) := measurable_pi_apply _
      exact Measurable.ite (measurableSet_lt measurable_const hm)
        ((hm.div_const x).pow_const w).ennreal_ofReal measurable_const
    rw [← withDensity_mul Q (hmeas _) (hmeas _)]
    have he : W (e₀ - e₁) * W (e₁ - e₀) = 1 := by
      funext f
      dsimp only [W, Pi.mul_apply]
      by_cases hf : 0 < f (⟨t, le_rfl⟩ : Iic t)
      · rw [ite_eq_left hf, ite_eq_left hf, ← ENNReal.ofReal_mul
          (Real.rpow_nonneg (div_nonneg hf.le hx.le) _),
          ← Real.rpow_add (div_pos hf hx), show e₀ - e₁ + (e₁ - e₀) = 0 by ring,
          Real.rpow_zero, ENNReal.ofReal_one, Pi.one_apply]
      · rw [ite_eq_right hf, ite_eq_right hf, mul_one, Pi.one_apply]
    rw [he, withDensity_one]

/-- Changing the parameter of the stable log characteristics changes the
live physical history by the corresponding endpoint power ratio.
The identity is stated on a common path and lifetime space. -/
theorem map_stableLog_cellPast_tilt {γ h e₀ e₁ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hh : h ∈ Ioo (0 : ℝ) 1) (he₀ : e₀ ∈ Icc (h - 1) h) (he₁ : e₁ ∈ Icc (h - 1) h)
    (hξ : IsDriver (stableLogCharacteristics hγ hh he₀) ξ ζ μ)
    (hη : IsDriver (stableLogCharacteristics hγ hh he₁) ξ ζ ν)
    {α x : ℝ} (hx : 0 < x) (t : ℝ≥0) :
    let E := {v | 0 < cellProcess α x (ξ v) (ζ v) t}
    let Y (v : Ω) (s : Iic t) := cellProcess α x (ξ v) ⊤ s
    let W (f : Iic t → ℝ) := if 0 < f ⟨t, le_rfl⟩ then
      ENNReal.ofReal ((f ⟨t, le_rfl⟩ / x) ^ (e₁ - e₀)) else 1
    ((μ.restrict E).map Y).withDensity W = (ν.restrict E).map Y := by
  exact map_cellPast_esscher_of_psi (R := γ + h)
    (by linarith [he₀.2, hγ.1]) (by linarith [he₁.2, hγ.1])
    (fun _ => stableLogCharacteristics_psi hγ hh he₀)
    (fun _ => stableLogCharacteristics_psi hγ hh he₁) hξ hη hx t

end GrowthFragmentationMartingales.P52
