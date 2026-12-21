/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L34.Mellin
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N14

/-- The undiscounted occupation measure of a transition family at a given starting point. -/
noncomputable def potential (ρ : ℝ≥0 → ℝ → Measure ℝ) (x : ℝ) : Measure ℝ :=
  (volume.restrict (Ici (0 : ℝ))).bind fun t => ρ t.toNNReal x

theorem measurable_row {ρ : ℝ≥0 → ℝ → Measure ℝ}
    (hρ : ∀ B : Set ℝ, MeasurableSet B → Measurable (fun p : ℝ≥0 × ℝ => ρ p.1 p.2 B))
    (x : ℝ) : Measurable (fun t : ℝ => ρ t.toNNReal x) :=
  (Measure.measurable_of_measurable_coe (fun p : ℝ≥0 × ℝ => ρ p.1 p.2) hρ).comp
    (measurable_real_toNNReal.prodMk measurable_const)

theorem lintegral_potential {ρ : ℝ≥0 → ℝ → Measure ℝ} {x : ℝ}
    (hρ : Measurable fun t : ℝ => ρ t.toNNReal x) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ y, f y ∂potential ρ x) = ∫⁻ t in Ici (0 : ℝ), ∫⁻ y, f y ∂ρ t.toNNReal x :=
  Measure.lintegral_bind hρ.aemeasurable hf.aemeasurable

theorem potential_Iic_zero {ρ : ℝ≥0 → ℝ → Measure ℝ} {x : ℝ}
    (hρ : Measurable fun t : ℝ => ρ t.toNNReal x)
    (hpos : ∀ t, ρ t x (Iic 0) = 0) : potential ρ x (Iic 0) = 0 := by
  rw [potential, Measure.bind_apply measurableSet_Iic hρ.aemeasurable]
  simp [hpos]

theorem lintegral_mul_time {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ t in Ici (0 : ℝ), f (a * t)) =
      ENNReal.ofReal a⁻¹ * ∫⁻ t in Ici (0 : ℝ), f t := by
  have hm : Measurable (fun t : ℝ => a * t) := measurable_const.mul measurable_id
  have hmap : (volume.restrict (Ici (0 : ℝ))).map (fun t => a * t) =
      ENNReal.ofReal a⁻¹ • (volume.restrict (Ici (0 : ℝ)) : Measure ℝ) := by
    refine Measure.ext fun B hB => ?_
    have hpre : (fun t : ℝ => a * t) ⁻¹' Ici 0 = Ici 0 := by
      rw [preimage_const_mul_Ici₀ _ ha, zero_div]
    rw [Measure.map_apply hm hB, Measure.restrict_apply (hm hB), ← hpre, ← preimage_inter,
      ← Measure.map_apply hm (hB.inter measurableSet_Ici), Real.map_volume_mul_left ha.ne',
      abs_of_pos (inv_pos.mpr ha), Measure.smul_apply, Measure.smul_apply,
      Measure.restrict_apply hB, hpre]
  rw [← lintegral_map hf hm, hmap, lintegral_smul_measure]
  rfl

/-- The scaling law propagates the Mellin moments of the potential at one to every
positive starting point. -/
theorem lintegral_potential_rpow {ρ : ℝ≥0 → ℝ → Measure ℝ} {α : ℝ}
    (hρ : ∀ x, Measurable fun t : ℝ => ρ t.toNNReal x)
    (hpos : ∀ t, ρ t 1 (Iic 0) = 0)
    (hscale : ∀ (t : ℝ≥0) (x : ℝ), 0 < x → ∀ f : ℝ → ℝ≥0∞, Measurable f →
      (∫⁻ z, f z ∂ρ t x) = ∫⁻ z, f (x * z) ∂ρ (t * (x ^ α).toNNReal) 1)
    {x : ℝ} (hx : 0 < x) (q : ℝ) :
    (∫⁻ z, ENNReal.ofReal (z ^ (q + α)) ∂potential ρ x) =
      ENNReal.ofReal (x ^ q) * ∫⁻ z, ENNReal.ofReal (z ^ (q + α)) ∂potential ρ 1 := by
  let f (z : ℝ) := ENNReal.ofReal (z ^ (q + α))
  have hf : Measurable f := (measurable_id.pow_const _).ennreal_ofReal
  let a := x ^ α
  have ha : 0 < a := Real.rpow_pos_of_pos hx _
  let M (t : ℝ) := ∫⁻ z, f z ∂ρ t.toNNReal 1
  have hM : Measurable M := (Measure.measurable_lintegral hf).comp (hρ 1)
  have he (t : ℝ) :
      (∫⁻ z, f z ∂ρ t.toNNReal x) = ENNReal.ofReal (x ^ (q + α)) * M (a * t) := by
    rw [hscale _ x hx f hf]
    have ht : (a * t).toNNReal = t.toNNReal * a.toNNReal := by
      rw [Real.toNNReal_mul ha.le, mul_comm]
    unfold M
    rw [ht, ← lintegral_const_mul _ hf]
    apply lintegral_congr_ae
    have hz : ∀ᵐ z ∂ρ (t.toNNReal * a.toNNReal) 1, 0 < z := by
      rw [ae_iff]
      simp only [not_lt]
      exact hpos _
    filter_upwards [hz] with z hz
    dsimp only [f]
    rw [Real.mul_rpow hx.le hz.le, ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _)]
  rw [lintegral_potential (hρ x) hf, lintegral_potential (hρ 1) hf]
  simp_rw [he]
  change (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (x ^ (q + α)) * M (a * t)) =
    ENNReal.ofReal (x ^ q) * ∫⁻ t in Ici (0 : ℝ), M t
  have hMa : Measurable (fun t : ℝ => M (a * t)) :=
    hM.comp (measurable_const.mul measurable_id)
  rw [lintegral_const_mul _ hMa,
    lintegral_mul_time ha hM, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _)]
  have he' : x ^ (q + α) * a⁻¹ = x ^ q := by
    unfold a
    rw [← Real.rpow_neg hx.le, ← Real.rpow_add hx, add_neg_cancel_right]
  rw [he']

end GrowthFragmentationMartingales.N14
