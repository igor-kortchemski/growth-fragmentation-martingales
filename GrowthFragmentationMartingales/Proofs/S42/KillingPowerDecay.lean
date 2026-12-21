/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.PopulationKillingRate
public import GrowthFragmentationMartingales.Proofs.S42.PopulationRightTail
public import GrowthFragmentationMartingales.Proofs.S42.SurvivalTilt
public import GrowthFragmentationMartingales.Proofs.S42.PowerDecay
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N28

open N6 N20 N26

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- Hölder interpolation between two population powers, using the
intensity measure of the cell masses at the observation time. -/
theorem lintegral_popSum_interpolate (h : IsCellDriving c ξ ζ μ) (α x a b : ℝ)
    {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1) (t : ℝ≥0) :
    (∫⁻ w, popSum α x (ξ w) (ζ w) (θ * a + (1 - θ) * b) t ∂μ) ≤
      (∫⁻ w, popSum α x (ξ w) (ζ w) a t ∂μ) ^ θ *
        (∫⁻ w, popSum α x (ξ w) (ζ w) b t ∂μ) ^ (1 - θ) := by
  let _ := (h.isDriver []).isProbabilityMeasure
  let _ : MeasurableSpace Ulam := ⊤
  let _ : MeasurableSingletonClass Ulam := ⟨fun _ => trivial⟩
  let z (p : Ω × Ulam) := cellAt α x (ξ p.1) (ζ p.1) p.2 t
  let f (q : ℝ) (p : Ω × Ulam) := birthWeight q (z p)
  have hz : Measurable z := measurable_from_prod_countable_left fun u => measurable_cellAt h α x u t
  have hf (q : ℝ) : Measurable (f q) := (measurable_birthWeight q).comp hz
  have hm (q : ℝ) : (∫⁻ p, f q p ∂μ.prod Measure.count) =
      ∫⁻ w, popSum α x (ξ w) (ζ w) q t ∂μ := by
    rw [lintegral_prod _ (hf q).aemeasurable]
    apply lintegral_congr
    intro w
    rw [lintegral_count]
    rfl
  have he (p : Ω × Ulam) : f (θ * a + (1 - θ) * b) p =
      f a p ^ θ * f b p ^ (1 - θ) := by
    by_cases hpos : 0 < z p
    · simp only [f, birthWeight, ite_eq_left hpos]
      rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hpos _),
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hpos _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg hpos.le _) _),
        ← Real.rpow_mul hpos.le, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos,
        mul_comm a θ, mul_comm b (1 - θ)]
    · simp [f, birthWeight, hpos, ENNReal.zero_rpow_of_pos hθ, ENNReal.zero_rpow_of_pos (sub_pos.mpr hθ₁)]
  rw [← hm, lintegral_congr he, ← hm a, ← hm b]
  exact ENNReal.lintegral_mul_norm_pow_le (hf a).aemeasurable (hf b).aemeasurable hθ.le
    (sub_nonneg.mpr hθ₁.le) (by ring)

/-- Polynomial decay of the expected power at a strictly subcritical
exponent, with the exponent furnished by the integrated killing rate. -/
theorem exists_linIntegral_popSum_power_decay (h : IsCellDriving c ξ ζ μ) {α q ω : ℝ}
    (hc : c.IsAdmissible ω) (hα : α < 0) (hq : 0 < q)
    (hqω : q < ω) (hk : c.kappa q < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, 1 ≤ t →
      (∫⁻ w, popSum α 1 (ξ w) (ζ w) q t ∂μ).toReal ≤ C * (t : ℝ) ^ ((ω - q) / α) := by
  let _ := (h.isDriver []).isProbabilityMeasure
  let δ := (ω - q) / (-α)
  let θ := 1 / (1 + δ⁻¹)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hqω) (neg_pos.mpr hα)
  have hθ : 0 < θ := by positivity
  have hθ₁ : θ < 1 := (div_lt_iff₀ (by positivity)).mpr (by
    linarith [inv_pos.mpr hδ])
  have he : θ * (q + α) + (1 - θ) * ω = q := by
    have hd : ω - q ≠ 0 := (sub_pos.mpr hqω).ne'
    have hden : 0 < ω - q - α := by linarith
    have hh : θ = (ω - q) / (ω - q - α) := by
      unfold θ δ
      rw [inv_div, show 1 + (-α) / (ω - q) = (ω - q - α) / (ω - q) by field_simp [hd]; ring,
        one_div_div]
    rw [hh]
    field_simp [hden.ne']
    ring
  have hpow : θ⁻¹ = 1 + δ⁻¹ := by simp [θ]
  let U (t : ℝ≥0) := ∫⁻ w, popSum α 1 (ξ w) (ζ w) q t ∂μ
  let V (t : ℝ≥0) := ∫⁻ w, popSum α 1 (ξ w) (ζ w) (q + α) t ∂μ
  have hVu (t : ℝ≥0) : U t ^ (1 + δ⁻¹) ≤ V t := by
    rw [← hpow]
    apply (ENNReal.rpow_inv_le_iff hθ).mpr
    have hh := lintegral_popSum_interpolate h α 1 (q + α) ω hθ hθ₁ t
    rw [he, lintegral_upperRootPop_eq hc one_pos hα.le h t, Real.one_rpow, ENNReal.ofReal_one, ENNReal.one_rpow, mul_one] at hh
    exact hh
  have hUfin (t : ℝ≥0) : U t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (by
    simpa [birthWeight] using lintegral_popSum_le_sub (α := α) h hq.le hk.le hc.1 1 t)
  have hU : Antitone U := antitone_lintegral_popSum hc one_pos hq.le hk.le h
  let u (t : ℝ) := (U t.toNNReal).toReal
  have hu : Antitone u := fun _ _ hab => ENNReal.toReal_mono (hUfin _) (hU (Real.toNNReal_mono hab))
  let k := -(c.kappa q).toReal
  have hk₀ : 0 < k := by
    have hh := hk
    rw [← EReal.coe_toReal (ne_top_of_lt (hk.trans_le le_top)) (N2Shift.kappa_ne_bot c q)] at hh
    exact neg_pos.mpr (by exact_mod_cast hh)
  have hstep (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) :
      k * (t - s) * u t ^ (1 + δ⁻¹) ≤ u s := by
    have ht : 0 ≤ t := hs.le.trans hst
    have hst' := Real.toNNReal_mono hst
    have hint := lintegral_popSum_killing_interval (α := α) (x := 1) h hq.le hk hc.1 hst'
    rw [Real.coe_toNNReal _ hs.le, Real.coe_toNNReal _ ht] at hint
    let F (p : Ω × ℝ) := popSum α 1 (ξ p.1) (ζ p.1) (q + α) p.2.toNNReal
    have hF : Measurable F := by
      exact (measurable_popSum_array α (q + α)).comp (measurable_const.prodMk
        ((measurable_real_toNNReal.comp measurable_snd).prodMk
          ((measurable_drivingArray h).comp measurable_fst)))
    have he : (∫⁻ w, (∫⁻ v in Ioc s t, F (w, v)) ∂μ) =
        ∫⁻ v in Ioc s t, V v.toNNReal := lintegral_lintegral_swap hF.aemeasurable
    rw [he] at hint
    have hle : ENNReal.ofReal (t - s) * U t.toNNReal ^ (1 + δ⁻¹) ≤
        ∫⁻ v in Ioc s t, V v.toNNReal := by
      rw [mul_comm, ← Real.volume_Ioc, ← Measure.restrict_apply_univ, ← lintegral_const]
      refine setLIntegral_mono' measurableSet_Ioc fun v hv => ?_
      exact (ENNReal.rpow_le_rpow (hU (Real.toNNReal_mono hv.2)) (by positivity)).trans (hVu _)
    have hint' : U t.toNNReal + ENNReal.ofReal k * (∫⁻ v in Ioc s t, V v.toNNReal) = U s.toNNReal := hint
    have hres : ENNReal.ofReal k * (ENNReal.ofReal (t - s) * U t.toNNReal ^ (1 + δ⁻¹)) ≤ U s.toNNReal :=
      (mul_le_mul_right hle _).trans (hint' ▸ le_add_self)
    have hreal := ENNReal.toReal_mono (hUfin _) hres
    simpa only [u, ENNReal.toReal_mul, ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal hk₀.le, ENNReal.toReal_ofReal (sub_nonneg.mpr hst), mul_assoc] using hreal
  obtain ⟨C, hC, hdec⟩ := exists_power_decay_of_dissipation hu (fun _ => ENNReal.toReal_nonneg)
    hk₀ (inv_pos.mpr hδ) hstep
  refine ⟨C, hC, fun t ht => ?_⟩
  have hh := hdec (t : ℝ) (by exact_mod_cast ht)
  simpa only [u, Real.toNNReal_coe, div_inv_eq_mul, neg_one_mul, δ, div_neg, neg_neg] using hh

end GrowthFragmentationMartingales.N28
