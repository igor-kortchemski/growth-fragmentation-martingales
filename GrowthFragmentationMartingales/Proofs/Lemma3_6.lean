/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.Area.FiniteCut
public import GrowthFragmentationMartingales.Proofs.Area.Subcritical
public import GrowthFragmentationMartingales.Proofs.Area.PopulationBound
public import GrowthFragmentationMartingales.Proofs.Area.BornLocalization
public import GrowthFragmentationMartingales.Proofs.C35.Survival
public import GrowthFragmentationMartingales.Proofs.C35.Lifetime
public import GrowthFragmentationMartingales.Proofs.Lemma2_1
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Proof of `Lemma3_6`

The finite-generation cut of the birth weights in Lemma 3.6 (`L12`).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N26

open N5 N6 N13 N22

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

private theorem lintegral_popSum_upper_eq (h : IsCellDriving c ξ ζ μ) {α q x : ℝ}
    (ha : c.IsAdmissible q) (hx : 0 < x) (hα : α ≤ 0) (t : ℝ≥0) :
    (∫⁻ w, popSum α x (ξ w) (ζ w) q t ∂μ) = ENNReal.ofReal (x ^ q) := by
  obtain ⟨d, _, _, _, hd, _, _, hD⟩ := lemma2_1_proof c q ha
  obtain ⟨Ω', mΩ', ν, η, l, hη⟩ := exists_driver d
  let _ : MeasurableSpace Ω' := mΩ'
  have := hη.isProbabilityMeasure
  obtain ⟨r, hr, hstrip⟩ := exists_esscher_strip ha
  rw [lintegral_popSum_eq_survival (α := α) ha.2.1 ha.2.2.2.1 ha.1 hr hstrip hd hx h hη t]
  have he : {v | (clockScale α x * t : ℝ≥0) < lampertiTotal α (η v) (l v)} =ᵐ[ν] univ := by
    filter_upwards [hD Ω' ν η l hη] with v hv
    have hl := lampertiTotal_eq_top_of_eventually_nonneg (α := α)
      ((hv.2.eventually_ge_atTop (0 : ℝ)).mono fun _ hs => mul_nonneg (neg_nonneg.mpr hα) hs)
    simpa [hv.1, hl] using ENNReal.mul_lt_top (ENNReal.coe_lt_top (r := clockScale α x)) (ENNReal.coe_lt_top (r := t))
  rw [measure_congr he, measure_univ, mul_one]

/-- The convergence in `L¹` asserted in Lemma 3.6 (`L12`) for nonpositive self-similarity index. -/
theorem lemma3_6_tendsto_lintegral (h : IsCellDriving c ξ ζ μ) {α q x : ℝ}
    (ha : c.IsAdmissible q) (hx : 0 < x) (hα : α ≤ 0) (t : ℝ≥0) :
    Tendsto (fun n : ℕ => ∫⁻ w,
      ‖μ[fun v => (genMartingale α x (ξ v) (ζ v) q n).toReal | enrichedFiltration α x ξ ζ t] w -
        (popSum α x (ξ w) (ζ w) q t).toReal‖ₑ ∂μ) atTop (𝓝 0) := by
  let M₀ (w : Ω) := popSum α x (ξ w) (ζ w) q t
  let L₀ (n : ℕ) (w : Ω) := liveCutMass α x q (ξ w) (ζ w) t (n + 1)
  let D₀ (n : ℕ) (w : Ω) := genMartingale α x (ξ w) (ζ w) q n
  let M (w : Ω) := (M₀ w).toReal
  let L (n : ℕ) (w : Ω) := (L₀ n w).toReal
  let D (n : ℕ) (w : Ω) := (D₀ n w).toReal
  let E (n : ℕ) := μ[D n | enrichedFiltration α x ξ ζ t]
  have := (h.isDriver []).isProbabilityMeasure
  have hroot : c.IsRoot q := ⟨ha.2.1.le, ha.2.2.2.1⟩
  have hm := enrichedFiltration_le h α x t
  have hM₀ : Measurable M₀ := measurable_popSum h α x q t
  have hL₀ (n : ℕ) : Measurable (L₀ n) := (measurable_liveCutMass t (n + 1)).mono hm le_rfl
  have hD₀ (n : ℕ) : Measurable (D₀ n) := measurable_genSum h α x q (n + 1)
  have hmeanM : (∫⁻ w, M₀ w ∂μ) = ENNReal.ofReal (x ^ q) := lintegral_popSum_upper_eq h ha hx hα t
  have hmeanD (n : ℕ) : (∫⁻ w, D₀ n w ∂μ) = ENNReal.ofReal (x ^ q) :=
    N19.lintegral_genSum h hroot ha.1 hx α (n + 1)
  have hfinM : (∫⁻ w, M₀ w ∂μ) ≠ ⊤ := by rw [hmeanM]; exact ENNReal.ofReal_ne_top
  have hfinD (n : ℕ) : (∫⁻ w, D₀ n w ∂μ) ≠ ⊤ := by rw [hmeanD]; exact ENNReal.ofReal_ne_top
  have hiM : Integrable M μ := integrable_toReal_of_lintegral_ne_top hM₀.aemeasurable hfinM
  have hle₀ (n : ℕ) (w : Ω) : L₀ n w ≤ M₀ w := liveCutMass_le_popSum α x q (ξ w) (ζ w) t (n + 1)
  have hle (n : ℕ) : L n ≤ᵐ[μ] M := (ae_lt_top hM₀ hfinM).mono fun w hw =>
    ENNReal.toReal_mono hw.ne (hle₀ n w)
  have hiL (n : ℕ) : Integrable (L n) μ := hiM.mono' (hL₀ n).ennreal_toReal.aestronglyMeasurable
    ((hle n).mono fun w hw => (Real.norm_of_nonneg ENNReal.toReal_nonneg).symm ▸ hw)
  have hEL (n : ℕ) : L n ≤ᵐ[μ] E n := by
    have hpos : 0 ≤ᵐ[μ] μ[fun w => (bornBirthMass α x q (ξ w) (ζ w) t (n + 1)).toReal |
        enrichedFiltration α x ξ ζ t] := condExp_nonneg (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    filter_upwards [condExp_genSum_eq_liveCutMass_add h hroot ha.1 hx t (n + 1), hpos] with w he hp
    rw [show E n w = _ from he]
    exact le_add_of_nonneg_right hp
  have hmeanE (n : ℕ) : ∫ w, E n w ∂μ = ∫ w, M w ∂μ := by
    dsimp only [E]
    rw [integral_condExp hm]
    exact (integral_toReal (hD₀ n).aemeasurable (ae_lt_top (hD₀ n) (hfinD n))).trans
      ((congrArg ENNReal.toReal ((hmeanD n).trans hmeanM.symm)).trans
        (integral_toReal hM₀.aemeasurable (ae_lt_top hM₀ hfinM)).symm)
  have hlim : Tendsto (fun n => ∫ w, L n w ∂μ) atTop (𝓝 (∫ w, M w ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence M (fun n => (hiL n).aestronglyMeasurable) hiM
    · intro n
      exact (hle n).mono fun w hw => (Real.norm_of_nonneg ENNReal.toReal_nonneg).symm ▸ hw
    · filter_upwards [ae_lt_top hM₀ hfinM] with w hw
      exact (ENNReal.continuousAt_toReal hw.ne).tendsto.comp
        ((tendsto_liveCutMass α x q (ξ w) (ζ w) t).comp (tendsto_add_atTop_nat 1))
  let K (n : ℕ) (w : Ω) := (E n w - L n w) + (M w - L n w)
  have hK (n : ℕ) : (∫⁻ w, ‖E n w - M w‖ₑ ∂μ) ≤
      ENNReal.ofReal (2 * ((∫ w, M w ∂μ) - ∫ w, L n w ∂μ)) := by
    have hiE : Integrable (E n) μ := integrable_condExp
    have hiK : Integrable (K n) μ := (hiE.sub (hiL n)).add (hiM.sub (hiL n))
    have hp : 0 ≤ᵐ[μ] K n := by
      filter_upwards [hEL n, hle n] with w h₁ h₂
      exact add_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
    have hineq : (fun w => ‖E n w - M w‖ₑ) ≤ᵐ[μ] fun w => ENNReal.ofReal (K n w) := by
      filter_upwards [hEL n, hle n] with w h₁ h₂
      rw [← ofReal_norm, Real.norm_eq_abs]
      apply ENNReal.ofReal_le_ofReal
      exact abs_le.mpr ⟨by dsimp [K]; linarith, by dsimp [K]; linarith⟩
    refine (lintegral_mono_ae hineq).trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hiK hp]
    congr 1
    change (∫ w, (E n - L n) w + (M - L n) w ∂μ) = _
    rw [integral_add (hiE.sub (hiL n)) (hiM.sub (hiL n))]
    simp only [Pi.sub_apply]
    rw [integral_sub hiE (hiL n), integral_sub hiM (hiL n), hmeanE n]
    ring
  have hl : Tendsto (fun n => (2 : ℝ) * ((∫ w, M w ∂μ) - ∫ w, L n w ∂μ)) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => ∫ w, M w ∂μ) atTop (𝓝 (∫ w, M w ∂μ)) := tendsto_const_nhds
    have htwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
    simpa only [sub_self, mul_zero] using htwo.mul (hc.sub hlim)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [Function.comp_apply, Function.comp_def, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hl)
    (fun _ => zero_le) hK

end GrowthFragmentationMartingales.N26

namespace GrowthFragmentationMartingales

open N26 N6

/-- Lemma 3.6 (`L12`), including almost-sure convergence at each fixed time. -/
theorem lemma3_6_proof : Lemma3_6 := by
  intro c p α x ha hx Ω _ μ ξ ζ h t
  have hp : c.IsRoot p := ⟨ha.2.1.le, ha.2.2.2.1⟩
  refine ⟨?_, fun hα => lemma3_6_tendsto_lintegral h ha hx hα t⟩
  have hfin := ae_lt_top (measurable_popSum h α x p t)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_popSum_le h hp ha.1 hx t))
  have hcut := ae_all_iff.mpr fun n : ℕ =>
    condExp_genSum_eq_liveCutMass_add h (α := α) hp ha.1 hx t (n + 1)
  filter_upwards [hfin, hcut, ae_condExp_bornBirthMass_tendsto_zero h ha hx t] with w hw hc hborn
  have hl := (ENNReal.continuousAt_toReal hw.ne).tendsto.comp
    ((tendsto_liveCutMass α x p (ξ w) (ζ w) t).comp (tendsto_add_atTop_nat 1))
  exact (by simpa only [add_zero, Function.comp_def] using hl.add hborn : Tendsto (fun n : ℕ =>
    (liveCutMass α x p (ξ w) (ζ w) t (n + 1)).toReal +
      μ[fun v => (bornBirthMass α x p (ξ v) (ζ v) t (n + 1)).toReal | enrichedFiltration α x ξ ζ t] w)
    atTop (𝓝 ((popSum α x (ξ w) (ζ w) p t).toReal))).congr (fun n => (hc n).symm)

end GrowthFragmentationMartingales
