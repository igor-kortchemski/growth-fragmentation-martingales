/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Lemma2_1
public import GrowthFragmentationMartingales.Proofs.P22.ClockApprox
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.N22

open N5 DriverLLN
open PlanarMapsGrowthFragmentations (lifetime)
open PlanarMapsGrowthFragmentations.LampertiPath

/-- A nonnegative eventual exponent makes the unkilled Lamperti lifetime infinite. -/
theorem lampertiTotal_eq_top_of_eventually_nonneg {α : ℝ} {y : Path}
    (hy : ∀ᶠ s in atTop, 0 ≤ -α * y s) : lampertiTotal α y ⊤ = ⊤ := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp hy
  rw [lampertiTotal_top, lifetime]
  apply top_unique
  calc
    ⊤ = ∫⁻ _ : ℝ in Ioi (T : ℝ), (1 : ℝ≥0∞) := by simp
    _ ≤ ∫⁻ s in Ioi (T : ℝ), ENNReal.ofReal (Real.exp (-α * y s.toNNReal)) := by
      apply setLIntegral_mono' measurableSet_Ioi
      intro s hs
      have ht : T ≤ s.toNNReal := by
        exact (Real.le_toNNReal_iff_coe_le (T.coe_nonneg.trans hs.le)).2 hs.le
      exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp (hT _ ht))
    _ ≤ _ := lintegral_mono_set (Ioi_subset_Ioi T.coe_nonneg)

/-- An eventual negative linear bound on the exponent makes the lifetime finite. -/
theorem lampertiTotal_lt_top_of_eventually_le_linear {α b : ℝ} {y : Path}
    (hy : IsCadlag y) (hb : b < 0)
    (hbound : ∀ᶠ s in atTop, -α * y s ≤ b * (s : ℝ)) :
    lampertiTotal α y ⊤ < ⊤ := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp hbound
  rw [lampertiTotal_top, lifetime, ← Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) T.coe_nonneg,
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  apply ENNReal.add_lt_top.mpr
  constructor
  · exact lt_top_iff_ne_top.mpr (clock_ne_top hy T)
  · have hExp : (∫⁻ s in Ioi (T : ℝ), ENNReal.ofReal (Real.exp (b * s))) < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi hb (T : ℝ))
        (ae_of_all _ fun _ => (Real.exp_pos _).le)]
      exact ENNReal.ofReal_lt_top
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi ?_) hExp
    intro s hs
    have hs0 : 0 ≤ s := T.coe_nonneg.trans hs.le
    have ht : T ≤ s.toNNReal := (Real.le_toNNReal_iff_coe_le hs0).2 hs.le
    exact ENNReal.ofReal_mono (Real.exp_le_exp.mpr (by simpa [Real.coe_toNNReal _ hs0] using hT _ ht))

private theorem eventually_linear_lower {y : Path} {M : ℕ → ℝ} {d : ℝ} (hd : 0 < d)
    (hbound : ∀ n : ℕ, ∀ t : ℝ≥0, n ≤ t → t < n + 1 → |y t - y n| ≤ M n)
    (hy : Tendsto (fun n : ℕ => y n / (n : ℝ)) atTop (𝓝 d))
    (hM : Tendsto (fun n : ℕ => M n / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ t : ℝ≥0 in atTop, d / 2 * (t : ℝ) ≤ y t := by
  let z (t : ℝ≥0) := y t - d / 2 * (t : ℝ)
  have hdiv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => z n / (n : ℝ)) atTop (𝓝 (d / 2)) := by
    have h := hy.sub (tendsto_const_nhds (x := d / 2))
    rw [show d - d / 2 = d / 2 by ring] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp [z, sub_div, hn0]
  have hosc : Tendsto (fun n : ℕ => (M n + d / 2) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, add_mul] using hM.add (hdiv.const_mul (d / 2))
  have hz : Tendsto z atTop atTop := by
    refine tendsto_atTop_of_nat_div_of_block_div (half_pos hd) ?_ hlim hosc
    intro n t hn ht
    have hn' : (n : ℝ) ≤ t := by exact_mod_cast hn
    have ht' : (t : ℝ) < (n : ℝ) + 1 := by exact_mod_cast ht
    rw [show z t - z n = (y t - y n) + -(d / 2 * ((t : ℝ) - n)) by
      simp only [z, NNReal.coe_natCast]; ring]
    refine (abs_add_le _ _).trans (add_le_add (hbound n t hn ht) ?_)
    rw [abs_neg]
    rw [abs_of_nonneg (mul_nonneg (half_pos hd).le (sub_nonneg.mpr hn'))]
    nlinarith
  exact (tendsto_atTop.mp hz 0).mono fun t ht => sub_nonneg.mp ht

/-- A nonzero mean for the shifted driver gives an eventual linear bound in the drift direction. -/
theorem ae_linear_drift {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {η : Ω → Path} {l : Ω → ℝ≥0∞} (hη : IsDriver c η l μ)
    (hk : c.killing = 0) (hzero : c.Psi 0 = 0) {d : ℝ} (hd : d ≠ 0)
    (hder : HasDerivWithinAt (fun q => (c.Psi q).toReal) d (Ici 0) 0) :
    ∀ᵐ v ∂μ, l v = ⊤ ∧
      (0 < d → ∀ᶠ t : ℝ≥0 in atTop, d / 2 * (t : ℝ) ≤ η v t) ∧
      (d < 0 → ∀ᶠ t : ℝ≥0 in atTop, η v t ≤ d / 2 * (t : ℝ)) := by
  let _ : IsProbabilityMeasure μ := hη.isProbabilityMeasure
  obtain ⟨r, hr, hfin⟩ := exists_psi_ne_top_Ioo_of_deriv c hd hzero hder
  let a := r / 2
  have ha : 0 < a := half_pos hr
  have hfa : c.Psi a ≠ ⊤ := hfin a ⟨ha, half_lt_self hr⟩
  have hnear : ∀ᶠ q in 𝓝[>] 0, c.Psi q ≠ ⊤ :=
    (nhdsGT_basis (0 : ℝ)).mem_iff.mpr ⟨r, hr, hfin⟩
  have hm := integrable_marginal_and_integral_eq c η l μ hη hk hzero ha hfa hder hnear 1
  have hn := tendsto_nat_div c η l μ hη hk hm.1 hr hfin
  rw [show (∫ v, η v 1 ∂μ) = d by simpa using hm.2] at hn
  filter_upwards [ae_lifetime_eq_top c η l μ hη hk, hn,
    ae_tendsto_blockOscillation_div c η μ hη hk hzero ha hfa hder hnear hr hfin] with v hv hn' hosc
  have hb := abs_increment_le_blockOscillation c η μ hη v
  refine ⟨hv, fun hd' => eventually_linear_lower hd' hb hn' hosc, fun hd' => ?_⟩
  have hb' (n : ℕ) (t : ℝ≥0) (hn : (n : ℝ≥0) ≤ t) (ht : t < n + 1) :
      |(-η v t) - (-η v n)| ≤ blockOscillation η v n := by
    rw [neg_sub_neg, abs_sub_comm]
    exact hb n t hn ht
  have h := eventually_linear_lower (neg_pos.mpr hd') hb'
    (by simpa only [neg_div] using hn'.neg) hosc
  exact h.mono fun t ht => by linarith

/-- A finite random lifetime has vanishing survival probability at every positive time scale. -/
theorem tendsto_survival_toReal_zero {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {L : Ω → ℝ≥0∞} (hL : Measurable L) (hfin : ∀ᵐ v ∂ν, L v < ⊤)
    {b : ℝ≥0} (hb : 0 < b) :
    Tendsto (fun t : ℝ≥0 => (ν {v | (b * t : ℝ≥0) < L v}).toReal) atTop (𝓝 0) := by
  let A (t : ℝ≥0) := {v | (b * t : ℝ≥0) < L v}
  have hm (t : ℝ≥0) : MeasurableSet (A t) := measurableSet_lt measurable_const hL
  have ha : Antitone A := fun _ _ h _ hv => (ENNReal.coe_le_coe.mpr (by gcongr)).trans_lt hv
  have hz : ν (⋂ t, A t) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hfin)
    intro v hv
    change ¬ L v < ⊤
    intro hlt
    have hc : ((L v).toNNReal : ℝ≥0∞) = L v := ENNReal.coe_toNNReal hlt.ne
    have he := Set.mem_iInter.mp hv ((L v).toNNReal / b)
    change ((b * ((L v).toNNReal / b) : ℝ≥0) : ℝ≥0∞) < L v at he
    rw [← mul_div_assoc, mul_comm b, mul_div_cancel_right₀ _ hb.ne', hc] at he
    exact (lt_irrefl _ he)
  have ht := tendsto_measure_iInter_atTop (μ := ν) (fun t => (hm t).nullMeasurableSet)
    ha ⟨0, measure_ne_top _ _⟩
  rw [hz] at ht
  have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
  rw [ENNReal.toReal_zero] at h
  exact h

end GrowthFragmentationMartingales.N22
