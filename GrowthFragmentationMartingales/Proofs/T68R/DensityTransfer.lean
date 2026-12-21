/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

public section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace GrowthFragmentationMartingales.T68R

/-- Weak convergence of probability densities with preserved mean one
gives uniform absolute continuity of the tilted laws. This applies to
outer-probability events through measurable supersets. -/
theorem eventually_withDensity_small_of_small {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) (D : ℕ → Ω → ℝ≥0) (hm : ∀ n, Measurable (D n))
    (hmean : ∀ n, (∫⁻ w, (D n w : ℝ≥0∞) ∂μ n) = 1)
    (Q : ℕ → ProbabilityMeasure ℝ≥0) (hQ : ∀ n, (Q n : Measure ℝ≥0) = (μ n).map (D n))
    (R : ProbabilityMeasure ℝ≥0) (hR : Tendsto Q atTop (𝓝 R))
    (hRmean : (∫⁻ w : ℝ≥0, (w : ℝ≥0∞) ∂(R : Measure ℝ≥0)) = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ᶠ n in atTop, ∀ E : Set Ω, μ n E ≤ δ →
      (μ n).withDensity (fun w => (D n w : ℝ≥0∞)) E < ENNReal.ofReal ε := by
  let f (k : ℕ) : ℝ≥0 →ᵇ ℝ≥0 := BoundedContinuousFunction.mkOfBound
    ⟨fun x => min x (k + 1 : ℝ≥0), continuous_id.min continuous_const⟩ (k + 1)
    (fun x y => by
      change dist (min x (k + 1 : ℝ≥0)) (min y (k + 1 : ℝ≥0)) ≤ _
      rw [NNReal.dist_eq, abs_le]
      have h₁ : ((min x (k + 1 : ℝ≥0) : ℝ≥0) : ℝ) ≤ k + 1 := by exact_mod_cast min_le_right x _
      have h₂ : ((min y (k + 1 : ℝ≥0) : ℝ≥0) : ℝ) ≤ k + 1 := by exact_mod_cast min_le_right y _
      constructor <;> linarith [NNReal.coe_nonneg (min x (k + 1)), NNReal.coe_nonneg (min y (k + 1))])
  let A (k : ℕ) := ∫⁻ w, (f k w : ℝ≥0∞) ∂(R : Measure ℝ≥0)
  have hmono : Monotone A := fun i j hij =>
    lintegral_mono fun x => ENNReal.coe_le_coe.mpr (min_le_min_left x (by gcongr))
  have hiSup : (⨆ k, A k) = 1 := by
    rw [← hRmean]
    change (⨆ k, ∫⁻ w, (f k w : ℝ≥0∞) ∂(R : Measure ℝ≥0)) = _
    rw [← lintegral_iSup (fun k => (f k).continuous.measurable.coe_nnreal_ennreal)
      (fun i j hij x => ENNReal.coe_le_coe.mpr (min_le_min_left x (by gcongr)))]
    refine lintegral_congr fun w => le_antisymm (iSup_le fun k =>
      ENNReal.coe_le_coe.mpr (min_le_left w _)) ?_
    obtain ⟨k, hk⟩ := exists_nat_ge w
    have hk' : w ≤ (k + 1 : ℝ≥0) := hk.trans (le_self_add)
    exact le_iSup_of_le k (ENNReal.coe_le_coe.mpr (le_min le_rfl hk'))
  have hA : Tendsto A atTop (𝓝 1) := hiSup ▸ tendsto_atTop_iSup hmono
  have hsub : Tendsto (fun k => 1 - A k) atTop (𝓝 0) := by
    simpa only [tsub_self] using ENNReal.Tendsto.sub
      (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hA (Or.inl ENNReal.one_ne_top)
  let e := ENNReal.ofReal (ε / 2)
  have he : 0 < e := ENNReal.ofReal_pos.mpr (half_pos hε)
  obtain ⟨K, hK⟩ := (hsub.eventually (gt_mem_nhds he)).exists
  let g (n : ℕ) (w : Ω) : ℝ≥0∞ := (f K (D n w) : ℝ≥0∞)
  have hg (n : ℕ) : Measurable (g n) :=
    ((f K).continuous.measurable.comp (hm n)).coe_nnreal_ennreal
  have hgw (n : ℕ) (w : Ω) : g n w ≤ (D n w : ℝ≥0∞) := ENNReal.coe_le_coe.mpr (min_le_left _ _)
  have ht := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hR) (f K)
  simp_rw [hQ, lintegral_map (f K).continuous.measurable.coe_nnreal_ennreal (hm _)] at ht
  change Tendsto (fun n => ∫⁻ w, g n w ∂μ n) atTop (𝓝 (A K)) at ht
  have hrest : ∀ᶠ n in atTop, (∫⁻ w, (D n w : ℝ≥0∞) - g n w ∂μ n) < e := by
    have hh := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) ht
      (Or.inl ENNReal.one_ne_top)
    filter_upwards [hh.eventually (gt_mem_nhds hK)] with n hn
    rw [lintegral_sub (hg n)
      (ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono (hgw n)).trans_eq (hmean n)))
      (Eventually.of_forall (hgw n)), hmean]
    exact hn
  let C : ℝ≥0∞ := (K : ℝ≥0∞) + 1
  have hC : C ≠ 0 := by simp [C]
  have hCf : C ≠ ⊤ := by simp [C]
  refine ⟨e / C, ENNReal.div_pos he.ne' hCf, ?_⟩
  filter_upwards [hrest] with n hn E hE
  let S := toMeasurable (μ n) E
  have hS : MeasurableSet S := measurableSet_toMeasurable _ _
  have hgs : (∫⁻ w in S, g n w ∂μ n) ≤ e := by
    calc
      _ ≤ ∫⁻ _ in S, C ∂μ n := lintegral_mono fun w => by
        change ((min (D n w) (K + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) ≤ C
        simp [C]
      _ = C * μ n S := setLIntegral_const _ _
      _ ≤ C * (e / C) := mul_le_mul_right ((measure_toMeasurable E).trans_le hE) _
      _ = e := by rw [mul_comm, ENNReal.div_mul_cancel hC hCf]
  have hei : e + e = ENNReal.ofReal ε := by
    dsimp [e]
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  calc
    _ ≤ (μ n).withDensity (fun w => (D n w : ℝ≥0∞)) S :=
      measure_mono (subset_toMeasurable _ _)
    _ = (∫⁻ w in S, g n w ∂μ n) + ∫⁻ w in S, (D n w : ℝ≥0∞) - g n w ∂μ n := by
      rw [withDensity_apply _ hS, ← lintegral_add_left (hg n)]
      exact lintegral_congr fun w => (add_tsub_cancel_of_le (hgw n w)).symm
    _ < e + e := ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hgs)
      hgs ((setLIntegral_le_lintegral _ _).trans_lt hn)
    _ = _ := hei

end GrowthFragmentationMartingales.T68R
