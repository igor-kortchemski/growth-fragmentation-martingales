/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.BlockMoment
public import GrowthFragmentationMartingales.Proofs.Entrance.MarkedDuration
public import GrowthFragmentationMartingales.Proofs.Entrance.RenewalStep

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open GrowthFragmentationMartingales.DriverLLN
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N17

private theorem tsum_le_duration_add_one (T : ℝ≥0∞) :
    (∑' n : ℕ, if (n : ℝ≥0∞) ≤ T then (1 : ℝ≥0∞) else 0) ≤ T + 1 := by
  by_cases hT : T = ⊤
  · simp [hT]
  let k := ⌊T.toReal⌋₊ + 1
  have hk (n : ℕ) (hn : (n : ℝ≥0∞) ≤ T) : n < k := by
    have hu : (n : ℝ) ≤ T.toReal := by
      exact_mod_cast (ENNReal.toReal_le_toReal (ENNReal.natCast_ne_top n) hT).mpr hn
    exact Nat.lt_succ_of_le (Nat.le_floor hu)
  calc
    _ ≤ ∑' n : ℕ, (↑(Finset.range k) : Set ℕ).indicator (fun _ => (1 : ℝ≥0∞)) n := by
      apply ENNReal.tsum_le_tsum
      intro n
      by_cases hn : (n : ℝ≥0∞) ≤ T
      · rw [ite_eq_left hn, indicator_of_mem (by simpa using hk n hn)]
      · simp [hn]
    _ = k := by rw [← tsum_subtype, tsum_fintype]; simp
    _ ≤ T + 1 := by
      rw [← ENNReal.ofReal_toReal hT, Nat.cast_add, Nat.cast_one]
      gcongr
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (Nat.floor_le ENNReal.toReal_nonneg)

/-- Upward movement on a unit block, bounded using the oscillation and the terminal value. -/
noncomputable def blockReward (y : Path) : ℝ≥0∞ :=
  ENNReal.ofReal (blockFunctional y + |y 1|)

theorem measurable_blockReward : Measurable blockReward :=
  (measurable_blockFunctional.add (by
    simpa only [Real.norm_eq_abs] using
      (measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) 1).norm)).ennreal_ofReal

private theorem height_le_occupation {Ω : Type*} [MeasurableSpace Ω] {c : Characteristics}
    {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞} (hy : IsDriver c y ζ μ)
    {a : ℝ} (ha : 0 ≤ a) (w : Ω) :
    ENNReal.ofReal (y w (upperPassage a (y w)).toNNReal) ≤ ENNReal.ofReal a +
      ∑' n : ℕ, if (n : ℝ≥0∞) ≤ upperPassage a (y w) then
        blockReward (fun t => y w (n + t) - y w n) else 0 := by
  let T := upperPassage a (y w)
  let t := T.toNNReal
  change ENNReal.ofReal (y w t) ≤ _
  by_cases ht : t = 0
  · simp [ht, hy.zero]
  have hpos : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  let k := ⌈(t : ℝ)⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr hpos
  let n := k - 1
  have hnk : n + 1 = k := Nat.sub_add_cancel hk
  have hn : (n : ℝ≥0) < t := by
    exact_mod_cast (Nat.lt_ceil.mp (show n < k by omega))
  have hnt : t ≤ (n : ℝ≥0) + 1 := by
    exact_mod_cast (show (t : ℝ) ≤ (n : ℝ) + 1 by
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, hnk]
      exact Nat.le_ceil _)
  have hT : T ≠ ⊤ := fun he => ht (by simp [t, he])
  have hnT : (n : ℝ≥0∞) < T := by
    rw [← ENNReal.coe_toNNReal hT]
    exact_mod_cast hn
  have hyn := le_level_before_upperPassage hnT
  let R := blockFunctional (fun u : ℝ≥0 => y w (n + u) - y w n) + |y w (n + 1) - y w n|
  have hR : 0 ≤ R := add_nonneg (Real.iSup_nonneg fun _ => abs_nonneg _) (abs_nonneg _)
  have hdiff : y w t - y w n ≤ R := by
    rcases lt_or_eq_of_le hnt with hlt | he
    · exact (le_abs_self _).trans ((abs_increment_le_blockOscillation c y μ hy w n t hn.le hlt).trans
        (le_add_of_nonneg_right (abs_nonneg _)))
    · rw [he]
      exact (le_abs_self _).trans (le_add_of_nonneg_left (Real.iSup_nonneg fun _ => abs_nonneg _))
  calc
    _ ≤ ENNReal.ofReal (a + R) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal a + ENNReal.ofReal R := ENNReal.ofReal_add ha hR
    _ ≤ _ := by
      gcongr
      have hh := ENNReal.le_tsum (f := fun i : ℕ => if (i : ℝ≥0∞) ≤ T then
        blockReward (fun u => y w (i + u) - y w i) else 0) n
      rw [ite_eq_left hnT.le] at hh
      exact hh

/-- A deterministic trigger has a mean passage height bounded by the trigger plus the
mean unit-block reward times one plus the mean duration. -/
theorem lintegral_height_le {Ω : Type*} [MeasurableSpace Ω] {c : Characteristics}
    {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞} (hy : IsDriver c y ζ μ)
    {a : ℝ} (ha : 0 ≤ a) :
    (∫⁻ w, ENNReal.ofReal (y w (upperPassage a (y w)).toNNReal) ∂μ) ≤
      ENNReal.ofReal a + ((∫⁻ w, upperPassage a (y w) ∂μ) + 1) *
        (∫⁻ w, blockReward (y w) ∂μ) := by
  let _ := hy.isProbabilityMeasure
  let T (w : Ω) := upperPassage a (y w)
  let A (n : ℕ) := {w | (n : ℝ≥0∞) ≤ T w}
  let R (n : ℕ) (w : Ω) := blockReward (fun t => y w (n + t) - y w n)
  let K := ∫⁻ w, blockReward (y w) ∂μ
  have hT : Measurable T := measurable_upperPassage measurable_const hy.measurable hy.cadlag
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_le measurable_const hT
  have hR (n : ℕ) : Measurable (R n) :=
    measurable_blockReward.comp (measurable_pi_iff.mpr fun t =>
      (hy.measurable _).sub (hy.measurable _))
  have hmean (n : ℕ) : ∫⁻ w, (A n).indicator (R n) w ∂μ = μ (A n) * K := by
    obtain ⟨S, hS, he⟩ := beforeCut_upperPassage hy.cadlag a (n : ℝ≥0)
    have hAe : A n = N6.driverPast y n ⁻¹' Sᶜ := by
      rw [preimage_compl, ← he, univ_inter]
      ext w
      change (n : ℝ≥0∞) ≤ T w ↔ ¬ T w < (n : ℝ≥0∞)
      exact not_lt.symm
    have hSm : Measurable (Sᶜ.indicator (fun _ => (1 : ℝ≥0∞))) :=
      measurable_const.indicator hS.compl
    have hInd := (N4.indepFun_process_shift hy (n : ℝ≥0)).comp hSm measurable_blockReward
    have hm : Measurable ((A n).indicator (fun _ => (1 : ℝ≥0∞))) :=
      measurable_const.indicator (hA n)
    have hId : IndepFun ((A n).indicator (fun _ => (1 : ℝ≥0∞))) (R n) μ := by
      rw [hAe]
      exact hInd
    have hmul (w : Ω) : (A n).indicator (R n) w =
        (A n).indicator (fun _ => (1 : ℝ≥0∞)) w * R n w := by
      by_cases hw : w ∈ A n <;> simp [hw]
    simp_rw [hmul]
    change (∫⁻ w, (((A n).indicator (fun _ => (1 : ℝ≥0∞))) * R n) w ∂μ) = _
    rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hm (hR n) hId,
      lintegral_indicator_const (hA n), one_mul]
    have hy' := N4.isDriver_shift hy (n : ℝ≥0)
    have hD : IdentDistrib y (fun w t => y w (n + t) - y w n) μ μ :=
      ⟨(measurable_pi_iff.mpr hy.measurable).aemeasurable,
        (measurable_pi_iff.mpr hy'.measurable).aemeasurable, N6.driverPathLaw_eq hy hy'⟩
    have he : (∫⁻ w, R n w ∂μ) = K := (hD.comp measurable_blockReward).lintegral_eq.symm
    rw [he]
  have hcount : (∑' n, μ (A n)) ≤ (∫⁻ w, T w ∂μ) + 1 := by
    calc
      _ = ∫⁻ w, ∑' n, (A n).indicator (fun _ => (1 : ℝ≥0∞)) w ∂μ := by
        rw [lintegral_tsum (fun n => (measurable_const.indicator (hA n)).aemeasurable)]
        simp_rw [lintegral_indicator_const (hA _), one_mul]
      _ ≤ ∫⁻ w, T w + 1 ∂μ := by
        apply lintegral_mono
        intro w
        simpa [A, indicator] using tsum_le_duration_add_one (T w)
      _ = _ := by rw [lintegral_add_right T measurable_const, lintegral_one, measure_univ]
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal a + ∑' n, (A n).indicator (R n) w ∂μ := by
      apply lintegral_mono
      intro w
      simpa [T, A, R, indicator] using height_le_occupation hy ha w
    _ = ENNReal.ofReal a + (∑' n, μ (A n)) * K := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_tsum (fun n => ((hR n).indicator (hA n)).aemeasurable)]
      simp_rw [hmean, ENNReal.tsum_mul_right]
    _ ≤ _ := by gcongr

/-- The exponentially triggered renewal step has a finite first moment. -/
theorem integrable_renewalStepLaw {c c' : Characteristics} {ωp : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) : Integrable id (renewalStepLaw μ y) := by
  let _ := hy.isProbabilityMeasure
  let ν := expMeasure 1
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  obtain ⟨hk, hzero, d, hd, hder⟩ := shift_positive_mean hc hs
  obtain ⟨r, hr, hfin⟩ := exists_psi_ne_top_Ioo_of_deriv c' hd.ne' hzero hder
  have hevent : ∀ᶠ q in 𝓝[>] (0 : ℝ), c'.Psi q ≠ ⊤ :=
    (nhdsGT_basis (0 : ℝ)).mem_iff.mpr ⟨r, hr, hfin⟩
  have hhalf : r / 2 ∈ Ioo (0 : ℝ) r := ⟨half_pos hr, half_lt_self hr⟩
  obtain ⟨hi, hmean⟩ := integrable_marginal_and_integral_eq c' y ζ μ hy hk hzero
    hhalf.1 (hfin _ hhalf) hder hevent 1
  simp only [NNReal.coe_one, one_mul] at hmean
  let T (p : Ω × ℝ) := upperPassage p.2 (y p.1)
  let H (p : Ω × ℝ) := y p.1 (T p).toNNReal
  have hT : Measurable T := measurable_upperPassage measurable_snd
    (fun s => (hy.measurable s).comp measurable_fst) fun p => hy.cadlag p.1
  have hH : Measurable H := DLoc.measurable_eval₂.comp
    (((N4.measurable_driverPath hy).comp measurable_fst).prodMk
      (ENNReal.measurable_toNNReal.comp hT))
  have hr₀ : ∀ᵐ a ∂ν, 0 ≤ a := by
    have hz : ν (Iic 0) = 0 := by
      change expMeasure 1 (Iic 0) = 0
      rw [← ofReal_cdf, cdf_expMeasure_eq zero_lt_one]
      simp
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with a ha
    exact (lt_of_not_ge ha).le
  have hrp := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae hr₀
  have hTfin : ∀ᵐ p ∂μ.prod ν, T p < ⊤ := by
    have h := (shifted_driver_tendsto_atTop hc hs hy).mono fun _ hw => hw.2
    exact ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae h).mono
      fun _ hw => upperPassage_lt_top hw
  have hH₀ : 0 ≤ᵐ[μ.prod ν] H := by
    filter_upwards [hrp, hTfin] with p hp ht
    exact hp.trans (level_le_at_upperPassage (hy.cadlag p.1) ht)
  have hTm : (∫⁻ p, T p ∂μ.prod ν) < ⊤ := by
    have hI := integrable_marked_duration hy hi (hmean ▸ hd)
    have hI₀ : ∀ᵐ p ∂μ.prod ν, 0 ≤ (T p).toReal * (1 + p.2) :=
      hrp.mono fun _ hp => mul_nonneg ENNReal.toReal_nonneg (by positivity)
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) ((hasFiniteIntegral_iff_ofReal hI₀).mp hI.hasFiniteIntegral)
    filter_upwards [hrp, hTfin] with p hp ht
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ht.ne]
    conv_lhs => rw [← mul_one (T p), ← ENNReal.ofReal_one]
    gcongr
    linarith
  have hL : (∫⁻ w, blockReward (y w) ∂μ) < ⊤ := by
    have hI := (integrable_blockFunctional hc hs hy).add hi.abs
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun w =>
      add_nonneg (Real.iSup_nonneg fun _ => abs_nonneg _) (abs_nonneg _))).mp hI.hasFiniteIntegral
  have hrI : (∫⁻ a, ENNReal.ofReal a ∂ν) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) (lintegral_expMeasure_quadratic_lt_top 0 le_rfl)
    filter_upwards [hr₀] with a ha
    apply ENNReal.ofReal_le_ofReal
    nlinarith
  rw [renewalStepLaw]
  change Integrable id ((μ.prod ν).map H)
  rw [integrable_map_measure measurable_id.aestronglyMeasurable hH.aemeasurable]
  refine ⟨hH.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hH₀).mpr ?_⟩
  let K := ∫⁻ w, blockReward (y w) ∂μ
  have hD : Measurable (fun a => ∫⁻ w, upperPassage a (y w) ∂μ) := hT.lintegral_prod_left'
  rw [lintegral_prod_symm _ hH.ennreal_ofReal.aemeasurable]
  calc
    _ ≤ ∫⁻ a, ENNReal.ofReal a + ((∫⁻ w, upperPassage a (y w) ∂μ) + 1) * K ∂ν :=
      lintegral_mono_ae (hr₀.mono fun _ ha => lintegral_height_le hy ha)
    _ = (∫⁻ a, ENNReal.ofReal a ∂ν) + (((∫⁻ p, T p ∂μ.prod ν) + 1) * K) := by
      have hOf : Measurable (fun a : ℝ => ENNReal.ofReal a) := measurable_id.ennreal_ofReal
      rw [lintegral_add_left hOf, lintegral_mul_const _ (hD.add_const 1),
        lintegral_add_right (fun a => ∫⁻ w, upperPassage a (y w) ∂μ) measurable_const, lintegral_one, measure_univ,
        lintegral_prod_symm _ hT.aemeasurable]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hrI,
      ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨hTm, ENNReal.one_lt_top⟩) hL⟩

end GrowthFragmentationMartingales.N17
