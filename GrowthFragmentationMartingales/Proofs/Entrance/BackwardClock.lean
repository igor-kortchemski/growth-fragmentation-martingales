/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.Equilibrium
public import GrowthFragmentationMartingales.Proofs.Entrance.Clock
public import Mathlib.Probability.Independence.InfinitePi

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N17

/-- Discounted backward clock series with independent pairs of durations and
discount factors. The duration of a cycle may depend on its own discount factor. -/
theorem ae_discounted_duration_sum_lt_top {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {T W : Ω → ℝ≥0∞}
    (hT : Measurable T) (hW : Measurable W)
    (hTm : (∫⁻ w, T w ∂μ) < ⊤) (hWm : (∫⁻ w, W w ∂μ) < 1) :
    ∀ᵐ w ∂Measure.infinitePi (fun _ : ℕ => μ),
      (∑' n, (∏ i ∈ Finset.range n, W (w i)) * T (w n)) < ⊤ := by
  classical
  let ρ := Measure.infinitePi (fun _ : ℕ => μ)
  let F (n : ℕ) (w : ℕ → Ω) := (∏ i ∈ Finset.range n, W (w i)) * T (w n)
  have hm (n : ℕ) : Measurable (F n) :=
    (Finset.measurable_fun_prod _ fun i _ => hW.comp (measurable_pi_apply i)).mul
      (hT.comp (measurable_pi_apply n))
  have he (n : ℕ) : (∫⁻ w, F n w ∂ρ) = (∫⁻ w, W w ∂μ) ^ n * ∫⁻ w, T w ∂μ := by
    let V (i : ℕ) (x : Ω) := if i = n then T x else W x
    have hV (i : ℕ) : Measurable (V i) := by
      by_cases h : i = n <;> simp only [V, h, ite_true, ite_false, hT, hW]
    have hI : iIndepFun (fun i (w : ℕ → Ω) => V i (w i)) ρ :=
      iIndepFun_infinitePi (P := fun _ : ℕ => μ) hV
    have hprod (w : ℕ → Ω) : F n w = ∏ i ∈ Finset.range (n + 1), V i (w i) := by
      rw [Finset.prod_range_succ]
      simp only [F, V, ite_true]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      rw [ite_eq_right (Finset.mem_range.mp hi).ne]
    simp_rw [hprod]
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hI
      (fun i => (hV i).comp (measurable_pi_apply i))]
    have hmap (i : ℕ) : (∫⁻ w, V i (w i) ∂ρ) = ∫⁻ x, V i x ∂μ := by
      rw [← lintegral_map (hV i) (measurable_pi_apply i), Measure.infinitePi_map_eval]
    simp_rw [hmap]
    rw [Finset.prod_range_succ]
    simp only [V, ite_true]
    congr 1
    calc
      _ = ∏ i ∈ Finset.range n, ∫⁻ w, W w ∂μ := by
        apply Finset.prod_congr rfl
        intro i hi
        simp only [ite_eq_right (Finset.mem_range.mp hi).ne]
      _ = _ := by simp
  apply ae_lt_top (Measurable.tsum hm)
  rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
  change (∑' n, ∫⁻ w, F n w ∂ρ) ≠ ⊤
  simp_rw [he, ENNReal.tsum_mul_right]
  exact (ENNReal.mul_lt_top (tsum_geometric_lt_top.mpr hWm) hTm).ne

/-- The expected discounted contribution of a cycle height is strictly below one. -/
theorem lintegral_cycleDiscount_lt_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {H : Ω → ℝ}
    (hpos : ∀ᵐ w ∂μ, 0 < H w) {β : ℝ} (hβ : 0 < β) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (-(β * H w))) ∂μ) < 1 := by
  let W (w : Ω) := ENNReal.ofReal (Real.exp (-(β * H w)))
  have he : ∀ᵐ w ∂μ, W w < 1 :=
    hpos.mono fun w hw => ENNReal.ofReal_lt_one.mpr
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hβ hw)))
  have hW : (∫⁻ w, W w ∂μ) ≠ ⊤ := by
    have hle : (∫⁻ w, W w ∂μ) ≤ 1 := by
      simpa using lintegral_mono_ae (he.mono fun _ hw => hw.le)
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hn : μ ≠ 0 := by
    intro h
    have := measure_univ (μ := μ)
    simp [h] at this
  simpa using lintegral_strict_mono (μ := μ) (f := W) (g := fun _ => 1)
    hn measurable_const.aemeasurable hW he

/-- The expected complete driver duration of an ordinary cycle is finite. -/
theorem lintegral_cycleDuration_lt_top {c c' : Characteristics} {ωp : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) :
    (∫⁻ p : Ω × ℝ, upperPassage p.2 (y p.1) ∂μ.prod (expMeasure 1)) < ⊤ := by
  let _ := hy.isProbabilityMeasure
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let ρ := μ.prod (expMeasure 1)
  let T (p : Ω × ℝ) := upperPassage p.2 (y p.1)
  obtain ⟨hk, hzero, d, hd, hder⟩ := shift_positive_mean hc hs
  obtain ⟨r, hr, hfin⟩ := DriverLLN.exists_psi_ne_top_Ioo_of_deriv c' hd.ne' hzero hder
  have hevent : ∀ᶠ q in 𝓝[>] (0 : ℝ), c'.Psi q ≠ ⊤ :=
    (nhdsGT_basis (0 : ℝ)).mem_iff.mpr ⟨r, hr, hfin⟩
  have hhalf : r / 2 ∈ Ioo (0 : ℝ) r := ⟨half_pos hr, half_lt_self hr⟩
  obtain ⟨hi, hmean⟩ := DriverLLN.integrable_marginal_and_integral_eq c' y ζ μ hy hk hzero
    hhalf.1 (hfin _ hhalf) hder hevent 1
  simp only [NNReal.coe_one, one_mul] at hmean
  have hI := integrable_marked_duration hy hi (hmean ▸ hd)
  have hr₀ : ∀ᵐ a ∂expMeasure 1, 0 ≤ a := by
    have hz : expMeasure 1 (Iic 0) = 0 := by
      rw [← ofReal_cdf, cdf_expMeasure_eq zero_lt_one]
      simp
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with a ha
    exact (lt_of_not_ge ha).le
  have hrp := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := expMeasure 1)).ae hr₀
  have hTfin : ∀ᵐ p ∂ρ, T p < ⊤ := by
    have h := (shifted_driver_tendsto_atTop hc hs hy).mono fun _ hw => hw.2
    exact ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := expMeasure 1)).ae h).mono
      fun _ hw => upperPassage_lt_top hw
  have hI₀ : ∀ᵐ p ∂ρ, 0 ≤ (T p).toReal * (1 + p.2) :=
    hrp.mono fun _ hp => mul_nonneg ENNReal.toReal_nonneg (by positivity)
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) ((hasFiniteIntegral_iff_ofReal hI₀).mp hI.hasFiniteIntegral)
  filter_upwards [hrp, hTfin] with p hp ht
  change T p ≤ ENNReal.ofReal ((T p).toReal * (1 + p.2))
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ht.ne]
  conv_lhs => rw [← mul_one (T p), ← ENNReal.ofReal_one]
  gcongr
  linarith

/-- A negative-index cycle contributes its Lamperti clock after rescaling
relative to its right endpoint. -/
@[expose] noncomputable def backwardCycleClock {Ω : Type*} (β : ℝ) (y : Ω → Path)
    (p : Ω × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(β * cycleHeight y p))) *
    PlanarMapsGrowthFragmentations.clock β (y p.1) (upperPassage p.2 (y p.1)).toNNReal

/-- The full Lamperti clock from the infinite past through ordinary independent
cycles is finite almost surely. The bound is normalized at their common right
endpoint, and each cycle may have dependent height and duration. -/
theorem ae_backwardCycleClock_sum_lt_top {c c' : Characteristics} {ωp : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ w ∂Measure.infinitePi (fun _ : ℕ => μ.prod (expMeasure 1)),
      (∑' n, (∏ i ∈ Finset.range n, ENNReal.ofReal (Real.exp (-(β * cycleHeight y (w i))))) *
        backwardCycleClock β y (w n)) < ⊤ := by
  let _ := hy.isProbabilityMeasure
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let ρ := μ.prod (expMeasure 1)
  let T (p : Ω × ℝ) := upperPassage p.2 (y p.1)
  let W (p : Ω × ℝ) := ENNReal.ofReal (Real.exp (-(β * cycleHeight y p)))
  have hT : Measurable T := measurable_upperPassage measurable_snd
    (fun s => (hy.measurable s).comp measurable_fst) fun p => hy.cadlag p.1
  have hH := measurable_cycleHeight hy
  have hW : Measurable W :=
    ((measurable_const.mul hH).neg.exp).ennreal_ofReal
  have hpos : ∀ᵐ p ∂ρ, 0 < cycleHeight y p := by
    have h := (renewalStepLaw_properties hc hs hy hlat).2.1
    exact (ae_map_iff hH.aemeasurable measurableSet_Ioi).mp h
  have hfin : ∀ᵐ p ∂ρ, T p < ⊤ :=
    ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := expMeasure 1)).ae
      ((shifted_driver_tendsto_atTop hc hs hy).mono fun _ hw => hw.2)).mono
        fun _ hw => upperPassage_lt_top hw
  have hbound : ∀ᵐ p ∂ρ, backwardCycleClock β y p ≤ T p := by
    filter_upwards [hfin] with p hp
    have hcap : ((T p).toNNReal : ℝ≥0∞) ≤ upperPassage (cycleHeight y p) (y p.1) := by
      rw [ENNReal.coe_toNNReal hp.ne]
      exact cycle_end_le_upperPassage (hy.cadlag p.1) hp le_rfl
    have he := clock_le_before_passage hβ.le hcap
    change W p * _ ≤ T p
    calc
      _ ≤ W p * (ENNReal.ofReal (Real.exp (β * cycleHeight y p)) * (T p).toNNReal) :=
        mul_le_mul_right he _
      _ = T p := by
        change ENNReal.ofReal (Real.exp (-(β * cycleHeight y p))) *
          (ENNReal.ofReal (Real.exp (β * cycleHeight y p)) * (T p).toNNReal) = T p
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul, ENNReal.coe_toNNReal hp.ne]
  have hAll (n : ℕ) : ∀ᵐ w ∂Measure.infinitePi (fun _ : ℕ => ρ),
      backwardCycleClock β y (w n) ≤ T (w n) := by
    have hmap : MeasurePreserving (fun w : ℕ → Ω × ℝ => w n)
        (Measure.infinitePi (fun _ : ℕ => ρ)) ρ :=
      ⟨measurable_pi_apply n, Measure.infinitePi_map_eval _ _⟩
    exact hmap.quasiMeasurePreserving.ae hbound
  filter_upwards [ae_all_iff.mpr hAll, ae_discounted_duration_sum_lt_top ρ hT hW
    (lintegral_cycleDuration_lt_top hc hs hy) (lintegral_cycleDiscount_lt_one ρ hpos hβ)] with w hw hf
  exact (ENNReal.tsum_le_tsum (fun n => mul_le_mul_right (hw n) _)).trans_lt hf

end GrowthFragmentationMartingales.N17
