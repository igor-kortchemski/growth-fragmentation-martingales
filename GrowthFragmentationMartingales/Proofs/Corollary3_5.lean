/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6

public import GrowthFragmentationMartingales.Proofs.C35.Survival
public import GrowthFragmentationMartingales.Proofs.C35.Scaling
public import GrowthFragmentationMartingales.Proofs.C35.Sampling
public import GrowthFragmentationMartingales.Proofs.C35.ExponentialSplit
public import GrowthFragmentationMartingales.Proofs.C35.CramerTilt
public import GrowthFragmentationMartingales.Proofs.C35.Ladder
public import GrowthFragmentationMartingales.Proofs.C35.Renewal
public import GrowthFragmentationMartingales.Proofs.C35.LadderNonLattice
public import GrowthFragmentationMartingales.Proofs.C35.SignedKeyRenewal
public import GrowthFragmentationMartingales.Proofs.C35.RenewalSmoothing
public import GrowthFragmentationMartingales.Proofs.C35.PerpetuityRenewal
public import GrowthFragmentationMartingales.Proofs.C35.Unsmoothing
public import GrowthFragmentationMartingales.Proofs.C35.Defect
public import GrowthFragmentationMartingales.Proofs.C35.SpineCramer
public import GrowthFragmentationMartingales.Proofs.C35.PerpetuityTail
public import GrowthFragmentationMartingales.Proofs.C35.SpineTail
public import GrowthFragmentationMartingales.Proofs.C35.Moments
public import GrowthFragmentationMartingales.Proofs.C35.MarginalTilt
public import GrowthFragmentationMartingales.Proofs.C35.ClockMoment
public import GrowthFragmentationMartingales.Proofs.C35.FractionalClockMoment
public import GrowthFragmentationMartingales.Proofs.C35.Branching
public import GrowthFragmentationMartingales.Proofs.C35.Lifetime

/-!
# Corollary 3.5 (`C3`)

1. `N22.lintegral_popSum_eq_survival` and `N22.integral_popSum_eq_survival` identify the mean
   at either positive root with the initial power times the shifted Lamperti survival probability.
2. `N22.setLIntegral_popSum_branching` and `N22.condExp_popSum_of_mean_bound` reduce the
   conditional expectation to one-cell means. `N22.ae_linear_drift` gives the lifetime regimes.
3. For each finite-lifetime sign, the remaining unit-start goal, with `β = (ωp - ωm) / |α|`,
   has the form
   `∃ C : ℝ, 0 < C ∧ Tendsto (fun u : ℝ≥0 => (ν {v | (u : ℝ≥0∞) <
     lampertiTotal α (η v) ⊤}).toReal / (u : ℝ) ^ (-β)) atTop (𝓝 C)`.
   `N22.sampledDriver_compl_lattice_pos` supplies signed non-arithmeticity at an independent
   exponential time. `N22.spineLifetimeLaw_perpetuityTail` splits the lifetime there, and
   `N22.lintegral_sampled_spine_tilt` and its reverse identify the endpoint change of law.
4. `N22.spineLifetime_weightedLogTail_renewal_equation` gives the nonnegative defect of the
   weighted log-tail.
   `N22.signedRenewal_eq_ladder_convolution` factors the signed potential through strict ascending
   ladder heights. `N22.tendsto_smoothed_renewal_solution` applies BGW's positive-step key renewal
   theorem and exponential smoothing to an integrable defect.
5. `N22.lintegral_perpetuityDefect` computes the defect mass. Its positivity follows from
   the strictly positive elapsed clock. `N22.lintegral_spineLifetimeLaw_rpow_lt_top` gives the
   subcritical lifetime moments from the critical clock moment.
6. `N22.tendsto_perpetuity_tail` solves the equation and removes smoothing using monotonicity of
   survival. `N22.tendsto_mean_ratio_of_spine_tail` gives the limit from every `x > 0`.
7. `N22.lintegral_spineCutLaw_clock_rpow_lt_top_of_one_le` proves the critical clock moment by
   Hölder for `1 ≤ β`. For `0 < β < 1`, `N22.measure_grid_crossing_le` bounds the first
   crossing on a finite grid by the terminal tail with a shift. Right continuity extends the
   bound to the interval. `N22.exists_spineCutLaw_clock_rpow_lt_top` absorbs the resulting
   exponential growth into the independent cut rate.
8. `N22.corollary3_5_of_fractional_spine_clock_moment` assembles the estimates and
   the martingale clauses into `corollary3_5_proof : Corollary3_5`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales

namespace N22

open N2Shift N5 N13 DriverLLN

private theorem mean_lt_zero_of_exp {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {X : Ω → ℝ} {a : ℝ} (ha : 0 < a) (hX : Integrable X ν)
    (hexp : Integrable (fun v => Real.exp (a * X v)) ν)
    (hm : mgf X ν a = 1) (hnd : ¬ X =ᵐ[ν] 0) : (∫ v, X v ∂ν) < 0 := by
  let D v := Real.exp (a * X v) - (a * X v + 1)
  have hD : Integrable D ν := hexp.sub ((hX.const_mul a).add (integrable_const 1))
  have hD0 : 0 ≤ D := fun v => sub_nonneg.mpr (Real.add_one_le_exp _)
  have hdpos : 0 < ∫ v, D v ∂ν := by
    refine lt_of_le_of_ne (integral_nonneg hD0) fun he => hnd ?_
    have hzero := (integral_eq_zero_iff_of_nonneg hD0 hD).mp he.symm
    filter_upwards [hzero] with v hv
    by_contra hn
    exact (Real.add_one_lt_exp (mul_ne_zero ha.ne' hn)).ne (sub_eq_zero.mp hv).symm
  have he : (∫ v, D v ∂ν) = -(a * ∫ v, X v ∂ν) := by
    have hlin : Integrable (fun v => a * X v + 1) ν :=
      (hX.const_mul a).add (integrable_const 1)
    change (∫ v, Real.exp (a * X v) - (a * X v + 1) ∂ν) = _
    rw [integral_sub hexp hlin, integral_add (hX.const_mul a) (integrable_const 1),
      integral_const_mul]
    change mgf X ν a - (a * (∫ v, X v ∂ν) + ∫ _ : Ω, (1 : ℝ) ∂ν) = _
    simp [hm]
  rw [he] at hdpos
  exact lt_of_not_ge fun h => (not_lt_of_ge (mul_nonneg ha.le h)) (neg_pos.mp hdpos)

private theorem lower_shift_derivative {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {c c' : Characteristics} {wm wp : ℝ} {η : Ω → Path} {l : Ω → ℝ≥0∞}
    (hu : c.IsUpperRoot wp) (hl : c.IsLowerRoot wm wp)
    (hs : c'.IsShiftOf c wm) (hη : IsDriver c' η l ν) :
    ∃ d : ℝ, d < 0 ∧ HasDerivWithinAt (fun q => (c'.Psi q).toReal) d (Ici 0) 0 := by
  obtain ⟨_, hlt, hroot, hfin, d, hder⟩ := hl
  have hk := killing_eq_zero_of_shift hroot hs
  have hzero : c'.Psi 0 = 0 := by simpa [hroot] using hs 0 le_rfl
  have hder' : HasDerivWithinAt (fun q => (c'.Psi q).toReal) d (Ici 0) 0 := by
    have hcomp := hder.comp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).add_const wm).hasDerivWithinAt
      (show MapsTo (fun q : ℝ => q + wm) (Ici 0) (Ici wm) from fun q hq => by
        exact le_add_of_nonneg_left hq) (by simp)
    refine (show HasDerivWithinAt (fun q : ℝ => c.kappaReal (q + wm)) d (Ici 0) 0 by
      simpa only [Function.comp_def, id_eq, mul_one] using hcomp).congr (fun q hq => congrArg EReal.toReal (hs q hq)) ?_
    exact congrArg EReal.toReal (hs 0 le_rfl)
  let a := wp - wm
  have ha : 0 < a := sub_pos.mpr hlt
  have heq : c'.Psi a = 0 := by
    rw [hs a ha.le, show a + wm = wp by dsimp [a]; ring, hu.2.2.1]
  have hnear : ∀ᶠ q in 𝓝[>] 0, c'.Psi q ≠ ⊤ :=
    (nhdsGT_basis (0 : ℝ)).mem_iff.mpr ⟨a, ha, fun q hq => by
      change c'.Psi q ≠ ⊤
      rw [hs q hq.1.le]
      exact hfin _ ⟨by linarith [hq.1], by dsimp [a] at hq; linarith [hq.2]⟩⟩
  let _ : IsProbabilityMeasure ν := hη.isProbabilityMeasure
  have hfa : c'.Psi a ≠ ⊤ := heq ▸ EReal.zero_ne_top
  have hm := integrable_marginal_and_integral_eq c' η l ν hη hk hzero ha hfa hder' hnear 1
  have hnd : ¬ (fun v => η v 1) =ᵐ[ν] 0 := by
    intro hz
    obtain ⟨du, hdu, hdu'⟩ := hu.2.2.2
    have hne : ∀ᶠ z in 𝓝[>] wp, c.kappaReal z ≠ 0 :=
      (hdu'.eventually_ne hdu.ne' (c := 0)).filter_mono
        (nhdsWithin_mono _ fun _ hz => ne_of_gt hz)
    have hright : ∀ᶠ z in 𝓝[>] wp, wp < z := self_mem_nhdsWithin
    obtain ⟨z, hzne, hzfin, hzgt⟩ :=
      (hne.and ((hu.2.1.filter_mono nhdsWithin_le_nhds).and hright)).exists
    let q := z - wm
    have hq : 0 ≤ q := by dsimp [q]; linarith
    have hshift : c'.Psi q = c.kappa z := by rw [hs q hq, show q + wm = z by dsimp [q]; ring]
    have hmgf := mgf_marginal c' η l ν hη hk 1 hq (hshift ▸ hzfin)
    have hz' : mgf (fun v => η v 1) ν q = 1 := by
      change (∫ v, Real.exp (q * η v 1) ∂ν) = _
      rw [integral_congr_ae (g := fun _ => 1) (hz.mono fun v hv => by simp [hv])]
      simp
    rw [hz', hshift] at hmgf
    apply hzne
    unfold Characteristics.kappaReal
    exact Real.exp_injective (by simpa using hmgf.symm)
  have he := mgf_marginal c' η l ν hη hk 1 ha.le hfa
  have hneg := mean_lt_zero_of_exp ha hm.1
    (integrable_exp_marginal c' η l ν hη hk 1 ha.le hfa) (by simp [he, heq]) hnd
  exact ⟨d, by simpa [hm.2] using hneg, hder'⟩

private theorem meanPopSum_bounds {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {c c' : Characteristics}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {η : Ω' → Path} {l : Ω' → ℝ≥0∞} {w r α : ℝ}
    (hw : 0 < w) (hroot : c.kappa w = 0) (hneg : c.levy (Iio 0) ≠ 0)
    (hr : 0 < r) (hstrip : ∀ q ∈ Icc 0 r, c.Psi (q + w) ≠ ⊤)
    (hs : c'.IsShiftOf c w) (hξ : IsCellDriving c ξ ζ μ) (hη : IsDriver c' η l ν) :
    (∀ z > 0, ∀ t, meanPopSum α w ξ ζ μ t z ≤ ENNReal.ofReal (z ^ w)) ∧
    ((∀ᵐ v ∂ν, lampertiTotal α (η v) (l v) = ⊤) →
      ∀ z > 0, ∀ t, meanPopSum α w ξ ζ μ t z = ENNReal.ofReal (z ^ w)) := by
  let _ : IsProbabilityMeasure ν := hη.isProbabilityMeasure
  have he {z : ℝ} (hz : 0 < z) (t : ℝ≥0) :
      meanPopSum α w ξ ζ μ t z = ENNReal.ofReal (z ^ w) *
        ν {v | (clockScale α z * t : ℝ≥0) < lampertiTotal α (η v) (l v)} :=
    lintegral_popSum_eq_survival (α := α) hw hroot hneg hr hstrip hs hz hξ hη t
  refine ⟨fun z hz t => ?_, fun htop z hz t => ?_⟩
  · rw [he hz]
    exact mul_le_of_le_one_right' (prob_le_one)
  · have hA : {v | (clockScale α z * t : ℝ≥0) < lampertiTotal α (η v) (l v)} =ᵐ[ν]
        univ := htop.mono fun v hv => by simp [hv, ENNReal.mul_lt_top]
    rw [he hz, measure_congr hA, measure_univ, mul_one]

private theorem lampertiTotal_eq_top_of_pos_drift {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {c : Characteristics} {η : Ω → Path} {l : Ω → ℝ≥0∞} {d α : ℝ}
    (hη : IsDriver c η l ν) (hk : c.killing = 0) (hz : c.Psi 0 = 0)
    (hd : 0 < d) (hder : HasDerivWithinAt (fun q => (c.Psi q).toReal) d (Ici 0) 0)
    (hα : α ≤ 0) : ∀ᵐ v ∂ν, lampertiTotal α (η v) (l v) = ⊤ := by
  filter_upwards [ae_linear_drift hη hk hz hd.ne' hder] with v hv
  rw [hv.1]
  apply lampertiTotal_eq_top_of_eventually_nonneg
  exact (hv.2.1 hd).mono fun t ht =>
    mul_nonneg (neg_nonneg.mpr hα) ((by positivity : 0 ≤ d / 2 * (t : ℝ)).trans ht)

private theorem lampertiTotal_eq_top_of_neg_drift {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {c : Characteristics} {η : Ω → Path} {l : Ω → ℝ≥0∞} {d α : ℝ}
    (hη : IsDriver c η l ν) (hk : c.killing = 0) (hz : c.Psi 0 = 0)
    (hd : d < 0) (hder : HasDerivWithinAt (fun q => (c.Psi q).toReal) d (Ici 0) 0)
    (hα : 0 ≤ α) : ∀ᵐ v ∂ν, lampertiTotal α (η v) (l v) = ⊤ := by
  filter_upwards [ae_linear_drift hη hk hz hd.ne hder] with v hv
  rw [hv.1]
  apply lampertiTotal_eq_top_of_eventually_nonneg
  exact (hv.2.2 hd).mono fun t ht => mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hα)
    (ht.trans (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hd.le (by norm_num)) t.coe_nonneg))

private theorem lampertiTotal_lt_top_of_pos_drift {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {c : Characteristics} {η : Ω → Path} {l : Ω → ℝ≥0∞} {d α : ℝ}
    (hη : IsDriver c η l ν) (hk : c.killing = 0) (hz : c.Psi 0 = 0)
    (hd : 0 < d) (hder : HasDerivWithinAt (fun q => (c.Psi q).toReal) d (Ici 0) 0)
    (hα : 0 < α) : ∀ᵐ v ∂ν, lampertiTotal α (η v) (l v) < ⊤ := by
  filter_upwards [ae_linear_drift hη hk hz hd.ne' hder] with v hv
  rw [hv.1]
  refine lampertiTotal_lt_top_of_eventually_le_linear (hη.cadlag v)
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hα) (half_pos hd)) ?_
  exact (hv.2.1 hd).mono fun t ht => by
    rw [mul_assoc]
    exact mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr hα.le)

private theorem lampertiTotal_lt_top_of_neg_drift {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {c : Characteristics} {η : Ω → Path} {l : Ω → ℝ≥0∞} {d α : ℝ}
    (hη : IsDriver c η l ν) (hk : c.killing = 0) (hz : c.Psi 0 = 0)
    (hd : d < 0) (hder : HasDerivWithinAt (fun q => (c.Psi q).toReal) d (Ici 0) 0)
    (hα : α < 0) : ∀ᵐ v ∂ν, lampertiTotal α (η v) (l v) < ⊤ := by
  filter_upwards [ae_linear_drift hη hk hz hd.ne hder] with v hv
  rw [hv.1]
  refine lampertiTotal_lt_top_of_eventually_le_linear (hη.cadlag v)
    (show (-α) * (d / 2) < 0 from mul_neg_of_pos_of_neg (neg_pos.mpr hα) (by linarith)) ?_
  exact (hv.2.2 hd).mono fun t ht => by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (neg_nonneg.mpr hα.le)

end N22

open N22 N5 N13 N2Shift

/-- The martingale and supermartingale clauses of Corollary 3.5 (`C3`),
including the vanishing upper-root mean in the finite-lifetime regime. -/
theorem corollary3_5_martingale_clauses
    (c : Characteristics) (ωp α x : ℝ) (hadm : c.IsAdmissible ωp) (hx : 0 < x)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
    (ζ : Ω → Ulam → ℝ≥0∞) (hξ : IsCellDriving c ξ ζ μ) :
    let M : ℝ → ℝ≥0 → Ω → ℝ := fun w t v => (popSum α x (ξ v) (ζ v) w t).toReal
    let F : ℝ≥0 → MeasurableSpace Ω := popFiltration α x ξ ζ
    ((α ≤ 0 → ∀ s t : ℝ≥0, s ≤ t → Integrable (M ωp t) μ ∧ μ[M ωp t | F s] =ᵐ[μ] M ωp s) ∧
        (0 < α → (∀ s t : ℝ≥0, s ≤ t → Integrable (M ωp t) μ ∧ μ[M ωp t | F s] ≤ᵐ[μ] M ωp s) ∧
          Tendsto (fun t : ℝ≥0 => ∫ v, M ωp t v ∂μ) atTop (𝓝 0))) ∧
      ∀ ωm : ℝ, c.IsLowerRoot ωm ωp →
        (0 ≤ α → ∀ s t : ℝ≥0, s ≤ t → Integrable (M ωm t) μ ∧ μ[M ωm t | F s] =ᵐ[μ] M ωm s) ∧
        (α < 0 → ∀ s t : ℝ≥0, s ≤ t → Integrable (M ωm t) μ ∧ μ[M ωm t | F s] ≤ᵐ[μ] M ωm s) := by
  intro M F
  let _ : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  obtain ⟨cp, hkp, _, _, hsp, hzp, dp, hdp, _, hDp⟩ := lemma2_1_analytic c ωp hadm
  obtain ⟨Ωp, mp, νp, ηp, lp, hp⟩ := exists_driver cp
  let _ : MeasurableSpace Ωp := mp
  let _ : IsProbabilityMeasure νp := hp.isProbabilityMeasure
  obtain ⟨rp, hrp, hstripP⟩ := exists_esscher_strip hadm
  have hP := meanPopSum_bounds (α := α) hadm.2.1 hadm.2.2.2.1 hadm.1 hrp hstripP hsp hξ hp
  have condP {s t : ℝ≥0} (hst : s ≤ t) :=
    condExp_popSum_of_mean_bound hadm hx hξ hP.1 hst
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hα s t hst
    exact ⟨(condP hst).1, (condP hst).2.2 fun z hz => hP.2
      (lampertiTotal_eq_top_of_pos_drift hp hkp hzp hdp hDp hα) z hz (t - s)⟩
  · intro hα
    refine ⟨fun _ _ hst => ⟨(condP hst).1, (condP hst).2.1⟩, ?_⟩
    have hL : Measurable (fun v => lampertiTotal α (ηp v) (lp v)) :=
      (measurable_dloc_lampertiTotal α).comp
        (hp.measurable_lifetime.prodMk (N4.measurable_driverPath hp))
    have ht := tendsto_survival_toReal_zero hL
      (lampertiTotal_lt_top_of_pos_drift hp hkp hzp hdp hDp hα) (clockScale_pos (α := α) hx)
    have h := ht.const_mul (x ^ ωp)
    rw [mul_zero] at h
    apply h.congr
    intro t
    exact (integral_popSum_eq_survival (α := α) hadm.2.1 hadm.2.2.2.1 hadm.1 hrp hstripP
      hsp hx hξ hp t).2.symm
  · intro ωm hm
    have hrm : 0 < ωp - ωm := sub_pos.mpr hm.2.1
    have hfin : ∀ q ∈ Icc ωm (ωm + (ωp - ωm)), c.kappa q ≠ ⊤ := by
      simpa only [add_sub_cancel] using hm.2.2.2.1
    obtain ⟨cm, hkm, _, _, hsm⟩ :=
      exists_shift_tilted c ωm hm.1 hm.2.2.1 ⟨ωp - ωm, hrm, hfin⟩
    obtain ⟨Ωm, mm, νm, ηm, lm, hηm⟩ := exists_driver cm
    let _ : MeasurableSpace Ωm := mm
    have hzm : cm.Psi 0 = 0 := by simpa [hm.2.2.1] using hsm 0 le_rfl
    have hstripM (q : ℝ) (hq : q ∈ Icc 0 (ωp - ωm)) : c.Psi (q + ωm) ≠ ⊤ :=
      (psi_ne_top_iff c (q + ωm)).mpr
        (largeMoment_ne_top_of_kappa_ne_top (hfin _ ⟨by linarith [hq.1], by linarith [hq.2]⟩))
    obtain ⟨dm, hdm, hDm⟩ := lower_shift_derivative hadm.2 hm hsm hηm
    have hM := meanPopSum_bounds (α := α) hm.1 hm.2.2.1 hadm.1 hrm hstripM hsm hξ hηm
    have condM {s t : ℝ≥0} (hst : s ≤ t) :=
      condExp_popSum_of_mean_bound hadm hx hξ hM.1 hst
    refine ⟨fun hα s t hst => ⟨(condM hst).1, (condM hst).2.2 fun z hz => hM.2
      (lampertiTotal_eq_top_of_neg_drift hηm hkm hzm hdm hDm hα) z hz (t - s)⟩,
      fun _ _ _ hst => ⟨(condM hst).1, (condM hst).2.1⟩⟩

namespace N22

/-- Finiteness of the critical moment of the clock at an independent exponential time. -/
def SpineClockMoment (c : Characteristics) (α β : ℝ) : Prop :=
  ∀ Q : Measure ZeroDriver, IsDriver c (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q →
    ∃ a : ℝ, a < 0 ∧ (∫⁻ p, p.2 ^ β ∂spineCutLaw Q α a) < ⊤

/-- The two assertions about mean equivalents in Corollary 3.5 (C3). -/
def MeanEquivalents (c : Characteristics) (ωp ωm α : ℝ) : Prop :=
  let NonLattice : ℝ → Prop := fun ω => ∀ c' : Characteristics, c'.IsShiftOf c ω →
    ∀ (Ω' : Type) [MeasurableSpace Ω'] (ν : Measure Ω') (η : Ω' → Path) (ζ' : Ω' → ℝ≥0∞),
      IsDriver c' η ζ' ν → ¬ IsLatticeProcess η ν
  (α < 0 → NonLattice ωm → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ → Tendsto
      (fun t : ℝ≥0 => (∫ w, (popSum α x (ξ w) (ζ w) ωm t).toReal ∂μ) /
        (x ^ ωp * (t : ℝ) ^ ((ωp - ωm) / α))) atTop (𝓝 C)) ∧
  (0 < α → NonLattice ωp → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ → Tendsto
      (fun t : ℝ≥0 => (∫ w, (popSum α x (ξ w) (ζ w) ωp t).toReal ∂μ) /
        (x ^ ωm * (t : ℝ) ^ (-(ωp - ωm) / α))) atTop (𝓝 C))

/-- The critical clock estimate for fractional powers suffices for both mean equivalents. -/
theorem meanEquivalents_of_fractional_spine_clock_moment
    (c : Characteristics) (ωp ωm α : ℝ) (hadm : c.IsAdmissible ωp) (hm : c.IsLowerRoot ωm ωp)
    (hMm : α < 0 → (ωp - ωm) / -α < 1 → ∀ cm, cm.IsShiftOf c ωm →
      SpineClockMoment cm α ((ωp - ωm) / -α))
    (hMp : 0 < α → (ωp - ωm) / α < 1 → ∀ cp, cp.IsShiftOf c ωp →
      SpineClockMoment cp α ((ωp - ωm) / α)) :
    MeanEquivalents c ωp ωm α := by
  unfold MeanEquivalents
  let δ := ωp - ωm
  have hδ : 0 < δ := sub_pos.mpr hm.2.1
  obtain ⟨cp, hkp, _, _, hsp, hzp, dp, hdp, _, hDp⟩ := lemma2_1_analytic c ωp hadm
  have hfinM : ∀ q ∈ Icc ωm (ωm + δ), c.kappa q ≠ ⊤ := by
    simpa [δ] using hm.2.2.2.1
  obtain ⟨cm, hkm, _, _, hsm⟩ := exists_shift_tilted c ωm hm.1 hm.2.2.1 ⟨δ, hδ, hfinM⟩
  have hzm : cm.Psi 0 = 0 := by simpa [hm.2.2.1] using hsm 0 le_rfl
  obtain ⟨Ωp, mp, νp, ηp, lp, hp'⟩ := exists_driver cp
  obtain ⟨Ωm, mm, νm, ηm, lm, hm'⟩ := exists_driver cm
  let _ : MeasurableSpace Ωp := mp
  let _ : MeasurableSpace Ωm := mm
  let Qp := νp.map fun v => (⟨N4.driverPath hp' v, hp'.zero v⟩ : ZeroDriver)
  let Qm := νm.map fun v => (⟨N4.driverPath hm' v, hm'.zero v⟩ : ZeroDriver)
  have hp := isDriver_zeroDriver_top hp' hkp
  have hηm := isDriver_zeroDriver_top hm' hkm
  let _ : IsProbabilityMeasure Qm := hηm.isProbabilityMeasure
  let _ : IsProbabilityMeasure Qp := hp.isProbabilityMeasure
  obtain ⟨dm, hdm, hDm⟩ := lower_shift_derivative hadm.2 hm hsm hηm
  obtain ⟨rp, hrp, hstripP⟩ := exists_esscher_strip hadm
  obtain ⟨a, b, hab, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hadm.2.2.1
  let r := (b - ωp) / 2
  have hr : 0 < r := by dsimp [r]; linarith [hab.2]
  have hstrip (q : ℝ) (hq : q ∈ Icc 0 r) : c.kappa (q + ωp) ≠ ⊤ := by
    apply hs
    dsimp [r] at hq
    exact ⟨by linarith [hab.1, hq.1], by linarith [hab.2, hq.2]⟩
  have hnearP (q : ℝ) (hq : q ∈ Ioo 0 r) : cp.Psi q ≠ ⊤ := by
    rw [hsp q hq.1.le]
    exact hstrip _ ⟨hq.1.le, hq.2.le⟩
  have hnearM (q : ℝ) (hq : q ∈ Ioo 0 δ) : cm.Psi q ≠ ⊤ := by
    rw [hsm q hq.1.le]
    exact hfinM _ ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hstripM (q : ℝ) (hq : q ∈ Icc 0 δ) : c.Psi (q + ωm) ≠ ⊤ :=
    (psi_ne_top_iff c (q + ωm)).mpr
      (largeMoment_ne_top_of_kappa_ne_top (hfinM _ ⟨by linarith [hq.1], by linarith [hq.2]⟩))
  constructor
  · intro hα hn
    let β := δ / -α
    have hβ : 0 < β := div_pos hδ (neg_pos.mpr hα)
    have hba : β * (-α) = δ := div_mul_cancel₀ _ (neg_ne_zero.mpr hα.ne)
    have hclock' : ∃ a : ℝ, a < 0 ∧ (∫⁻ p, p.2 ^ β ∂spineCutLaw Qm α a) < ⊤ := by
      by_cases hβ1 : β < 1
      · exact hMm hα hβ1 cm hsm Qm hηm
      refine ⟨-1, by norm_num, lintegral_spineCutLaw_clock_rpow_lt_top_of_one_le hηm
        (by norm_num) (le_of_not_gt hβ1) ?_⟩
      intro t
      simp only [← mul_assoc, hba]
      exact (lintegral_spine_critical_marginals hηm hp hsm hsp hm.2.2.1
        hadm.2.2.2.1 hm.2.1.le hr hstrip t).1
    obtain ⟨a, ha, hclock⟩ := hclock'
    have htilt := tiltedLogMultiplier_eq_upper hηm hp hsm hsp hm.2.2.1 hadm.2.2.2.1
      hm.2.1.le hr hstrip ha hba
    have hprob : IsProbabilityMeasure (tiltedLogMultiplier (spineCutLaw Qm α a) β) := by
      rw [htilt]
      exact isProbabilityMeasure_sampledIncrementLaw (-α) ha
    have hmean : Integrable id (tiltedLogMultiplier (spineCutLaw Qm α a) β) := by
      rw [htilt]
      exact integrable_sampledIncrementLaw hp hkp hzp hDp hr hnearP (-α) ha
    have hfin := lampertiTotal_lt_top_of_neg_drift hηm hkm hzm hdm hDm hα
    have hnon := hn cm hsm ZeroDriver Qm _ _ hηm
    obtain ⟨C, hC, ht⟩ := tendsto_spine_survival_of_moments hηm hnon hα.ne hβ ha hprob hmean hfin
      (fun p hp => lintegral_spineLifetimeLaw_rpow_lt_top hηm hnon hα.ne ha hprob
        hfin hclock hp.1 hp.2) hclock
    refine ⟨C, hC, fun x hx Ω _ μ ξ ζ hξ => ?_⟩
    have he : ωm + α * (-β) = ωp := by dsimp [δ] at hba; linarith
    have hb : -β = (ωp - ωm) / α := by simp [β, δ, div_neg]
    have H := tendsto_mean_ratio_of_spine_tail hm.1 hm.2.2.1 hadm.1 hδ hstripM hsm hx hξ hηm ht
    rw [he, hb] at H
    exact H
  · intro hα hn
    let β := δ / α
    have hβ : 0 < β := div_pos hδ hα
    have hba : β * (-α) = -δ := by rw [mul_neg, div_mul_cancel₀ _ hα.ne']
    have hclock' : ∃ a : ℝ, a < 0 ∧ (∫⁻ p, p.2 ^ β ∂spineCutLaw Qp α a) < ⊤ := by
      by_cases hβ1 : β < 1
      · exact hMp hα hβ1 cp hsp Qp hp
      refine ⟨-1, by norm_num, lintegral_spineCutLaw_clock_rpow_lt_top_of_one_le hp
        (by norm_num) (le_of_not_gt hβ1) ?_⟩
      intro t
      simp only [← mul_assoc, hba]
      exact (lintegral_spine_critical_marginals hηm hp hsm hsp hm.2.2.1
        hadm.2.2.2.1 hm.2.1.le hr hstrip t).2
    obtain ⟨a, ha, hclock⟩ := hclock'
    have htilt := tiltedLogMultiplier_eq_lower hηm hp hsm hsp hm.2.2.1 hadm.2.2.2.1
      hm.2.1.le hr hstrip ha hba
    have hprob : IsProbabilityMeasure (tiltedLogMultiplier (spineCutLaw Qp α a) β) := by
      rw [htilt]
      exact isProbabilityMeasure_sampledIncrementLaw (-α) ha
    have hmean : Integrable id (tiltedLogMultiplier (spineCutLaw Qp α a) β) := by
      rw [htilt]
      exact integrable_sampledIncrementLaw hηm hkm hzm hDm hδ hnearM (-α) ha
    have hfin := lampertiTotal_lt_top_of_pos_drift hp hkp hzp hdp hDp hα
    have hnon := hn cp hsp ZeroDriver Qp _ _ hp
    obtain ⟨C, hC, ht⟩ := tendsto_spine_survival_of_moments hp hnon hα.ne' hβ ha hprob hmean hfin
      (fun p hp' => lintegral_spineLifetimeLaw_rpow_lt_top hp hnon hα.ne' ha hprob
        hfin hclock hp'.1 hp'.2) hclock
    refine ⟨C, hC, fun x hx Ω _ μ ξ ζ hξ => ?_⟩
    have he : ωp + α * (-β) = ωm := by dsimp [δ] at hba; linarith
    have hb : -β = -(ωp - ωm) / α := by rw [neg_div]
    have H := tendsto_mean_ratio_of_spine_tail hadm.2.1 hadm.2.2.2.1 hadm.1 hrp hstripP hsp hx hξ hp ht
    rw [he, hb] at H
    exact H

/-- Both mean equivalents hold when the Cramér power is at least one. -/
theorem meanEquivalents_of_one_le (c : Characteristics) (ωp ωm α : ℝ)
    (hadm : c.IsAdmissible ωp) (hm : c.IsLowerRoot ωm ωp)
    (hβ : 1 ≤ (ωp - ωm) / |α|) :
    MeanEquivalents c ωp ωm α := by
  apply meanEquivalents_of_fractional_spine_clock_moment c ωp ωm α hadm hm
  · intro hα hb
    exact False.elim ((not_lt_of_ge (by simpa only [abs_of_neg hα] using hβ)) hb)
  · intro hα hb
    exact False.elim ((not_lt_of_ge (by simpa only [abs_of_pos hα] using hβ)) hb)

/-- Corollary 3.5 (C3) reduces to the critical clock estimate for Cramér powers below one. -/
theorem corollary3_5_of_fractional_spine_clock_moment
    (hmom : ∀ (c : Characteristics) (ωp ωm α : ℝ),
      c.IsAdmissible ωp → c.IsLowerRoot ωm ωp →
      (α < 0 → (ωp - ωm) / -α < 1 → ∀ cm, cm.IsShiftOf c ωm →
        SpineClockMoment cm α ((ωp - ωm) / -α)) ∧
      (0 < α → (ωp - ωm) / α < 1 → ∀ cp, cp.IsShiftOf c ωp →
        SpineClockMoment cp α ((ωp - ωm) / α))) :
    Corollary3_5 := by
  constructor
  · exact corollary3_5_martingale_clauses
  intro c ωp ωm α hadm hm
  exact meanEquivalents_of_fractional_spine_clock_moment c ωp ωm α hadm hm
    (hmom c ωp ωm α hadm hm).1 (hmom c ωp ωm α hadm hm).2

private theorem spineClockMoments_of_roots (c : Characteristics) (ωp ωm α : ℝ)
    (hadm : c.IsAdmissible ωp) (hm : c.IsLowerRoot ωm ωp) :
    (α < 0 → ∀ cm, cm.IsShiftOf c ωm → SpineClockMoment cm α ((ωp - ωm) / -α)) ∧
    (0 < α → ∀ cp, cp.IsShiftOf c ωp → SpineClockMoment cp α ((ωp - ωm) / α)) := by
  let δ := ωp - ωm
  have hδ : 0 < δ := sub_pos.mpr hm.2.1
  have hrm := hm.2.2.1
  have hrp := hadm.2.2.2.1
  have hfinM : ∀ q ∈ Icc ωm (ωm + δ), c.kappa q ≠ ⊤ := by
    simpa [δ] using hm.2.2.2.1
  have hnearM {cm : Characteristics} (hsm : cm.IsShiftOf c ωm)
      (q : ℝ) (hq : q ∈ Ioo 0 δ) : cm.Psi q ≠ ⊤ := by
    rw [hsm q hq.1.le]
    exact hfinM _ ⟨by linarith [hq.1], by linarith [hq.2]⟩
  obtain ⟨a, b, hab, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hadm.2.2.1
  let r := (b - ωp) / 2
  have hr : 0 < r := by dsimp [r]; linarith [hab.2]
  have hstrip (q : ℝ) (hq : q ∈ Icc 0 r) : c.kappa (q + ωp) ≠ ⊤ := by
    apply hs
    dsimp [r] at hq
    exact ⟨by linarith [hab.1, hq.1], by linarith [hab.2, hq.2]⟩
  have hnearP {cp : Characteristics} (hsp : cp.IsShiftOf c ωp)
      (q : ℝ) (hq : q ∈ Ioo 0 r) : cp.Psi q ≠ ⊤ := by
    rw [hsp q hq.1.le]
    exact hstrip _ ⟨hq.1.le, hq.2.le⟩
  constructor
  · intro hα cm hsm Qm hηm
    obtain ⟨cp, _, _, _, hsp, _, _⟩ := lemma2_1_analytic c ωp hadm
    obtain ⟨Ωp, mp, νp, ηp, lp, hηp⟩ := exists_driver cp
    let _ : MeasurableSpace Ωp := mp
    have hkm := killing_eq_zero_of_shift hrm hsm
    have hzm : cm.Psi 0 = 0 := by simpa [hrm] using hsm 0 le_rfl
    obtain ⟨dm, _, hDm⟩ := lower_shift_derivative hadm.2 hm hsm hηm
    let β := δ / -α
    have hβ : 0 < β := div_pos hδ (neg_pos.mpr hα)
    have hba : ((ωp - ωm) / -α) * (-α) = ωp - ωm :=
      div_mul_cancel₀ _ (neg_ne_zero.mpr hα.ne)
    refine exists_spineCutLaw_clock_rpow_lt_top hηm hkm hzm hDm hδ (hnearM hsm) hβ ?_
    intro t
    simp only [← mul_assoc, hba]
    exact (lintegral_spine_critical_marginals hηm hηp hsm hsp hrm hrp hm.2.1.le hr hstrip t).1
  · intro hα cp hsp Qp hηp
    obtain ⟨cm, _, _, _, hsm⟩ := exists_shift_tilted c ωm hm.1 hrm ⟨δ, hδ, hfinM⟩
    obtain ⟨Ωm, mm, νm, ηm, lm, hηm⟩ := exists_driver cm
    let _ : MeasurableSpace Ωm := mm
    have hkp := killing_eq_zero_of_shift hrp hsp
    have hzp : cp.Psi 0 = 0 := by simpa [hrp] using hsp 0 le_rfl
    obtain ⟨dp, _, hder⟩ := hadm.2.2.2.2
    have hder' : HasDerivAt c.kappaReal dp (0 + ωp) := by simpa using hder
    have hDp : HasDerivWithinAt (fun q => (cp.Psi q).toReal) dp (Ici 0) 0 :=
      (hder'.comp_add_const 0 ωp).hasDerivWithinAt.congr
        (fun q hq => congrArg EReal.toReal (hsp q hq)) (congrArg EReal.toReal (hsp 0 le_rfl))
    let β := δ / α
    have hβ : 0 < β := div_pos hδ hα
    have hba : ((ωp - ωm) / α) * (-α) = -(ωp - ωm) := by
      rw [mul_neg, div_mul_cancel₀ _ hα.ne']
    refine exists_spineCutLaw_clock_rpow_lt_top hηp hkp hzp hDp hr (hnearP hsp) hβ ?_
    intro t
    simp only [← mul_assoc, hba]
    exact (lintegral_spine_critical_marginals hηm hηp hsm hsp hrm hrp hm.2.1.le hr hstrip t).2

end N22

/-- **Corollary 3.5** (C3). -/
theorem corollary3_5_proof : Corollary3_5 := by
  apply N22.corollary3_5_of_fractional_spine_clock_moment
  intro c ωp ωm α hadm hm
  obtain ⟨hM, hP⟩ := N22.spineClockMoments_of_roots c ωp ωm α hadm hm
  exact ⟨fun hα _ => hM hα, fun hα _ => hP hα⟩

end GrowthFragmentationMartingales
