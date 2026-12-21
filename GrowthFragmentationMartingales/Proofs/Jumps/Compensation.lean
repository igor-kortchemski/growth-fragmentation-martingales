/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Jumps.Mean
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import PlanarMapsGrowthFragmentations.Limit.JumpsMeasureExt

/-!
# Compensation for time-position-mark tests

Following the pinned measure-extension proof, compare the expected jump measure
and the compensator on compact time windows. The mark cutoffs exhaust both sides
of the punctured real line.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction ZeroAtInfty
open BGW.Skorokhod BGW.Probability
open PlanarMapsGrowthFragmentations.Xi (jumpMeasure jumpTimes signedJump measurable_jumpMeasure
  lintegral_jumpMeasure exists_measurable_cadlag_version withDensity_eq_of_smooth_product_tests)

namespace GrowthFragmentationMartingales.N4

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} {c : Characteristics}

private theorem integrable_mark_test {g : ℝ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgz : g =ᶠ[𝓝 0] 0) : Integrable g c.levy := by
  let G : C₀(ℝ, ℝ) := ⟨⟨g, hg⟩, hgc.is_zero_at_infty⟩
  obtain ⟨ε, hε, hsmall⟩ := Metric.eventually_nhds_iff.mp hgz
  let δ := min 1 (ε ^ 2)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  refine ((N1.integrable_min_sq c).const_mul (‖G.toBCF‖ / δ)).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  by_cases hz : |z| < ε
  · rw [show g z = 0 from hsmall (by simpa [Real.dist_eq] using hz), norm_zero]
    positivity
  · have hεz : ε ^ 2 ≤ z ^ 2 := by
      rw [← sq_abs z]
      exact pow_le_pow_left₀ hε.le (le_of_not_gt hz) 2
    exact (G.toBCF.norm_coe_le_norm z).trans (by
      have hh := mul_le_mul_of_nonneg_left (min_le_min_left 1 hεz)
        (div_nonneg (norm_nonneg G.toBCF) hδ.le)
      rwa [div_mul_cancel₀ _ hδ.ne'] at hh)

private abbrev Mark := (ℝ≥0 × ℝ) × ℝ

private noncomputable def windowMeasure (T : ℝ≥0) (f : DLoc) : Measure Mark :=
  Measure.sum fun s : {s : ℝ≥0 | s ∈ Ioc 0 T ∧ signedJump f.1 s ≠ 0} =>
    Measure.dirac ((s.1, Function.leftLim f.1 s.1), signedJump f.1 s.1)

private theorem measurable_windowMeasure (T : ℝ≥0) : Measurable (windowMeasure T) := by
  have hl := BGW.StableTrees.measurable_leftLim_of_cadlag DLoc.measurable_eval₂ fun f => f.2
  have hj : Measurable (fun p : DLoc × ℝ≥0 => signedJump p.1.1 p.2) :=
    DLoc.measurable_eval₂.sub hl
  apply BGW.StableTrees.measurable_sum_dirac_at_jumps
    (P := fun p => p.2 ∈ Ioc 0 T ∧ signedJump p.1.1 p.2 ≠ 0)
    (F := fun p => ((p.2, Function.leftLim p.1.1 p.2), signedJump p.1.1 p.2))
  · exact (measurable_snd measurableSet_Ioc).inter (measurableSet_eq_fun hj measurable_const).compl
  · exact (measurable_snd.prodMk hl).prodMk hj
  · exact fun _ _ hs => ⟨hs.1.1, sub_ne_zero.mp hs.2⟩

private theorem lintegral_windowMeasure (T : ℝ≥0) (f : DLoc) {H : Mark → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ p, H p ∂windowMeasure T f =
      ∑' s : {s : ℝ≥0 | s ∈ Ioc 0 T ∧ signedJump f.1 s ≠ 0},
        H ((s.1, Function.leftLim f.1 s.1), signedJump f.1 s.1) := by
  rw [windowMeasure, lintegral_sum_measure]
  exact tsum_congr fun _ => lintegral_dirac' _ hH

private theorem lintegral_windowMeasure_of_zero (T : ℝ≥0) (f : DLoc)
    {H : Mark → ℝ≥0∞} (hH : Measurable H) (hHz : ∀ p : ℝ≥0 × ℝ, H (p, 0) = 0) :
    ∫⁻ p, H p ∂windowMeasure T f =
      ∑' s : Ioc 0 T, H ((s.1, Function.leftLim f.1 s.1), signedJump f.1 s.1) := by
  rw [lintegral_windowMeasure T f hH]
  let S : Set (Ioc 0 T) := {s | signedJump f.1 s.1 ≠ 0}
  let e : {s : ℝ≥0 | s ∈ Ioc 0 T ∧ signedJump f.1 s ≠ 0} ≃ S :=
    { toFun := fun s => ⟨⟨s.1, s.2.1⟩, s.2.2⟩
      invFun := fun s => ⟨s.1.1, s.1.2, s.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.symm.tsum_eq]
  change (∑' s : S, H ((s.1.1, Function.leftLim f.1 s.1.1), signedJump f.1 s.1.1)) = _
  rw [tsum_subtype S (fun s : Ioc 0 T =>
    H ((s.1, Function.leftLim f.1 s.1), signedJump f.1 s.1))]
  apply tsum_congr
  intro s
  by_cases hs : s ∈ S
  · exact indicator_of_mem hs _
  · have hz : signedJump f.1 s.1 = 0 := not_not.mp hs
    rw [indicator_of_notMem hs, hz, hHz]

private def outerBump (n : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨n + 1, n + 2, by positivity, by linarith⟩

private noncomputable def innerBump (n : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨(n + 1 : ℝ)⁻¹, 2 * (n + 1 : ℝ)⁻¹, by positivity, by
    have := inv_pos.mpr (show 0 < (n : ℝ) + 1 by positivity)
    linarith⟩

private noncomputable def markCutoff (n : ℕ) (z : ℝ) : ℝ :=
  outerBump n z * (1 - innerBump n z)

private theorem markCutoff_contDiff (n : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (markCutoff n) :=
  (outerBump n).contDiff.mul (contDiff_const.sub (innerBump n).contDiff)

private theorem markCutoff_hasCompactSupport (n : ℕ) : HasCompactSupport (markCutoff n) :=
  (outerBump n).hasCompactSupport.mul_right

private theorem markCutoff_nonneg (n : ℕ) (z : ℝ) : 0 ≤ markCutoff n z :=
  mul_nonneg (outerBump n).nonneg (sub_nonneg.mpr (innerBump n).le_one)

private theorem markCutoff_le_one (n : ℕ) (z : ℝ) : markCutoff n z ≤ 1 :=
  (mul_le_mul_of_nonneg_left (sub_le_self 1 (innerBump n).nonneg) (outerBump n).nonneg).trans
    (by simpa using (outerBump n).le_one (x := z))

private theorem markCutoff_zero (n : ℕ) : markCutoff n =ᶠ[𝓝 0] 0 := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (innerBump n).rIn_pos] with z hz
  simp [markCutoff, (innerBump n).one_of_mem_closedBall (Metric.ball_subset_closedBall hz)]

private theorem eventually_markCutoff_one {z : ℝ} (hz : z ≠ 0) :
    ∀ᶠ n in atTop, markCutoff n z = 1 := by
  have hinner : Tendsto (fun n => (innerBump n).rOut) atTop (𝓝 0) := by
    simpa [innerBump, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  obtain ⟨N, hN⟩ := exists_nat_ge (dist z 0)
  filter_upwards [hinner.eventually_lt tendsto_const_nhds (dist_pos.mpr hz), eventually_ge_atTop N] with n hn hNn
  have hout : dist z 0 ≤ (outerBump n).rIn := by
    exact hN.trans ((Nat.cast_le.mpr hNn).trans (by simp [outerBump]))
  rw [markCutoff, (outerBump n).one_of_mem_closedBall (Metric.mem_closedBall.mpr hout),
    (innerBump n).zero_of_le_dist hn.le, sub_zero, mul_one]

private theorem eq_of_markCutoffs {M N : Measure Mark}
    (hM : ∀ᵐ p ∂M, p.2 ≠ 0) (hN : ∀ᵐ p ∂N, p.2 ≠ 0)
    (he : ∀ n, M.withDensity (fun p => ENNReal.ofReal (markCutoff n p.2)) =
      N.withDensity (fun p => ENNReal.ofReal (markCutoff n p.2))) : M = N := by
  apply M.ext_of_lintegral N
  intro H hH
  let G (n : ℕ) (p : Mark) := ENNReal.ofReal (markCutoff n p.2) * H p
  have hG (n : ℕ) : Measurable (G n) :=
    (((markCutoff_contDiff n).continuous.measurable.comp measurable_snd).ennreal_ofReal).mul hH
  have hle (n : ℕ) (p : Mark) : G n p ≤ H p := by
    calc
      G n p ≤ 1 * H p := mul_le_mul' (ENNReal.ofReal_le_one.mpr (markCutoff_le_one n p.2)) le_rfl
      _ = _ := one_mul _
  have heq (n : ℕ) : (∫⁻ p, G n p ∂M) = ∫⁻ p, G n p ∂N := by
    have hm : Measurable (fun p : Mark => ENNReal.ofReal (markCutoff n p.2)) :=
      ((markCutoff_contDiff n).continuous.measurable.comp measurable_snd).ennreal_ofReal
    change (∫⁻ p, ((fun p : Mark => ENNReal.ofReal (markCutoff n p.2)) * H) p ∂M) = _
    rw [← lintegral_withDensity_eq_lintegral_mul _ hm hH]
    change _ = ∫⁻ p, ((fun p : Mark => ENNReal.ofReal (markCutoff n p.2)) * H) p ∂N
    rw [← lintegral_withDensity_eq_lintegral_mul _ hm hH, he n]
  have hlim (p : Mark) (hp : p.2 ≠ 0) :
      liminf (fun n => G n p) atTop = H p := by
    have h : (fun n => G n p) =ᶠ[atTop] fun _ => H p :=
      (eventually_markCutoff_one hp).mono fun n hn => by simp [G, hn]
    rw [liminf_congr h, liminf_const]
  apply le_antisymm
  · rw [lintegral_congr_ae (hM.mono fun p hp => (hlim p hp).symm)]
    refine (lintegral_liminf_le hG).trans ?_
    simp_rw [heq]
    exact liminf_le_liminf (Eventually.of_forall fun n => lintegral_mono (hle n)) |>.trans_eq
      (liminf_const _)
  · rw [lintegral_congr_ae (hN.mono fun p hp => (hlim p hp).symm)]
    refine (lintegral_liminf_le hG).trans ?_
    simp_rw [← heq]
    exact liminf_le_liminf (Eventually.of_forall fun n => lintegral_mono (hle n)) |>.trans_eq
      (liminf_const _)

private theorem compensation_window_aux (hξ : IsDriver c ξ ζ μ) {T : ℝ≥0} (hT : 0 < T)
    (Z : Ω → DLoc) (hZ : Measurable Z) (hZv : (fun ω => (Z ω).1) =ᵐ[μ] ξ)
    {H : Mark → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ ω, ∫⁻ p, H p ∂windowMeasure T (Z ω) ∂μ) =
      ∫⁻ s in Ioc 0 T, ∫⁻ ω, ∫⁻ z, H ((s, ξ ω s), z) ∂c.levy ∂μ ∂lebNN := by
  let := hξ.isProbabilityMeasure
  let := sigmaFinite_levyMeasure c
  let m := lebNN.restrict (Ioc 0 T)
  let eval (p : ℝ≥0 × Ω) := (p.1, (Z p.2).1 p.1)
  have heval : Measurable eval := measurable_fst.prodMk
    (DLoc.measurable_eval₂.comp ((hZ.comp measurable_snd).prodMk measurable_fst))
  let R := (m.prod μ).map eval
  let N := R.prod c.levy
  let M := μ.bind (fun ω => windowMeasure T (Z ω))
  have hM : Measurable (fun ω => windowMeasure T (Z ω)) :=
    (measurable_windowMeasure T).comp hZ
  have hML {J : Mark → ℝ≥0∞} (hJ : Measurable J) :
      ∫⁻ p, J p ∂M = ∫⁻ ω, ∫⁻ p, J p ∂windowMeasure T (Z ω) ∂μ :=
    Measure.lintegral_bind hM.aemeasurable hJ.aemeasurable
  have hNL {J : Mark → ℝ≥0∞} (hJ : Measurable J) :
      ∫⁻ p, J p ∂N =
        ∫⁻ s, ∫⁻ ω, ∫⁻ z, J ((s, ξ ω s), z) ∂c.levy ∂μ ∂m := by
    have hJ' : Measurable (fun q : ℝ≥0 × ℝ => ∫⁻ z, J (q, z) ∂c.levy) :=
      hJ.lintegral_prod_right'
    rw [show N = R.prod c.levy from rfl, lintegral_prod _ hJ.aemeasurable,
      show R = (m.prod μ).map eval from rfl, lintegral_map hJ' heval]
    rw [lintegral_prod (fun p : ℝ≥0 × Ω => ∫⁻ z, J (eval p, z) ∂c.levy)
      (hJ'.comp heval).aemeasurable]
    apply lintegral_congr
    intro s
    exact lintegral_congr_ae (hZv.mono fun ω hw => by simp [eval, show (Z ω).1 = ξ ω from hw])
  have hsuppM : ∀ᵐ p ∂M, p.2 ≠ 0 := by
    rw [ae_iff]
    have hm : MeasurableSet {p : Mark | ¬ p.2 ≠ 0} :=
      (measurableSet_eq_fun measurable_snd measurable_const).compl.compl
    rw [Measure.bind_apply hm hM.aemeasurable]
    apply lintegral_eq_zero_of_ae_eq_zero
    apply ae_of_all
    intro ω
    change windowMeasure T (Z ω) {p : Mark | ¬ p.2 ≠ 0} = 0
    rw [windowMeasure, Measure.sum_apply _ hm]
    apply ENNReal.tsum_eq_zero.mpr
    intro s
    rw [Measure.dirac_apply' _ hm]
    exact indicator_of_notMem (not_not_intro s.2.2) _
  have hsuppN : ∀ᵐ p ∂N, p.2 ≠ 0 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_snd measurable_const).compl).mpr
      (ae_of_all _ fun _ => by simpa [ae_iff] using c.levy_zero)
  have htest (F : ℝ≥0 × ℝ →ᵇ ℝ≥0) (g : ℝ → ℝ)
      (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hgc : HasCompactSupport g)
      (hgz : g =ᶠ[𝓝 0] 0) (hgn : ∀ z, 0 ≤ g z) :
      (∫⁻ p : Mark, (F p.1 : ℝ≥0∞) * ENNReal.ofReal (g p.2) ∂M) =
        ∫⁻ p : Mark, (F p.1 : ℝ≥0∞) * ENNReal.ofReal (g p.2) ∂N := by
    let J (p : Mark) := (F p.1 : ℝ≥0∞) * ENNReal.ofReal (g p.2)
    have hJ : Measurable J := (F.continuous.measurable.comp measurable_fst).coe_nnreal_ennreal.mul
      (hg.continuous.measurable.comp measurable_snd).ennreal_ofReal
    have hJz (p : ℝ≥0 × ℝ) : J (p, 0) = 0 := by
      have hz : g 0 = 0 := hgz.self_of_nhds
      simp [J, hz]
    let FR := F.comp ((↑) : ℝ≥0 → ℝ) NNReal.isometry_coe.lipschitzWith
    let G : C₀(ℝ, ℝ) := ⟨⟨g, hg.continuous⟩, hgc.is_zero_at_infty⟩
    have hcoin (p : ℝ≥0 × ℝ) (z : ℝ) :
        J (p, z) = ENNReal.ofReal (FR p * G z) := by
      change (F p : ℝ≥0∞) * ENNReal.ofReal (g z) = ENNReal.ofReal ((F p : ℝ) * g z)
      calc
        _ = ENNReal.ofReal ((F p : ℝ≥0) : ℝ) * ENNReal.ofReal (g z) := by
          rw [ENNReal.ofReal_coe_nnreal]
        _ = _ := (ENNReal.ofReal_mul (p := ((F p : ℝ≥0) : ℝ)) (q := g z) (F p).2).symm
    have hleft : (∫⁻ p, J p ∂M) =
        ENNReal.ofReal ((∫ s, ∫ ω, FR (s, ξ ω s) ∂μ ∂m) * ∫ z, g z ∂c.levy) := by
      rw [hML hJ]
      simp_rw [lintegral_windowMeasure_of_zero T _ hJ hJz, hcoin]
      refine (lintegral_congr_ae (hZv.mono fun ω hw => ?_)).trans
        (lintegral_jumpWeighted hξ hT FR G (fun q => (F q).2) hgn hg hgc hgz)
      change (Z ω).1 = ξ ω at hw
      rw [hw]
    rw [hleft, hNL hJ]
    have hme (s : ℝ≥0) : Measurable (fun ω => FR (s, ξ ω s)) :=
      FR.continuous.measurable.comp (measurable_const.prodMk (hξ.measurable s))
    have hie (s : ℝ≥0) : Integrable (fun ω => FR (s, ξ ω s)) μ :=
      (integrable_const ‖FR‖).mono' (hme s).aestronglyMeasurable
        (ae_of_all _ fun ω => FR.norm_coe_le_norm _)
    have htime : IsFiniteMeasure m := by
      refine ⟨?_⟩
      change lebNN.restrict (Ioc 0 T) univ < ∞
      rw [Measure.restrict_apply_univ, lebNN_Ioc]
      exact ENNReal.coe_lt_top
    have hq : Integrable (fun s => ∫ ω, FR (s, ξ ω s) ∂μ) m := by
      refine (integrable_const ‖FR‖).mono' ?_ (ae_of_all _ fun s => ?_)
      · exact (continuous_integral_value hξ FR).aestronglyMeasurable
      · simpa using norm_integral_le_of_norm_le_const (μ := μ)
          (ae_of_all _ fun ω => FR.norm_coe_le_norm (s, ξ ω s))
    have hqn : 0 ≤ᵐ[m] (fun s => ∫ ω, FR (s, ξ ω s) ∂μ) :=
      ae_of_all _ fun _ => integral_nonneg fun ω => (F (_, ξ ω _)).2
    rw [ENNReal.ofReal_mul (integral_nonneg_of_ae hqn),
      ofReal_integral_eq_lintegral_ofReal hq hqn, ofReal_integral_eq_lintegral_ofReal
        (integrable_mark_test hg.continuous hgc hgz) (ae_of_all _ hgn)]
    have hfac (s : ℝ≥0) :
        (∫⁻ ω, ∫⁻ z, J ((s, ξ ω s), z) ∂c.levy ∂μ) =
          ENNReal.ofReal (∫ ω, FR (s, ξ ω s) ∂μ) * ∫⁻ z, ENNReal.ofReal (g z) ∂c.levy := by
      simp_rw [J, lintegral_const_mul _ (hg.continuous.measurable.ennreal_ofReal)]
      have hm : Measurable (fun ω => (F (s, ξ ω s) : ℝ≥0∞)) :=
        (F.continuous.measurable.comp
          (measurable_const.prodMk (hξ.measurable s))).coe_nnreal_ennreal
      rw [lintegral_mul_const _ hm, ofReal_integral_eq_lintegral_ofReal (hie s)
        (ae_of_all _ fun ω => (F (s, ξ ω s)).2)]
      simp [FR]
    simp_rw [hfac]
    rw [lintegral_mul_const _ ((continuous_integral_value hξ FR).measurable.ennreal_ofReal)]
  have he : M = N := by
    apply eq_of_markCutoffs hsuppM hsuppN
    intro n
    apply withDensity_eq_of_smooth_product_tests (markCutoff_contDiff n)
      (markCutoff_hasCompactSupport n) (markCutoff_zero n) (markCutoff_nonneg n)
    · have h := htest 1 (markCutoff n) (markCutoff_contDiff n)
        (markCutoff_hasCompactSupport n) (markCutoff_zero n) (markCutoff_nonneg n)
      have h' : (∫⁻ p : Mark, ENNReal.ofReal (markCutoff n p.2) ∂M) =
          ∫⁻ p : Mark, ENNReal.ofReal (markCutoff n p.2) ∂N := by simpa using h
      rw [h']
      rw [hNL (J := fun p => ENNReal.ofReal (markCutoff n p.2))
        (((markCutoff_contDiff n).continuous.measurable.comp measurable_snd).ennreal_ofReal)]
      have hm : IsFiniteMeasure m := ⟨by
        change lebNN.restrict (Ioc 0 T) univ < ∞
        rw [Measure.restrict_apply_univ, lebNN_Ioc]
        exact ENNReal.coe_lt_top⟩
      simp only [lintegral_const, measure_univ, mul_one]
      apply ENNReal.mul_ne_top _ (measure_ne_top _ _)
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrable_mark_test (markCutoff_contDiff n).continuous (markCutoff_hasCompactSupport n)
          (markCutoff_zero n)) (ae_of_all _ (markCutoff_nonneg n))]
      exact ENNReal.ofReal_ne_top
    · exact htest
  rw [← hML hH, he, hNL hH]

private theorem lintegral_windowMeasure_eq_restrict (T : ℝ≥0) (f : DLoc)
    {H : ℝ≥0 × ℝ × ℝ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ p, H (p.1.1, p.1.2, p.2) ∂windowMeasure T f) =
      ∫⁻ p in {p : ℝ≥0 × ℝ × ℝ | p.1 ≤ T}, H p ∂jumpMeasure f := by
  let J : Set (ℝ≥0 × ℝ × ℝ) := {p | p.1 ≤ T}
  have hJ : MeasurableSet J := measurableSet_le measurable_fst measurable_const
  have hh : Measurable (fun p : Mark => H (p.1.1, p.1.2, p.2)) :=
    hH.comp (MeasurableEquiv.prodAssoc : Mark ≃ᵐ (ℝ≥0 × ℝ × ℝ)).measurable
  rw [← lintegral_indicator hJ, lintegral_jumpMeasure _ (hH.indicator hJ),
    lintegral_windowMeasure T f hh]
  let S : Set (jumpTimes f.1) := {s | s.1 ≤ T}
  let e : {s : ℝ≥0 | s ∈ Ioc 0 T ∧ signedJump f.1 s ≠ 0} ≃ S :=
    { toFun := fun s => ⟨⟨s.1, s.2.1.1, s.2.2⟩, s.2.1.2⟩
      invFun := fun s => ⟨s.1.1, ⟨s.1.2.1, s.2⟩, s.1.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.symm.tsum_eq]
  change (∑' s : S, H (s.1.1, Function.leftLim f.1 s.1.1, signedJump f.1 s.1.1)) = _
  rw [tsum_subtype S (fun s : jumpTimes f.1 =>
    H (s.1, Function.leftLim f.1 s.1, signedJump f.1 s.1))]
  rfl

/-- Compensation formula for every nonnegative measurable test of jump time, left value
and signed jump. The jump sum is integrated via its almost everywhere measurable version. -/
theorem compensation (hξ : IsDriver c ξ ζ μ) {H : ℝ≥0 × ℝ × ℝ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ ω, ∑' s : jumpTimes (ξ ω),
        H (s.1, Function.leftLim (ξ ω) s.1, signedJump (ξ ω) s.1) ∂μ) =
      ∫⁻ s in Ioi (0 : ℝ≥0), ∫⁻ ω, ∫⁻ z, H (s, ξ ω s, z) ∂c.levy ∂μ ∂lebNN := by
  obtain ⟨Z, hZ, hv⟩ := exists_measurable_cadlag_version hξ.measurable (ae_of_all _ hξ.cadlag)
  have hleft : (∫⁻ ω, ∑' s : jumpTimes (ξ ω),
      H (s.1, Function.leftLim (ξ ω) s.1, signedJump (ξ ω) s.1) ∂μ) =
      ∫⁻ ω, ∫⁻ p, H p ∂jumpMeasure (Z ω) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hv] with ω hw
    rw [lintegral_jumpMeasure _ hH]
    exact congrArg (fun f : ℝ≥0 → ℝ => ∑' s : jumpTimes f,
      H (s.1, Function.leftLim f s.1, signedJump f s.1)) hw.symm
  let T (n : ℕ) : ℝ≥0 := n + 1
  let I (n : ℕ) : Set ℝ≥0 := Ioc 0 (T n)
  let A (n : ℕ) : Set (ℝ≥0 × ℝ × ℝ) := {p | p.1 ≤ T n}
  have hT : Monotone T := by intro n m hnm; dsimp [T]; gcongr
  have hI : Monotone I := fun _ _ hnm => Ioc_subset_Ioc_right (hT hnm)
  have hA : Monotone A := fun _ _ hnm _ hp => hp.trans (hT hnm)
  have hIu : (⋃ n, I n) = Ioi 0 := by
    refine (iUnion_subset fun _ => Ioc_subset_Ioi_self).antisymm ?_
    intro s hs
    obtain ⟨n, hn⟩ := exists_nat_ge s
    exact mem_iUnion.mpr ⟨n, hs, hn.trans le_self_add⟩
  have hAu : (⋃ n, A n) = univ := by
    apply eq_univ_of_forall
    intro p
    obtain ⟨n, hn⟩ := exists_nat_ge p.1
    exact mem_iUnion.mpr ⟨n, hn.trans le_self_add⟩
  have hme (n : ℕ) : Measurable (fun ω => ∫⁻ p in A n, H p ∂jumpMeasure (Z ω)) := by
    have hm : MeasurableSet (A n) := measurableSet_le measurable_fst measurable_const
    simp_rw [← lintegral_indicator hm]
    exact (Measure.measurable_lintegral (hH.indicator hm)).comp (measurable_jumpMeasure.comp hZ)
  rw [hleft]
  have hl (ω : Ω) : (∫⁻ p, H p ∂jumpMeasure (Z ω)) =
      ⨆ n, ∫⁻ p in A n, H p ∂jumpMeasure (Z ω) := by
    calc
      (∫⁻ p, H p ∂jumpMeasure (Z ω)) = ∫⁻ p in ⋃ n, A n, H p ∂jumpMeasure (Z ω) := by
        rw [hAu, Measure.restrict_univ]
      _ = _ := setLIntegral_iUnion_of_directed H hA.directed_le
  simp_rw [hl]
  rw [lintegral_iSup hme (fun _ _ hnm _ => lintegral_mono_set (hA hnm))]
  rw [← hIu, setLIntegral_iUnion_of_directed _ hI.directed_le]
  congr 1
  funext n
  change (∫⁻ ω, ∫⁻ p in {p : ℝ≥0 × ℝ × ℝ | p.1 ≤ T n}, H p ∂jumpMeasure (Z ω) ∂μ) = _
  simp_rw [← lintegral_windowMeasure_eq_restrict (T n) _ hH]
  exact compensation_window_aux hξ (by dsimp [T]; positivity) Z hZ hv
    (H := fun p => H (p.1.1, p.1.2, p.2))
    (hH.comp (MeasurableEquiv.prodAssoc : Mark ≃ᵐ (ℝ≥0 × ℝ × ℝ)).measurable)

end GrowthFragmentationMartingales.N4
