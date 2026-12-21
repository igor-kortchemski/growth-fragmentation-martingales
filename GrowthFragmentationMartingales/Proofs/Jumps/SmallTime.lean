/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Jumps.IncrementLaw
public import BGW.Probability.Levy.FellerCore

/-!
# Small-time recovery of the Lévy measure

Rescale by a positive radius whose two boundary points have zero Lévy mass, to meet
the unit-cutoff convention in the pinned Feller core.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal ZeroAtInfty
open BGW.Probability.Levy

namespace GrowthFragmentationMartingales.N4

/-- A Lévy measure is σ-finite since its integrable truncation is positive off zero. -/
theorem sigmaFinite_levyMeasure (c : Characteristics) : SigmaFinite c.levy := by
  obtain ⟨S, hS, hzero, hfinite⟩ :=
    (N1.integrable_min_sq c).aefinStronglyMeasurable.exists_set_sigmaFinite
  have hn : ∀ᵐ y ∂c.levy, y ≠ 0 := by
    simpa [ae_iff] using c.levy_zero
  have hSae : ∀ᵐ y ∂c.levy, y ∈ S := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hS.compl] at hzero
    filter_upwards [hzero, hn] with y hy hy0
    by_contra h
    exact (lt_min zero_lt_one (sq_pos_of_ne_zero hy0)).ne' (hy h)
  rwa [Measure.restrict_eq_self_of_ae_mem hSae] at hfinite

/-- A symmetric truncation above one can be chosen with both endpoints null. -/
theorem exists_null_cutoff (c : Characteristics) :
    ∃ R : ℝ, 1 < R ∧ c.levy {-R} = 0 ∧ c.levy {R} = 0 := by
  let := sigmaFinite_levyMeasure c
  have hcount := Measure.countable_meas_level_set_pos (μ := c.levy)
    (g := fun y : ℝ => |y|) (by fun_prop)
  have hnull := hcount.measure_zero (volume : Measure ℝ)
  have hvol : (volume : Measure ℝ) (Ioo 1 2) ≠ 0 := by
    rw [Real.volume_Ioo]
    norm_num
  have hn : ¬ Ioo (1 : ℝ) 2 ⊆ {t | 0 < c.levy {y : ℝ | |y| = t}} :=
    fun h => hvol (measure_mono_null h hnull)
  obtain ⟨R, hR, hR'⟩ := not_subset.mp hn
  have hmass : c.levy {y : ℝ | |y| = R} = 0 := not_lt.mp hR' |> nonpos_iff_eq_zero.mp
  have hpos : 0 ≤ R := zero_le_one.trans hR.1.le
  exact ⟨R, hR.1, measure_mono_null (singleton_subset_iff.mpr (by simp [abs_of_nonneg hpos])) hmass,
    measure_mono_null (singleton_subset_iff.mpr
      (show R ∈ {y : ℝ | |y| = R} from abs_of_nonneg hpos)) hmass⟩

private noncomputable def truncationCorrection (R : ℝ) (y : ℝ) : ℝ :=
  N1.compensation y + (Icc (-R) R).indicator id y

private theorem integrable_truncationCorrection (c : Characteristics) {R : ℝ} (hR : 1 ≤ R) :
    Integrable (truncationCorrection R) c.levy := by
  refine ((N1.integrable_min_sq c).const_mul (1 + Real.exp 1 + R)).mono'
    (N1.measurable_compensation.add (measurable_id.indicator measurableSet_Icc)).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs]
  by_cases hy : |y| ≤ 1
  · have hsmall : y ∈ Icc (-R) R := abs_le.mp (hy.trans hR)
    have hsq : y ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg y) hy 2
    rw [truncationCorrection, N1.compensation,
      indicator_of_mem (show y ∈ Iic (1 : ℝ) from (le_abs_self y).trans hy) _,
      indicator_of_mem hsmall _, min_eq_right hsq]
    change |1 - Real.exp y + y| ≤ _
    rw [show 1 - Real.exp y + y = -(Real.exp y - 1 - y) by ring, abs_neg]
    have hTaylor : |Real.exp y - 1 - y| ≤ y ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using Real.norm_exp_sub_one_sub_id_le hy
    exact hTaylor.trans
      (le_mul_of_one_le_left (sq_nonneg y) (by linarith [Real.exp_pos 1]))
  · have hsq : 1 ≤ y ^ 2 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ zero_le_one (le_of_not_ge hy) 2
    have htr : |(Icc (-R) R).indicator id y| ≤ R := by
      by_cases hyR : y ∈ Icc (-R) R
      · rw [indicator_of_mem hyR]
        exact abs_le.mpr hyR
      · rw [indicator_of_notMem hyR, abs_zero]
        linarith
    simp only [min_eq_left hsq, mul_one]
    exact (abs_add_le ..).trans (add_le_add (N1.abs_compensation_le y) htr)

private noncomputable def scaledTriple (c : Characteristics) (R : ℝ≥0) : RealLevyTriple :=
  ⟨(c.drift + ∫ y, truncationCorrection R y ∂c.levy) / R,
    NNReal.sqrt c.sigmaSq / R, c.levy.map (fun y => y / (R : ℝ))⟩

private theorem valid_scaledTriple (c : Characteristics) {R : ℝ≥0} (hR : 1 ≤ (R : ℝ))
    (hneg : c.levy {-(R : ℝ)} = 0) (hpos : c.levy {(R : ℝ)} = 0) :
    IsValidRealLevyTriple (scaledTriple c R) := by
  have hR₀ : 0 < (R : ℝ) := zero_lt_one.trans_le hR
  have hmap (z : ℝ) : (scaledTriple c R).Pi {z} = c.levy {z * (R : ℝ)} := by
    rw [scaledTriple, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    congr 1
    ext y
    simpa only [mem_preimage, mem_singleton_iff] using div_eq_iff hR₀.ne'
  refine ⟨by simpa [hmap] using c.levy_zero, by simpa [hmap] using hneg,
    by simpa [hmap] using hpos, ?_⟩
  let f (z : ℝ) := min 1 (z ^ 2)
  have hf : Continuous f := by unfold f; fun_prop
  change Integrable f (c.levy.map (fun y => y / (R : ℝ)))
  rw [integrable_map_measure hf.aestronglyMeasurable (by fun_prop)]
  refine (N1.integrable_min_sq c).mono' (hf.comp (continuous_id.div_const _)).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  change ‖min 1 ((y / (R : ℝ)) ^ 2)‖ ≤ min 1 (y ^ 2)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact min_le_min_left 1 (by
    rw [div_pow]
    exact div_le_self (sq_nonneg _) (one_le_pow₀ hR))

private theorem levyExponent_scaledTriple (c : Characteristics) {R : ℝ≥0}
    (hR : 1 ≤ (R : ℝ)) (u : ℝ) :
    levyExponent (scaledTriple c R) u = N1.exponent c (((u / (R : ℝ) : ℝ) : ℂ) * Complex.I) := by
  have hR₀ : 0 < (R : ℝ) := zero_lt_one.trans_le hR
  let z : ℂ := ((u / (R : ℝ) : ℝ) : ℂ) * Complex.I
  have hz : z.re = 0 := by simp [z, Complex.mul_re]
  have htail : Integrable (N1.tailTerm z.re) c.levy := by simp [hz, N1.tailTerm]
  have hjump : Integrable (N1.jumpTerm z) c.levy :=
    N1.integrable_jumpTerm c (by rw [hz]) htail
  have hcor : Integrable (fun y => z * (truncationCorrection R y : ℂ)) c.levy :=
    (integrable_truncationCorrection c hR).ofReal.const_mul z
  let g (y : ℝ) := Complex.exp (Complex.I * u * y) - 1 -
    (Icc (-1 : ℝ) 1).indicator (fun w : ℝ => Complex.I * u * w) y
  have hg : Measurable g := by
    unfold g
    exact (by fun_prop : Measurable (fun y : ℝ => Complex.exp (Complex.I * u * y) - 1)).sub
      ((by fun_prop : Measurable (fun w : ℝ => Complex.I * u * w)).indicator measurableSet_Icc)
  have heq (y : ℝ) : g (y / (R : ℝ)) = N1.jumpTerm z y - z * (truncationCorrection R y : ℂ) := by
    have hmem : y / (R : ℝ) ∈ Icc (-1 : ℝ) 1 ↔ y ∈ Icc (-(R : ℝ)) (R : ℝ) := by
      simp only [mem_Icc, le_div_iff₀ hR₀, div_le_iff₀ hR₀, neg_mul, one_mul]
    have hmul : Complex.I * (u : ℂ) * ((y / (R : ℝ) : ℝ) : ℂ) = z * y := by
      simp only [z, Complex.ofReal_div]
      ring
    simp only [g, hmul, N1.jumpTerm, truncationCorrection, Complex.ofReal_add]
    by_cases h : y ∈ Icc (-(R : ℝ)) (R : ℝ)
    · rw [indicator_of_mem (hmem.mpr h), indicator_of_mem h]
      rw [hmul]
      change _ = _ - z * ((N1.compensation y : ℂ) + y)
      ring
    · rw [indicator_of_notMem (mt hmem.mp h), indicator_of_notMem h]
      push_cast
      ring
  change -((1 / 2 : ℂ) * (↑(NNReal.sqrt c.sigmaSq / R : ℝ≥0) : ℝ) ^ 2 * (u : ℂ) ^ 2) +
    Complex.I * (((c.drift + ∫ y, truncationCorrection R y ∂c.levy) / R : ℝ) : ℂ) * u +
    ∫ y, g y ∂c.levy.map (fun y => y / (R : ℝ)) = N1.exponent c z
  rw [integral_map (by fun_prop) hg.aestronglyMeasurable]
  simp_rw [heq]
  rw [integral_sub hjump hcor, integral_const_mul, integral_complex_ofReal, N1.exponent]
  have hs : ((Real.sqrt c.sigmaSq : ℝ) : ℂ) ^ 2 = (c.sigmaSq : ℂ) := by
    exact_mod_cast Real.sq_sqrt c.sigmaSq.coe_nonneg
  push_cast
  rw [div_pow, hs]
  simp only [z, Complex.ofReal_div]
  rw [mul_pow, div_pow, Complex.I_sq]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Path}
  {ζ : Ω → ℝ≥0∞} {c : Characteristics}

/-- At small times smooth compactly supported tests vanishing near zero recover the Lévy measure. -/
theorem tendsto_smallTime_integral (hξ : IsDriver c ξ ζ μ) (f : C₀(ℝ, ℝ))
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f : ℝ → ℝ)) (hc : HasCompactSupport (f : ℝ → ℝ))
    (hz : (f : ℝ → ℝ) =ᶠ[𝓝 0] 0) :
    Tendsto (fun h : ℝ => h⁻¹ * ∫ ω, f (ξ ω h.toNNReal) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ y, f y ∂c.levy)) := by
  let := hξ.isProbabilityMeasure
  obtain ⟨r, hr, hneg, hpos⟩ := exists_null_cutoff c
  let R : ℝ≥0 := ⟨r, zero_le_one.trans hr.le⟩
  have hR : 1 ≤ (R : ℝ) := hr.le
  have hR₀ : 0 < (R : ℝ) := zero_lt_one.trans_le hR
  let data := scaledTriple c R
  have hdata : IsValidRealLevyTriple data := valid_scaledTriple c hR hneg hpos
  obtain ⟨ν, hsg, hν⟩ := exists_levy_convolution_semigroup data hdata
  obtain ⟨S, A, _, _, _, hS, hcore, hA, _⟩ := exists_levyFellerCore data hdata ν hsg hν
  let fR (y : ℝ) := f ((R : ℝ) * y)
  have hcont : Continuous fR := (map_continuous f).comp (continuous_const.mul continuous_id)
  have hcomp : HasCompactSupport fR := by
    let e : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ (R : ℝ) hR₀.ne'
    change HasCompactSupport (f ∘ e)
    exact hc.comp_homeomorph e
  let F : C₀(ℝ, ℝ) := ⟨⟨fR, hcont⟩, hcomp.is_zero_at_infty⟩
  have hdiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F : ℝ → ℝ) :=
    hs.comp ((contDiff_const).mul contDiff_id)
  have hf := mem_levyCore_of_mem_levyTestSet F ⟨hdiff, hcomp⟩
  have hFz : (F : ℝ → ℝ) =ᶠ[𝓝 0] 0 := by
    have ht : Tendsto (fun x : ℝ => (R : ℝ) * x) (𝓝 0) (𝓝 0) := by
      simpa only [id_eq, mul_zero] using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (R : ℝ)
    exact ht.eventually hz
  have hF0 : F 0 = 0 := hFz.self_of_nhds
  have hderiv : deriv (F : ℝ → ℝ) =ᶠ[𝓝 0] 0 := by simpa using hFz.deriv
  have hderiv0 : deriv (F : ℝ → ℝ) 0 = 0 := hderiv.self_of_nhds
  have hderiv2 : deriv (deriv (F : ℝ → ℝ)) 0 = 0 := by simpa using hderiv.deriv_eq
  have hcancel (y : ℝ) : F (y / (R : ℝ)) = f y := by
    change f ((R : ℝ) * (y / (R : ℝ))) = f y
    congr 1
    field_simp
  have hA0 : A F 0 = ∫ y, f y ∂c.levy := by
    rw [hA F hf]
    have hi (y : ℝ) : (Icc (-1 : ℝ) 1).indicator (fun z : ℝ => 0 * z) y = 0 := by
      by_cases hy : y ∈ Icc (-1 : ℝ) 1 <;> simp [hy]
    simp only [levyGenerator, hF0, hderiv0, hderiv2, mul_zero, zero_add, sub_zero, hi]
    change (∫ y, F y ∂c.levy.map (fun y => y / (R : ℝ))) = _
    rw [integral_map (by fun_prop) (map_continuous F).aestronglyMeasurable]
    simp_rw [hcancel]
  have hev : Continuous (fun g : C₀(ℝ, ℝ) => g 0) :=
    (BoundedContinuousFunction.lipschitz_eval_const 0).continuous.comp
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous
  have hd := hev.continuousAt.tendsto.comp (hcore.semigroup_derivative F hf)
  rw [hA0] at hd
  refine hd.congr' (Eventually.of_forall fun h => ?_)
  let X (ω : Ω) := ξ ω h.toNNReal / (R : ℝ)
  have hm : Measurable X := (hξ.measurable _).div_const _
  have : IsProbabilityMeasure (μ.map X) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hmap : μ.map X = (ν h.toNNReal : Measure ℝ) := by
    apply Measure.ext_of_charFun
    funext u
    have hzero : (fun ω => ξ ω h.toNNReal - ξ ω 0) =ᵐ[μ] fun ω => ξ ω h.toNNReal :=
      ae_of_all _ fun ω => by simp [hξ.zero]
    have hchar := charFun_map_increment hξ (s := 0) (t := h.toNNReal) zero_le (u / (R : ℝ))
    rw [Measure.map_congr hzero, NNReal.coe_zero, sub_zero] at hchar
    change charFun (μ.map (fun ω => ξ ω h.toNNReal / (R : ℝ))) u = _
    simp_rw [div_eq_inv_mul]
    rw [charFun_map_mul_comp (hξ.measurable _).aemeasurable, ← div_eq_inv_mul, hchar,
      hν, levyExponent_scaledTriple c hR]
  change h⁻¹ * (S.op h.toNNReal F 0 - F 0) = _
  rw [hF0, sub_zero, hS, ← hmap]
  simp only [zero_add]
  rw [integral_map hm.aemeasurable (map_continuous F).aestronglyMeasurable]
  simp_rw [X, hcancel]

end GrowthFragmentationMartingales.N4
