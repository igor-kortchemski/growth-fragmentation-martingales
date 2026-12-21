/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Defs.CellSystem
public import GrowthFragmentationMartingales.Proofs.Driver.Semigroup
public import PlanarMapsGrowthFragmentations.Limit.XiTransform

/-!
# Increment laws from the real Laplace transform

The weak-limit and tilting argument from the driver semigroup gives the same time law
both its characteristic function and its real transform. The strip argument then
identifies the laws of driver increments from the available exponential moments.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal MeasureTheory

namespace GrowthFragmentationMartingales.N4

open N1

private theorem integrable_tailTerm_zero (c : Characteristics) : Integrable (tailTerm 0) c.levy := by
  simp [tailTerm]

private theorem continuousAt_charLimit (c : Characteristics) (t : ℝ≥0) :
    ContinuousAt (fun u : ℝ => Complex.exp ((t : ℝ) * exponent c ((u : ℂ) * Complex.I))) 0 := by
  have h := continuousAt_exponent_line c (q := 0) le_rfl (integrable_tailTerm_zero c)
  exact Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul (by simpa using h))

private theorem exists_timeLaw (c : Characteristics) (t : ℝ≥0) :
    ∃ ν : ProbabilityMeasure ℝ,
      (∀ u : ℝ, charFun (ν : Measure ℝ) u = Complex.exp
        ((t : ℝ) * exponent c ((u : ℂ) * Complex.I))) ∧
      Tendsto (approximation c t) atTop (𝓝 ν) := by
  apply exists_weakLimit_of_charFun (continuousAt_charLimit c t)
  intro u
  simp_rw [← complexMGF_id_mul_I]
  exact tendsto_complexMGF_approximation c (by simp) (by simpa using integrable_tailTerm_zero c) t

private theorem moment_of_timeLaw (c : Characteristics) (t : ℝ≥0) {ν : ProbabilityMeasure ℝ}
    (hν : Tendsto (approximation c t) atTop (𝓝 ν)) {q : ℝ} (hq : 0 ≤ q) (hfin : c.Psi q ≠ ⊤) :
    mgf id (ν : Measure ℝ) q = Real.exp ((t : ℝ) * ((c.Psi q).toReal + c.killing)) := by
  have ht := integrable_tailTerm c hq hfin
  let m := Real.exp ((t : ℝ) * ((c.Psi q).toReal + c.killing))
  have hm : 0 < m := Real.exp_pos _
  let P := approximation c t
  have hint (n : ℕ) : Integrable (fun x : ℝ => Real.exp (q * x)) (P n : Measure ℝ) :=
    integrable_exp_approximation c hq ht t n
  let Q (n : ℕ) : ProbabilityMeasure ℝ :=
    ⟨(P n : Measure ℝ).tilted (fun x => q * x), isProbabilityMeasure_tilted (hint n)⟩
  have hcast : Tendsto (fun n => (mgf id (P n : Measure ℝ) q : ℂ)) atTop (𝓝 (m : ℂ)) := by
    have h := tendsto_complexMGF_approximation c (z := (q : ℂ)) (by simpa) (by simpa using ht) t
    rw [exponent_real c hq hfin] at h
    simpa only [P, m, complexMGF_ofReal, Complex.ofReal_exp, Complex.ofReal_mul] using h
  have hmom : Tendsto (fun n => mgf id (P n : Measure ℝ) q) atTop (𝓝 m) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      Complex.continuous_re.continuousAt.tendsto.comp hcast
  let a (u : ℝ) := Complex.exp ((t : ℝ) * exponent c ((q : ℂ) + (u : ℂ) * Complex.I)) /
    (m : ℂ)
  have ha : ContinuousAt a 0 :=
    (Complex.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (continuousAt_exponent_line c hq ht))).div_const _
  have hQt (u : ℝ) : Tendsto (fun n => charFun (Q n : Measure ℝ) u) atTop (𝓝 (a u)) := by
    change Tendsto (fun n => charFun ((P n : Measure ℝ).tilted (fun x => q * x)) u)
      atTop (𝓝 (a u))
    simp_rw [charFun_tilted]
    exact (tendsto_complexMGF_approximation c (by simpa) (by simpa using ht) t).div hcast
      (Complex.ofReal_ne_zero.mpr hm.ne')
  obtain ⟨Q₀, _, hQ₀⟩ := exists_weakLimit_of_charFun ha hQt
  exact mgf_of_tendsto_tilted q m hm hν hQ₀ (fun _ => rfl) hmom hint

/-- The positive tail moment supplies an interval of finite Laplace exponents. -/
theorem exists_Psi_ne_top (c : Characteristics) :
    ∃ r > (0 : ℝ), ∀ q ∈ Icc 0 r, c.Psi q ≠ ⊤ := by
  obtain ⟨r, hr, hm⟩ := c.exists_exp_moment
  refine ⟨r, hr, fun q hq => ?_⟩
  have hlt : (∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (Real.exp (q * y) - 1) ∂c.levy) < ∞ :=
    (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun y hy =>
      ENNReal.ofReal_le_ofReal ((sub_le_self _ zero_le_one).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hq.2 (zero_le_one.trans hy.le)))))).trans_lt hm
  unfold Characteristics.Psi
  exact EReal.add_ne_top (EReal.coe_ne_top _) (EReal.coe_ennreal_eq_top_iff.not.mpr hlt.ne)

private theorem continuousOn_complexMGF_strip {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    {r : ℝ} (hi : Integrable (fun ω => Real.exp (r * X ω)) μ) :
    ContinuousOn (complexMGF X μ) (Complex.re ⁻¹' Icc 0 r) := by
  intro z _
  apply tendsto_integral_filter_of_dominated_convergence
    (bound := fun ω => 1 + Real.exp (r * X ω))
  · exact Eventually.of_forall fun _ => by fun_prop
  · filter_upwards [self_mem_nhdsWithin] with w hw
    refine ae_of_all _ fun ω => ?_
    rw [Complex.norm_exp, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    by_cases hω : 0 ≤ X ω
    · linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hw.2 hω)]
    · linarith [Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hw.1 (le_of_not_ge hω)),
        Real.exp_pos (r * X ω)]
  · exact (integrable_const 1).add hi
  · exact ae_of_all _ fun ω =>
      (Complex.continuous_exp.comp (continuous_id.mul continuous_const)).continuousWithinAt

/-- Agreement of the real transforms on a positive strip determines the characteristic functions. -/
theorem complexMGF_eq_imaginary_of_mgf {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hX : Measurable X) (hY : Measurable Y) {r : ℝ} (hr : 0 < r)
    (h : EqOn (mgf X μ) (mgf Y ν) (Icc 0 r))
    (hpos : ∀ q ∈ Icc 0 r, 0 < mgf X μ q) (u : ℝ) :
    complexMGF X μ ((u : ℂ) * Complex.I) = complexMGF Y ν ((u : ℂ) * Complex.I) := by
  have hx (q : ℝ) (hq : q ∈ Icc 0 r) : q ∈ integrableExpSet X μ :=
    mgf_pos_iff.mp (hpos q hq)
  have hy (q : ℝ) (hq : q ∈ Icc 0 r) : q ∈ integrableExpSet Y ν :=
    mgf_pos_iff.mp (h hq ▸ hpos q hq)
  have hsubX : Ioo 0 r ⊆ interior (integrableExpSet X μ) := interior_maximal
    (fun _ hq => hx _ (Ioo_subset_Icc_self hq)) isOpen_Ioo
  have hsubY : Ioo 0 r ⊆ interior (integrableExpSet Y ν) := interior_maximal
    (fun _ hq => hy _ (Ioo_subset_Icc_self hq)) isOpen_Ioo
  have hopen : EqOn (complexMGF X μ) (complexMGF Y ν) (Complex.re ⁻¹' Ioo 0 r) := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      (analyticOnNhd_complexMGF.mono fun _ hz => hsubX hz)
      (analyticOnNhd_complexMGF.mono fun _ hz => hsubY hz)
      ((convex_Ioo (0 : ℝ) r).linear_preimage Complex.reLm).isPreconnected
      (z₀ := ((r / 2 : ℝ) : ℂ)) (by simpa using show r / 2 ∈ Ioo (0 : ℝ) r from ⟨by linarith, by linarith⟩) ?_
    have hreal : ∃ᶠ q : ℝ in 𝓝[≠] (r / 2), complexMGF X μ q = complexMGF Y ν q := by
      have hI : Ioo (0 : ℝ) r ∈ 𝓝 (r / 2) := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
      have hI' : Ioo (0 : ℝ) r ∈ 𝓝[≠] (r / 2) := nhdsWithin_le_nhds hI
      exact (Eventually.frequently hI').mono fun q hq => by
        rw [complexMGF_ofReal, complexMGF_ofReal, h (Ioo_subset_Icc_self hq)]
    rw [frequently_iff_seq_forall] at hreal ⊢
    obtain ⟨qs, hqs, hqs'⟩ := hreal
    refine ⟨fun n => (qs n : ℂ), ?_, hqs'⟩
    rw [tendsto_nhdsWithin_iff] at hqs ⊢
    exact ⟨by simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hqs.1,
      by simpa only [mem_compl_iff, mem_singleton_iff, ← Complex.ofReal_div,
        Complex.ofReal_ofNat, Complex.ofReal_inj] using hqs.2⟩
  have hclosed := hopen.of_subset_closure
    (continuousOn_complexMGF_strip hX (hx r ⟨hr.le, le_rfl⟩))
    (continuousOn_complexMGF_strip hY (hy r ⟨hr.le, le_rfl⟩))
    (preimage_mono Ioo_subset_Icc_self)
    (by rw [Complex.closure_preimage_re, closure_Ioo hr.ne])
  exact hclosed (show (((u : ℂ) * Complex.I).re) ∈ Icc (0 : ℝ) r by
    simp [Complex.mul_re, hr.le])

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Path}
  {ζ : Ω → ℝ≥0∞} {c : Characteristics}

/-- The characteristic function of a driver increment is its Lévy–Khintchine transform. -/
theorem charFun_map_increment (hξ : IsDriver c ξ ζ μ) {s t : ℝ≥0} (hst : s ≤ t) (u : ℝ) :
    charFun (μ.map (fun ω => ξ ω t - ξ ω s)) u =
      Complex.exp (((t : ℝ) - s : ℝ) * exponent c ((u : ℂ) * Complex.I)) := by
  let := hξ.isProbabilityMeasure
  obtain ⟨P, hP, hPt⟩ := exists_timeLaw c (t - s)
  obtain ⟨r, hr, hfin⟩ := exists_Psi_ne_top c
  have hm : Measurable (fun ω => ξ ω t - ξ ω s) := (hξ.measurable t).sub (hξ.measurable s)
  rw [← complexMGF_mul_I hm.aemeasurable, ← NNReal.coe_sub hst, ← hP u, ← complexMGF_id_mul_I]
  apply complexMGF_eq_imaginary_of_mgf hm measurable_id hr
  · intro q hq
    rw [hξ.laplace s t hst q hq.1 (hfin q hq), moment_of_timeLaw c (t - s) hPt hq.1
      (hfin q hq), NNReal.coe_sub hst]
  · intro q hq
    rw [hξ.laplace s t hst q hq.1 (hfin q hq)]
    exact Real.exp_pos _

/-- The law of a driver increment over `(s,t]` is the marginal at `t - s`. -/
theorem map_increment_eq_marginal (hξ : IsDriver c ξ ζ μ) {s t : ℝ≥0} (hst : s ≤ t) :
    μ.map (fun ω => ξ ω t - ξ ω s) = μ.map (fun ω => ξ ω (t - s)) := by
  let := hξ.isProbabilityMeasure
  have : IsProbabilityMeasure (μ.map (fun ω => ξ ω t - ξ ω s)) :=
    Measure.isProbabilityMeasure_map_iff ((hξ.measurable t).sub (hξ.measurable s)).aemeasurable |>.2 inferInstance
  have : IsProbabilityMeasure (μ.map (fun ω => ξ ω (t - s))) :=
    Measure.isProbabilityMeasure_map_iff (hξ.measurable _).aemeasurable |>.2 inferInstance
  have hzero : (fun ω => ξ ω (t - s) - ξ ω 0) =ᵐ[μ] fun ω => ξ ω (t - s) :=
    ae_of_all _ fun ω => by simp [hξ.zero]
  have hchar (u : ℝ) := charFun_map_increment hξ (s := 0) (t := t - s) zero_le u
  apply Measure.ext_of_charFun
  funext u
  rw [Measure.map_congr hzero, NNReal.coe_zero, sub_zero, NNReal.coe_sub hst] at hchar
  rw [charFun_map_increment hξ hst, hchar]

end GrowthFragmentationMartingales.N4
