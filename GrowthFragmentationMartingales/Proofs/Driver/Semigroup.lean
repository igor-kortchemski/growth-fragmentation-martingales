/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Driver.Approximation
public import GrowthFragmentationMartingales.Proofs.Driver.WeakMoments

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal MeasureTheory

namespace GrowthFragmentationMartingales.N1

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

/-- The probability convolution semigroup for the unkilled driver, with the exact real
exponential transform wherever the paper's exponent is finite. -/
theorem exists_semigroup (c : Characteristics) :
    ∃ ν : ℝ≥0 → ProbabilityMeasure ℝ,
      (ν 0 : Measure ℝ) = Measure.dirac 0 ∧
      (∀ s t, (ν (s + t) : Measure ℝ) =
        ((ν s : Measure ℝ).prod (ν t : Measure ℝ)).map (fun p => p.1 + p.2)) ∧
      Continuous ν ∧
      (∀ t q, 0 ≤ q → c.Psi q ≠ ⊤ →
        mgf id (ν t : Measure ℝ) q = Real.exp ((t : ℝ) * ((c.Psi q).toReal + c.killing))) := by
  choose ν hν using exists_timeLaw c
  have hchar (t : ℝ≥0) (u : ℝ) : charFun (ν t : Measure ℝ) u = Complex.exp
      ((t : ℝ) * exponent c ((u : ℂ) * Complex.I)) := (hν t).1 u
  refine ⟨ν, ?_, ?_, ?_, fun t _ hq hfin => moment_of_timeLaw c t (hν t).2 hq hfin⟩
  · apply Measure.ext_of_charFun
    funext u
    rw [hchar, charFun_dirac]
    simp
  · intro s t
    change (ν (s + t) : Measure ℝ) = (ν s : Measure ℝ) ∗ (ν t : Measure ℝ)
    apply Measure.ext_of_charFun
    funext u
    rw [charFun_conv, hchar, hchar, hchar, ← Complex.exp_add]
    simp only [NNReal.coe_add, Complex.ofReal_add, add_mul]
  · apply continuous_iff_seqContinuous.mpr
    intro x seq hseq
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
    intro u
    simp only [Function.comp_apply, hchar]
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp NNReal.continuous_coe).mul
        continuous_const)).continuousAt.tendsto.comp hseq

end GrowthFragmentationMartingales.N1
