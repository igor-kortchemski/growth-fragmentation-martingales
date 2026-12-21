/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Jumps.IncrementLaw
public import GrowthFragmentationMartingales.Proofs.T33.EsscherCharacteristics
public import Mathlib.Probability.Independence.Integration

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N13

open N2Shift

/-- The probability density for an increment of length `d` under the Esscher change of law. -/
@[expose] noncomputable def esscherDensity (w p d z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (w * z - d * p))

theorem measurable_esscherDensity (w p d : ℝ) : Measurable (esscherDensity w p d) := by
  unfold esscherDensity
  fun_prop

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} {c : Characteristics}
  {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} {η : Ω' → Path} {ζ' : Ω' → ℝ≥0∞}

/-- Exponential tilting of one mother increment gives the law of the corresponding Esscher
increment. Agreement of Laplace transforms on the finite strip suffices. -/
theorem map_increment_esscher {w r : ℝ} (hw : 0 < w) (hfin : c.kappa w ≠ ⊤)
    (hr : 0 < r) (hstrip : ∀ q ∈ Icc 0 r, c.Psi (q + w) ≠ ⊤)
    (hξ : IsDriver c ξ ζ μ) {hexp}
    (hη : IsDriver (esscherCharacteristics c w hw hfin hexp) η ζ' ν)
    {s t : ℝ≥0} (hst : s ≤ t) :
    (μ.withDensity (fun v =>
      esscherDensity w ((c.Psi w).toReal + c.killing) (t - s : ℝ) (ξ v t - ξ v s))).map
      (fun v => ξ v t - ξ v s) =
      ν.map (fun v => η v t - η v s) := by
  let X (v : Ω) := ξ v t - ξ v s
  let Y (v : Ω') := η v t - η v s
  let p := (c.Psi w).toReal + c.killing
  let d := (t - s : ℝ)
  let D := fun v => esscherDensity w p d (X v)
  let P := μ.withDensity D
  have hX : Measurable X := (hξ.measurable t).sub (hξ.measurable s)
  have hY : Measurable Y := (hη.measurable t).sub (hη.measurable s)
  have hD : Measurable D := (measurable_esscherDensity w p d).comp hX
  have hp (q : ℝ) (hq : q ∈ Icc 0 r) :
      mgf X P q = Real.exp (d * ((c.Psi (q + w)).toReal - (c.Psi w).toReal)) := by
    change (∫ v, Real.exp (q * X v) ∂(μ.withDensity D)) = _
    rw [integral_withDensity_eq_integral_toReal_smul hD
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have he (v : Ω) : (D v).toReal • Real.exp (q * X v) =
        Real.exp (-(d * p)) * Real.exp ((q + w) * X v) := by
      dsimp only [D, esscherDensity, smul_eq_mul]
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    simp_rw [he, integral_const_mul]
    change Real.exp (-(d * p)) * mgf X μ (q + w) = _
    rw [hξ.laplace s t hst (q + w) (add_nonneg hq.1 hw.le) (hstrip q hq),
      ← Real.exp_add]
    congr 1
    dsimp only [d, p]
    ring
  have hP : IsProbabilityMeasure P := by
    have h := hp 0 ⟨le_rfl, hr.le⟩
    simp only [zero_add, sub_self, mul_zero, Real.exp_zero, mgf_zero', measureReal_def] at h
    have hfinP : P univ ≠ ⊤ := by
      intro ht
      simp [ht] at h
    exact ⟨by rw [← ENNReal.ofReal_toReal hfinP, h, ENNReal.ofReal_one]⟩
  let := hη.isProbabilityMeasure
  change P.map X = ν.map Y
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 hP
  have : IsProbabilityMeasure (ν.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 hη.isProbabilityMeasure
  apply Measure.ext_of_charFun
  funext u
  rw [← complexMGF_mul_I hX.aemeasurable, ← complexMGF_mul_I hY.aemeasurable]
  apply N4.complexMGF_eq_imaginary_of_mgf hX hY hr
  · intro q hq
    obtain ⟨ha, he⟩ := esscherCharacteristics_psi hw hfin hexp hq.1 (hstrip q hq)
    rw [hp q hq, hη.laplace s t hst q hq.1 ha, he]
    have hk : (esscherCharacteristics c w hw hfin hexp).killing = 0 := rfl
    simp [d, hk]
  · intro q hq
    rw [hp q hq]
    exact Real.exp_pos _

/-- On a deterministic partition, the endpoint tilt changes each independent increment
to its Esscher law. -/
theorem map_partition_esscher {w r : ℝ} (hw : 0 < w) (hfin : c.kappa w ≠ ⊤)
    (hr : 0 < r) (hstrip : ∀ q ∈ Icc 0 r, c.Psi (q + w) ≠ ⊤)
    (hξ : IsDriver c ξ ζ μ) {hexp}
    (hη : IsDriver (esscherCharacteristics c w hw hfin hexp) η ζ' ν)
    {k : ℕ} (a : Fin (k + 1) → ℝ≥0) (ha : Monotone a) (ha0 : a 0 = 0) :
    (μ.withDensity (fun v => esscherDensity w ((c.Psi w).toReal + c.killing)
      (a (Fin.last k) : ℝ) (ξ v (a (Fin.last k))))).map
      (fun v (i : Fin k) => ξ v (a i.succ) - ξ v (a i.castSucc)) =
    ν.map (fun v (i : Fin k) => η v (a i.succ) - η v (a i.castSucc)) := by
  classical
  let p := (c.Psi w).toReal + c.killing
  let X (i : Fin k) (v : Ω) := ξ v (a i.succ) - ξ v (a i.castSucc)
  let Y (i : Fin k) (v : Ω') := η v (a i.succ) - η v (a i.castSucc)
  let d (i : Fin k) := ((a i.succ : ℝ) - a i.castSucc)
  let D (i : Fin k) (v : Ω) := esscherDensity w p (d i) (X i v)
  let W (v : Ω) := esscherDensity w p (a (Fin.last k)) (ξ v (a (Fin.last k)))
  have hX (i : Fin k) : Measurable (X i) := (hξ.measurable _).sub (hξ.measurable _)
  have hY (i : Fin k) : Measurable (Y i) := (hη.measurable _).sub (hη.measurable _)
  have hD (i : Fin k) : Measurable (D i) := (measurable_esscherDensity _ _ _).comp (hX i)

  have hfactor (v : Ω) : W v = ∏ i, D i v := by
    have telescoping (g : Fin (k + 1) → ℝ) :
        (∑ i : Fin k, (g i.succ - g i.castSucc)) = g (Fin.last k) - g 0 := by
      let f (n : ℕ) := g ⟨min n k, Nat.lt_succ_of_le (min_le_right n k)⟩
      calc
        _ = ∑ i : Fin k, (f (i.val + 1) - f i.val) := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [f, min_eq_left (Nat.succ_le_of_lt i.isLt), min_eq_left i.isLt.le]
          rfl
        _ = g (Fin.last k) - g 0 := by
          rw [Fin.sum_univ_eq_sum_range (fun i => f (i + 1) - f i), Finset.sum_range_sub]
          simp [f, Fin.last]
    have hsumX : (∑ i, X i v) = ξ v (a (Fin.last k)) := by
      simpa only [X, ha0, hξ.zero, sub_zero] using telescoping (fun j => ξ v (a j))
    have hsumd : (∑ i, d i) = (a (Fin.last k) : ℝ) := by
      simpa only [d, ha0, NNReal.coe_zero, sub_zero] using telescoping (fun j => (a j : ℝ))
    unfold W D esscherDensity
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsumX, hsumd]
  have hi := hξ.indep k a ha
  have hj := hη.indep k a ha
  let := hη.isProbabilityMeasure
  have (i : Fin k) : IsProbabilityMeasure (ν.map (Y i)) :=
    (Measure.isProbabilityMeasure_map_iff (hY i).aemeasurable).2 hη.isProbabilityMeasure
  change (μ.withDensity W).map (fun v i => X i v) = ν.map (fun v i => Y i v)
  rw [hj.map_fun_eq_pi_map (fun i => (hY i).aemeasurable)]
  symm
  apply Measure.pi_eq
  intro B hB
  have hm : Measurable (fun v i => X i v) := Measurable.of_eval hX
  have hmB : MeasurableSet ((fun v i => X i v) ⁻¹' (univ.pi B)) :=
    hm (MeasurableSet.univ_pi hB)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hB), withDensity_apply W hmB,
    ← lintegral_indicator hmB]
  let J (i : Fin k) (v : Ω) := ((X i) ⁻¹' B i).indicator (D i) v
  have hJ (i : Fin k) : Measurable (J i) := (hD i).indicator (hX i (hB i))
  have hind : iIndepFun J μ := by
    refine hi.comp (fun i z => (B i).indicator (esscherDensity w p (d i)) z) ?_
    exact fun i => (measurable_esscherDensity _ _ _).indicator (hB i)
  have he (v : Ω) : (((fun v i => X i v) ⁻¹' univ.pi B).indicator W) v =
      ∏ i, J i v := by
    simp only [J, indicator, mem_preimage, mem_univ_pi, Fintype.prod_ite_zero, hfactor]
    by_cases hv : ∀ i, X i v ∈ B i <;> simp [hv]
  simp_rw [he, lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ J hind hJ]
  apply Finset.prod_congr rfl
  intro i _
  rw [show (∫⁻ v, J i v ∂μ) = (μ.withDensity (D i)).map (X i) (B i) from by
    rw [Measure.map_apply (hX i) (hB i), withDensity_apply (D i) (hX i (hB i)),
      lintegral_indicator (hX i (hB i))]]
  exact congrArg (fun m => m (B i))
    (map_increment_esscher hw hfin hr hstrip hξ hη (ha (Fin.castSucc_le_succ i)))


end GrowthFragmentationMartingales.N13
