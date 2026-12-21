/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.ReflectionCutData

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
open BGW.Skorokhod BGW.Probability

namespace GrowthFragmentationMartingales.C67

open N5 N13

/-- The expected retained mother's weight is the homogeneous moment of the
residual driver times the survival probability of the independent clock. -/
theorem lintegral_reflectionAtom_eq {r : ℝ} (hr : 0 < r) (M : ProbabilityMeasure ℝ)
    {Q : Measure ZeroDriver} {b : Characteristics}
    (hQ : IsDriver b (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    {q : ℝ} (hq : 0 ≤ q) (hfin : b.Psi q ≠ ⊤) (t : ℝ≥0) :
    (∫⁻ p, reflectionAtom q t (cutHistory r p) ∂Q.prod (markedSwitchLaw M)) =
      ENNReal.ofReal (Real.exp ((t : ℝ) * ((b.Psi q).toReal + b.killing - r))) := by
  let := hQ.isProbabilityMeasure
  let P := Q.prod (markedSwitchLaw M)
  let S := switchTimeLaw (-r)
  let : IsProbabilityMeasure S := isProbabilityMeasure_switchTimeLaw (neg_lt_zero.mpr hr)
  let B (f : ZeroDriver) := ENNReal.ofReal (Real.exp (q * f.1.1 t))
  have hB : Measurable B :=
    (((DLoc.measurable_eval t).comp measurable_subtype_coe).const_mul q).exp.ennreal_ofReal
  let R (p : ℝ≥0 × DLoc × ℝ × SpinePoint) : ReflectionHistory := (p.1, p.2.1, p.2.2.1)
  have hR : Measurable R := measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)
  have he := lintegral_spine_first_restart hr M hQ ((measurable_reflectionAtom q t).comp hR)
  change (∫⁻ p, reflectionAtom q t (cutHistory r p) ∂P) =
    ∫⁻ s, ∫⁻ f, ∫⁻ y, ∫⁻ _ : SpinePoint, reflectionAtom q t (s, driverPrefix s f.1, y)
      ∂P ∂(M : Measure ℝ) ∂Q ∂S at he
  simp only [lintegral_const, measure_univ, mul_one] at he
  have ha (s : ℝ≥0) (f : ZeroDriver) (y : ℝ) :
      reflectionAtom q t (s, driverPrefix s f.1, y) = (Ioi t).indicator (fun _ => B f) s := by
    by_cases hs : t < s
    · rw [indicator_of_mem (show s ∈ Ioi t from hs)]
      change (if t < s then reflectionPower q (cellProcess 0 1 (driverPrefix s f.1).1 ⊤ t) else 0) = _
      rw [ite_eq_left hs, homogeneous_cellProcess (driverPrefix s f.1).2 zero_lt_one,
        driverPrefix.eq_def, BGW.StableTrees.stopLoc.eq_def, one_mul]
      change reflectionPower q (Real.exp (f.1.1 (min t s))) = B f
      rw [min_eq_left hs.le, reflectionPower, ite_eq_left (Real.exp_pos _), ← Real.exp_mul, mul_comm]
    · rw [indicator_of_notMem (show s ∉ Ioi t from hs)]
      exact ite_eq_right hs
  simp_rw [ha, lintegral_const, measure_univ, mul_one] at he
  rw [he]
  have hswap : Measurable (fun p : ℝ≥0 × ZeroDriver => (Ioi t).indicator (fun _ => B p.2) p.1) := by
    change Measurable (fun p : ℝ≥0 × ZeroDriver => if p.1 ∈ Ioi t then B p.2 else 0)
    exact (hB.comp measurable_snd).ite (measurable_fst measurableSet_Ioi) measurable_const
  rw [lintegral_lintegral_swap hswap.aemeasurable]
  simp_rw [lintegral_indicator_const measurableSet_Ioi]
  have hS : S (Ioi t) = ENNReal.ofReal (Real.exp (-(t : ℝ) * r)) := by
    simpa only [mul_neg, neg_mul] using switchTimeLaw_Ioi (neg_lt_zero.mpr hr) t
  rw [lintegral_mul_const _ hB, hS]
  have hmgf := hQ.laplace 0 t zero_le q hq hfin
  simp only [hQ.zero, sub_zero, NNReal.coe_zero] at hmgf
  have hI : Integrable (fun f : ZeroDriver => Real.exp (q * f.1.1 t)) Q :=
    mgf_pos_iff.mp (hmgf ▸ Real.exp_pos _)
  have hEQ : (∫⁻ f, B f ∂Q) =
      ENNReal.ofReal (Real.exp ((t : ℝ) * ((b.Psi q).toReal + b.killing))) :=
    (ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm.trans
      (congrArg ENNReal.ofReal hmgf)
  rw [hEQ, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

/-- The mass reserved for the unmarked mother has a uniform positive lower
bound over any fixed finite horizon. -/
theorem reflectionAtom_uniform_pos {r : ℝ} (hr : 0 < r) (M : ProbabilityMeasure ℝ)
    {Q : Measure ZeroDriver} {b : Characteristics}
    (hQ : IsDriver b (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    {q : ℝ} (hq : 0 ≤ q) (hfin : b.Psi q ≠ ⊤) (T : ℝ≥0) :
    ∃ δ > 0, ∀ t ≤ T,
      δ ≤ ∫⁻ p, reflectionAtom q t (cutHistory r p) ∂Q.prod (markedSwitchLaw M) := by
  let a := (b.Psi q).toReal + b.killing - r
  let δ := ENNReal.ofReal (Real.exp (-(T : ℝ) * |a|))
  refine ⟨δ, ENNReal.ofReal_pos.mpr (Real.exp_pos _), fun t ht => ?_⟩
  rw [lintegral_reflectionAtom_eq hr M hQ hq hfin]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  calc
    -(T : ℝ) * |a| ≤ -(t : ℝ) * |a| :=
      mul_le_mul_of_nonneg_right (neg_le_neg (NNReal.coe_le_coe.mpr ht)) (abs_nonneg _)
    _ = (t : ℝ) * -|a| := by ring
    _ ≤ (t : ℝ) * a := mul_le_mul_of_nonneg_left (neg_abs_le _) t.coe_nonneg

end GrowthFragmentationMartingales.C67
