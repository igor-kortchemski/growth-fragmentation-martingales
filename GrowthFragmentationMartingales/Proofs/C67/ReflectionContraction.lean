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

namespace GrowthFragmentationMartingales.C67

open N6

/-- Under mean-one continuation laws the first-cut mean splits into the
retained mother's power and the expected sum of the continuation weights. -/
theorem reflectionCut_mean (K : Measure ReflectionHistory) [IsProbabilityMeasure K]
    (ν : Measure DrivingArray) [IsProbabilityMeasure ν]
    (q : ℝ) (hν : ∀ t, ∫⁻ D, reflectionMass q 1 t D ∂ν = 1) (t : ℝ≥0)
    (hcut : ν.map (reflectionMass q 1 t) =
      (K.prod (Measure.infinitePi fun _ : ℕ => ν)).map
        (Function.uncurry (reflectionCutMass q t))) :
    (∫⁻ k, reflectionAtom q t k ∂K) + (∫⁻ k, ∑' i, reflectionWeight q t k i ∂K) = 1 := by
  have he := congrArg (fun m => ∫⁻ z, z ∂m) hcut
  have hm : Measurable (reflectionMass q 1 t) := (measurable_reflectionMass q).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  rw [lintegral_map (f := fun z : ℝ≥0∞ => z) measurable_id hm,
    lintegral_map (f := fun z : ℝ≥0∞ => z) measurable_id (measurable_reflectionCutMass q t), hν,
    lintegral_prod _ (measurable_reflectionCutMass q t).aemeasurable] at he
  change _ = (∫⁻ k, ∫⁻ D, reflectionCutMass q t k D ∂Measure.infinitePi (fun _ => ν) ∂K) at he
  simp_rw [lintegral_reflectionCutMass ν q hν t] at he
  rw [lintegral_add_left (measurable_reflectionAtom q t)] at he
  exact he.symm

private theorem reflectionWeight_ne_top (q : ℝ) (t : ℝ≥0) (k : ReflectionHistory) (i : ℕ) :
    reflectionWeight q t k i ≠ ⊤ := by
  unfold reflectionWeight reflectionPower
  split_ifs <;> simp

private theorem reflectionAtom_ne_top (q : ℝ) (t : ℝ≥0) (k : ReflectionHistory) :
    reflectionAtom q t k ≠ ⊤ := by
  unfold reflectionAtom reflectionPower
  split_ifs <;> simp

/-- With the cut kernel instantiated, the finite-horizon recursion takes
the same form for every unit population law. -/
theorem reflectionLaplace_cut (K : Measure ReflectionHistory) [IsProbabilityMeasure K]
    (ν : Measure DrivingArray) [IsProbabilityMeasure ν]
    (q : ℝ) (hν : ∀ t, ∫⁻ D, reflectionMass q 1 t D ∂ν = 1) (t l : ℝ≥0)
    (hcut : ν.map (reflectionMass q 1 t) =
      (K.prod (Measure.infinitePi fun _ : ℕ => ν)).map
        (Function.uncurry (reflectionCutMass q t))) :
    reflectionLaplace ν q t l =
      ∫ k, Real.exp (-(l : ℝ) * (reflectionAtom q t k).toReal) *
        ∏' i, reflectionLaplace ν q (reflectionAge t k i) (l * (reflectionWeight q t k i).toNNReal)
        ∂K := by
  let N := Measure.infinitePi fun _ : ℕ => ν
  let H (v : ℝ≥0∞) := Real.exp (-(l : ℝ) * v.toReal)
  have hH : Measurable H := (measurable_const.mul ENNReal.measurable_toReal).exp
  have hm : Measurable (reflectionMass q 1 t) := (measurable_reflectionMass q).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hi : Integrable (fun p : ReflectionHistory × (ℕ → DrivingArray) =>
      H (reflectionCutMass q t p.1 p.2)) (K.prod N) := by
    refine (integrable_const (1 : ℝ)).mono'
      (hH.comp (measurable_reflectionCutMass q t)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    change ‖Real.exp (-(l : ℝ) * (reflectionCutMass q t p.1 p.2).toReal)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr l.coe_nonneg) ENNReal.toReal_nonneg
  have hfin : (∫⁻ k, ∑' i, reflectionWeight q t k i ∂K) ≠ ⊤ :=
    ((le_add_self (a := ∫⁻ k, ∑' i, reflectionWeight q t k i ∂K)).trans_eq
      (reflectionCut_mean K ν q hν t hcut)).trans_lt ENNReal.one_lt_top |>.ne
  change (∫ D, H (reflectionMass q 1 t D) ∂ν) = _
  rw [← integral_map hm.aemeasurable hH.aestronglyMeasurable, hcut,
    integral_map (measurable_reflectionCutMass q t).aemeasurable hH.aestronglyMeasurable]
  change (∫ p : ReflectionHistory × (ℕ → DrivingArray), H (reflectionCutMass q t p.1 p.2) ∂K.prod N) = _
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [ae_lt_top (Measurable.tsum (measurable_reflectionWeight q t)) hfin] with k hk
  let w (i : ℕ) := (reflectionWeight q t k i).toNNReal
  have hW (i : ℕ) : (w i : ℝ≥0∞) = reflectionWeight q t k i :=
    ENNReal.coe_toNNReal (reflectionWeight_ne_top q t k i)
  have hw : (∑' i, (w i : ℝ≥0∞)) ≠ ⊤ := by simpa only [hW] using hk.ne
  simpa only [H, reflectionCutMass, hW] using integral_exp_reflectionBranchSum ν q hν
    (reflectionAge t k) w hw (reflectionAtom q t k) (reflectionAtom_ne_top q t k) l

/-- At each observation in a bounded interval, the common cut law and a
uniform positive mean of the retained mother determine the power law. -/
theorem map_reflectionMass_eq_of_cut {K : Measure ReflectionHistory} [IsProbabilityMeasure K]
    {ν ν' : Measure DrivingArray} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (q : ℝ) {T : ℝ≥0}
    (hv : ∀ t, ∫⁻ D, reflectionMass q 1 t D ∂ν = 1)
    (hv' : ∀ t, ∫⁻ D, reflectionMass q 1 t D ∂ν' = 1)
    (hcut : ∀ t, ν.map (reflectionMass q 1 t) =
      (K.prod (Measure.infinitePi fun _ : ℕ => ν)).map (Function.uncurry (reflectionCutMass q t)))
    (hcut' : ∀ t, ν'.map (reflectionMass q 1 t) =
      (K.prod (Measure.infinitePi fun _ : ℕ => ν')).map (Function.uncurry (reflectionCutMass q t)))
    {δ : ℝ≥0∞} (hδ : 0 < δ)
    (hatom : ∀ t ≤ T, δ ≤ ∫⁻ k, reflectionAtom q t k ∂K)
    {t : ℝ≥0} (ht : t ≤ T) :
    ν.map (reflectionMass q 1 t) = ν'.map (reflectionMass q 1 t) := by
  let u (t : Iic T) (k : ReflectionHistory) (i : ℕ) : Iic T :=
    ⟨reflectionAge t k i, (reflectionAge_le t k i).trans t.2⟩
  let w (t : Iic T) (k : ReflectionHistory) (i : ℕ) := (reflectionWeight q t k i).toNNReal
  let A (t : Iic T) (l : ℝ≥0) (k : ReflectionHistory) :=
    Real.exp (-(l : ℝ) * (reflectionAtom q t k).toReal)
  let F (t : Iic T) := reflectionLaplace ν q t
  let G (t : Iic T) := reflectionLaplace ν' q t
  let mass (t : Iic T) (k : ReflectionHistory) := ∑' i, reflectionWeight q t k i
  have hm (t : Iic T) : Measurable (mass t) := Measurable.tsum (measurable_reflectionWeight q t)
  have hm' (t : Iic T) : (∫⁻ k, mass t k ∂K) ≤ 1 := by
    have hh := reflectionCut_mean K ν q hv t (hcut t)
    exact le_add_self.trans_eq hh
  have hδ₁ : δ ≤ 1 := by
    let s : Iic T := ⟨(0 : ℝ≥0), (by positivity : (0 : ℝ≥0) ≤ T)⟩
    exact (hatom s s.2).trans (le_self_add.trans_eq (reflectionCut_mean K ν q hv s (hcut s)))
  have hδfin : δ ≠ ⊤ := (hδ₁.trans_lt ENNReal.one_lt_top).ne
  have hW (t : Iic T) (k : ReflectionHistory) :
      ∑' i, (w t k i : ℝ) = (mass t k).toReal :=
    (ENNReal.tsum_toReal_eq (reflectionWeight_ne_top q t k)).symm
  have hbound (t : Iic T) : (∫ k, ∑' i, (w t k i : ℝ) ∂K) ≤ 1 - δ.toReal := by
    simp_rw [hW]
    rw [integral_toReal (hm t).aemeasurable (ae_lt_top (hm t) ((hm' t).trans_lt ENNReal.one_lt_top).ne)]
    have hh := reflectionCut_mean K ν q hv t (hcut t)
    have hδ' : δ + (∫⁻ k, mass t k ∂K) ≤ 1 :=
      (add_le_add (hatom t t.2) le_rfl).trans_eq hh
    have hreal := ENNReal.toReal_mono ENNReal.one_ne_top hδ'
    rw [ENNReal.toReal_add hδfin ((hm' t).trans_lt ENNReal.one_lt_top).ne, ENNReal.toReal_one] at hreal
    linarith
  have hA (t : Iic T) (l : ℝ≥0) (k : ReflectionHistory) :
      A t l k ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr l.coe_nonneg) ENNReal.toReal_nonneg)⟩
  have hme (L : Measure DrivingArray) [IsProbabilityMeasure L] :
      Measurable (fun p : Iic T × ℝ≥0 => reflectionLaplace L q p.1 p.2) :=
    (measurable_reflectionLaplace L q).comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  have hLm (L : Measure DrivingArray) [IsProbabilityMeasure L]
      (hL : ∀ t, ∫⁻ D, reflectionMass q 1 t D ∂L = 1) (s l : ℝ≥0) :
      1 - reflectionLaplace L q s l ≤ l := by
    let Y := reflectionMass q 1 s
    have hy : Measurable Y := (measurable_reflectionMass q).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hY : Integrable (fun D => (Y D).toReal) L :=
      integrable_toReal_of_lintegral_ne_top hy.aemeasurable ((hL s).trans_ne ENNReal.one_ne_top)
    have hi : Integrable (fun D => Real.exp (-(l : ℝ) * (Y D).toReal)) L := by
      have hY' : Measurable (fun D => Real.exp (-(l : ℝ) * (Y D).toReal)) :=
        (hy.ennreal_toReal.const_mul (-(l : ℝ))).exp
      refine (integrable_const (μ := L) (1 : ℝ)).mono' hY'.aestronglyMeasurable
        (ae_of_all _ fun D => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr l.coe_nonneg) ENNReal.toReal_nonneg
    have hpt (D : DrivingArray) : 1 - (l : ℝ) * (Y D).toReal ≤
        Real.exp (-(l : ℝ) * (Y D).toReal) := by
      convert Real.add_one_le_exp (-(l : ℝ) * (Y D).toReal) using 1
      ring
    have hh := integral_mono ((integrable_const (1 : ℝ)).sub (hY.const_mul (l : ℝ))) hi hpt
    change (∫ D, 1 - (l : ℝ) * (Y D).toReal ∂L) ≤
      ∫ D, Real.exp (-(l : ℝ) * (Y D).toReal) ∂L at hh
    rw [integral_sub (integrable_const _) (hY.const_mul _), integral_const_mul,
      integral_toReal hy.aemeasurable (ae_lt_top hy ((hL s).trans_ne ENNReal.one_ne_top)), hL] at hh
    simp [measureReal_def, reflectionLaplace, Y] at hh ⊢
    linarith
  have hFG : F = G := by
    refine eq_of_reflection_renewal (ν := fun _ => K) (u := u) (w := w) (A := A)
      (fun t l => (((measurable_reflectionAtom q t).ennreal_toReal).const_mul (-(l : ℝ))).exp)
      hA (fun t i => (measurable_reflectionAge t i).subtype_mk)
      (fun t i => (measurable_reflectionWeight q t i).ennreal_toNNReal)
      (hme ν) (hme ν') (fun t l => reflectionLaplace_mem_Icc ν q t l)
      (fun t l => reflectionLaplace_mem_Icc ν' q t l) ?_ ?_ ?_ ?_ hbound
      (fun t l => reflectionLaplace_cut K ν q hv t l (hcut t))
      (fun t l => reflectionLaplace_cut K ν' q hv' t l (hcut' t))
      (K := 2) (by norm_num) ?_
    · intro t
      filter_upwards [ae_lt_top (hm t) ((hm' t).trans_lt ENNReal.one_lt_top).ne] with k hk
      exact ENNReal.summable_toReal hk.ne
    · intro t
      simp_rw [hW]
      exact integrable_toReal_of_lintegral_ne_top (hm t).aemeasurable
        ((hm' t).trans_lt ENNReal.one_lt_top).ne
    · exact sub_nonneg.mpr (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hδ₁)
    · exact sub_lt_self _ (ENNReal.toReal_pos hδ.ne' hδfin)
    · intro t l
      have h₁ := hLm ν hv t l
      have h₂ := hLm ν' hv' t l
      have hf := (reflectionLaplace_mem_Icc ν q t l).2
      have hg := (reflectionLaplace_mem_Icc ν' q t l).2
      change |reflectionLaplace ν q t l - reflectionLaplace ν' q t l| ≤ _
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmY : Measurable (reflectionMass q 1 t) := (measurable_reflectionMass q).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hf (L : Measure DrivingArray) (hL : ∀ s, ∫⁻ D, reflectionMass q 1 s D ∂L = 1) :
      (∫⁻ x, x ∂L.map (reflectionMass q 1 t)) ≠ ⊤ := by
    rw [lintegral_map (f := fun z : ℝ≥0∞ => z) measurable_id hmY, hL]
    exact ENNReal.one_ne_top
  apply eq_of_areaLaplaceDiscrepancy_eq_zero (hf ν hv) (hf ν' hv')
  intro l _
  have he (L : Measure DrivingArray) :
      areaLaplace (L.map (reflectionMass q 1 t)) l.toReal = reflectionLaplace L q t l.toNNReal := by
    rw [areaLaplace, integral_map hmY.aemeasurable (by fun_prop), reflectionLaplace, ENNReal.coe_toNNReal_eq_toReal]
  unfold areaLaplaceDiscrepancy
  rw [he ν, he ν', show reflectionLaplace ν q t l.toNNReal = reflectionLaplace ν' q t l.toNNReal from
    congrFun (congrFun hFG ⟨t, ht⟩) l.toNNReal, sub_self, abs_zero, ENNReal.ofReal_zero]

end GrowthFragmentationMartingales.C67
