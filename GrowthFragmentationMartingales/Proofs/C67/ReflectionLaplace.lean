/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.ReflectionMass
public import GrowthFragmentationMartingales.Proofs.C67.AreaLaplace

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.C67

open N6

/-- Laplace test of the homogeneous unit population. -/
noncomputable def reflectionLaplace (ν : Measure DrivingArray) (q : ℝ)
    (t l : ℝ≥0) : ℝ :=
  ∫ D, Real.exp (-(l : ℝ) * (reflectionMass q 1 t D).toReal) ∂ν

theorem measurable_reflectionLaplace (ν : Measure DrivingArray) [SFinite ν] (q : ℝ) :
    Measurable (Function.uncurry (reflectionLaplace ν q)) := by
  let G (p : (ℝ≥0 × ℝ≥0) × DrivingArray) :=
    Real.exp (-(p.1.2 : ℝ) * (reflectionMass q 1 p.1.1 p.2).toReal)
  have hm : Measurable G := ((measurable_coe_nnreal_real.comp measurable_fst.snd).neg.mul
    (((measurable_reflectionMass q).comp (measurable_const.prodMk
      (measurable_fst.fst.prodMk measurable_snd))).ennreal_toReal)).exp
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private theorem exp_neg_mass_le_one (l : ℝ≥0) (v : ℝ≥0∞) :
    Real.exp (-(l : ℝ) * v.toReal) ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr l.coe_nonneg) ENNReal.toReal_nonneg)

theorem reflectionLaplace_mem_Icc (ν : Measure DrivingArray) [IsProbabilityMeasure ν]
    (q : ℝ) (t l : ℝ≥0) : reflectionLaplace ν q t l ∈ Icc (0 : ℝ) 1 := by
  have hm : Measurable (fun D => Real.exp (-(l : ℝ) * (reflectionMass q 1 t D).toReal)) :=
    (((measurable_reflectionMass q).comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))).ennreal_toReal.const_mul (-(l : ℝ))).exp
  refine ⟨integral_nonneg (fun _ => (Real.exp_pos _).le), ?_⟩
  have hi := (integrable_const (μ := ν) (1 : ℝ)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun D => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact exp_neg_mass_le_one l (reflectionMass q 1 t D))
  simpa [reflectionLaplace, measureReal_def] using
    integral_mono hi (integrable_const (1 : ℝ)) (fun D => exp_neg_mass_le_one l (reflectionMass q 1 t D))

/-- The expected power of independent branches is the sum of their
weights, whenever each unit population has mean one. -/
theorem lintegral_reflectionBranchSum (ν : Measure DrivingArray) [IsProbabilityMeasure ν]
    (q : ℝ) (hν : ∀ t, ∫⁻ D, reflectionMass q 1 t D ∂ν = 1)
    (u : ℕ → ℝ≥0) (w : ℕ → ℝ≥0∞) :
    (∫⁻ D : ℕ → DrivingArray, ∑' i, w i * reflectionMass q 1 (u i) (D i)
      ∂Measure.infinitePi (fun _ => ν)) = ∑' i, w i := by
  let P := Measure.infinitePi fun _ : ℕ => ν
  have hm (i : ℕ) : Measurable (fun D : DrivingArray => reflectionMass q 1 (u i) D) :=
    (measurable_reflectionMass q).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hh (i : ℕ) : Measurable (fun D : ℕ → DrivingArray => w i * reflectionMass q 1 (u i) (D i)) :=
    ((hm i).comp (measurable_pi_apply i)).const_mul (w i)
  rw [lintegral_tsum (fun i => (hh i).aemeasurable)]
  apply tsum_congr
  intro i
  have hm' : Measurable (fun D : ℕ → DrivingArray => reflectionMass q 1 (u i) (D i)) :=
    (hm i).comp (measurable_pi_apply i)
  rw [lintegral_const_mul _ hm']
  have h := lintegral_map (μ := P) (hm i) (measurable_pi_apply i)
  rw [Measure.infinitePi_map_eval] at h
  change w i * (∫⁻ D, reflectionMass q 1 (u i) (D i) ∂P) = _
  rw [← h, hν, mul_one]

private theorem integral_partial_reflectionBranchSum (ν : Measure DrivingArray)
    [IsProbabilityMeasure ν] (q : ℝ) (hν : ∀ t, ∫⁻ D, reflectionMass q 1 t D ∂ν = 1)
    (u : ℕ → ℝ≥0) (w : ℕ → ℝ≥0) (l : ℝ≥0) (S : Finset ℕ) :
    (∫ D : ℕ → DrivingArray, Real.exp (-(l : ℝ) *
      (∑ i ∈ S, (w i : ℝ≥0∞) * reflectionMass q 1 (u i) (D i)).toReal)
      ∂Measure.infinitePi (fun _ => ν)) =
      ∏ i ∈ S, reflectionLaplace ν q (u i) (l * w i) := by
  let P := Measure.infinitePi fun _ : ℕ => ν
  let Y (i : ℕ) (D : DrivingArray) := reflectionMass q 1 (u i) D
  let E (i : ℕ) (D : DrivingArray) := Real.exp (-((l * w i : ℝ≥0) : ℝ) * (Y i D).toReal)
  have hm (i : ℕ) : Measurable (Y i) :=
    (measurable_reflectionMass q).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hE (i : ℕ) : Measurable (E i) := (((hm i).ennreal_toReal).const_mul _).exp
  have ht (i : ℕ) : ∀ᵐ D ∂ν, Y i D < ⊤ := ae_lt_top (hm i) ((hν (u i)).trans_ne ENNReal.one_ne_top)
  have ht' (i : ℕ) : ∀ᵐ D : ℕ → DrivingArray ∂P, Y i (D i) < ⊤ :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i).quasiMeasurePreserving.tendsto_ae.eventually (ht i)
  have hi := (iIndepFun_infinitePi (P := fun _ : ℕ => ν) hE).precomp
    (g := fun j : S => j.val) Subtype.val_injective
  have he (i : ℕ) : (∫ D : ℕ → DrivingArray, E i (D i) ∂P) =
      reflectionLaplace ν q (u i) (l * w i) := by
    have hh := integral_map (μ := P) (φ := fun D : ℕ → DrivingArray => D i)
      (measurable_pi_apply i).aemeasurable (hE i).aestronglyMeasurable
    rw [Measure.infinitePi_map_eval] at hh
    exact hh.symm
  calc
    _ = ∫ D : ℕ → DrivingArray, ∏ i ∈ S, E i (D i) ∂P := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.2 ht'] with D hD
      rw [ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top ENNReal.coe_ne_top (hD i).ne),
        Finset.mul_sum, Real.exp_sum]
      apply Finset.prod_congr rfl
      intro i _
      dsimp only [E, Y]
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_mul]
      congr 1
      ring
    _ = ∫ D : ℕ → DrivingArray, ∏ i ∈ S.attach, E i.1 (D i.1) ∂P := by
      exact integral_congr_ae (ae_of_all _ fun D => (Finset.prod_attach S fun i => E i (D i)).symm)
    _ = ∏ i ∈ S.attach, ∫ D : ℕ → DrivingArray, E i.1 (D i.1) ∂P :=
      hi.integral_fun_prod_eq_prod_integral fun i =>
        ((hE i.1).comp (measurable_pi_apply i.1)).aestronglyMeasurable
    _ = _ := by
      simp_rw [he]
      exact Finset.prod_attach S (fun i => reflectionLaplace ν q (u i) (l * w i))

/-- Factor the Laplace transform over the independent continuations,
allowing countably many ordinary daughters before the marked cut. -/
theorem integral_exp_reflectionBranchSum (ν : Measure DrivingArray) [IsProbabilityMeasure ν]
    (q : ℝ) (hν : ∀ t, ∫⁻ D, reflectionMass q 1 t D ∂ν = 1)
    (u : ℕ → ℝ≥0) (w : ℕ → ℝ≥0) (hw : (∑' i, (w i : ℝ≥0∞)) ≠ ⊤)
    (z : ℝ≥0∞) (hz : z ≠ ⊤) (l : ℝ≥0) :
    (∫ D : ℕ → DrivingArray, Real.exp (-(l : ℝ) *
      (z + ∑' i, (w i : ℝ≥0∞) * reflectionMass q 1 (u i) (D i)).toReal)
      ∂Measure.infinitePi (fun _ => ν)) =
      Real.exp (-(l : ℝ) * z.toReal) * ∏' i, reflectionLaplace ν q (u i) (l * w i) := by
  let P := Measure.infinitePi fun _ : ℕ => ν
  let Y (D : ℕ → DrivingArray) (i : ℕ) := (w i : ℝ≥0∞) * reflectionMass q 1 (u i) (D i)
  let F (v : ℝ≥0∞) := Real.exp (-(l : ℝ) * v.toReal)
  have hY (i : ℕ) : Measurable (fun D => Y D i) :=
    ((measurable_reflectionMass q).comp (measurable_const.prodMk
      (measurable_const.prodMk (measurable_pi_apply i)))).const_mul _
  have hF : Measurable F := (ENNReal.measurable_toReal.const_mul _).exp
  have hfin : ∀ᵐ D ∂P, ∑' i, Y D i < ⊤ := by
    apply ae_lt_top (Measurable.tsum hY)
    exact (lintegral_reflectionBranchSum ν q hν u (fun i => (w i : ℝ≥0∞))).trans_ne hw
  have hlim : Tendsto (fun n => ∫ D, F (∑ i ∈ Finset.range n, Y D i) ∂P)
      atTop (𝓝 (∫ D, F (∑' i, Y D i) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (hF.comp (Finset.measurable_sum _ fun i _ => hY i)).aestronglyMeasurable)
      (integrable_const _)
    · intro n
      exact ae_of_all _ fun D => by
        change ‖Real.exp (-(l : ℝ) * (∑ i ∈ Finset.range n, Y D i).toReal)‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
        exact exp_neg_mass_le_one l _
    · filter_upwards [hfin] with D hD
      exact Real.continuous_exp.continuousAt.tendsto.comp
        (((ENNReal.tendsto_toReal hD.ne).comp (ENNReal.tendsto_nat_tsum (Y D))).const_mul (-(l : ℝ)))
  have hp (i : ℕ) := reflectionLaplace_mem_Icc ν q (u i) (l * w i)
  let K (s : Finset ℕ) := ∏ i ∈ s, reflectionLaplace ν q (u i) (l * w i)
  have hK : Antitone K := fun _ _ hst =>
    Finset.prod_le_prod_of_subset_of_le_one₀ hst (fun i _ => (hp i).1) (fun i _ _ => (hp i).2)
  have hKb : BddBelow (range K) :=
    ⟨0, by rintro _ ⟨s, rfl⟩; exact Finset.prod_nonneg fun i _ => (hp i).1⟩
  have hprod : HasProd (fun i => reflectionLaplace ν q (u i) (l * w i)) (⨅ s, K s) :=
    tendsto_atTop_ciInf hK hKb
  have hlim' := hlim.congr' (Eventually.of_forall fun n =>
    integral_partial_reflectionBranchSum ν q hν u w l (Finset.range n))
  have heq := tendsto_nhds_unique hlim' hprod.tendsto_prod_nat
  rw [hprod.tprod_eq, ← heq, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hfin] with D hD
  change F (z + ∑' i, Y D i) = F z * F (∑' i, Y D i)
  simp only [F, ENNReal.toReal_add hz hD.ne, mul_add, Real.exp_add]

end GrowthFragmentationMartingales.C67
