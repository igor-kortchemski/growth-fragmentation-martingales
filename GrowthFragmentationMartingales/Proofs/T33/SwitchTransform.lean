/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T33.MarkedSwitches

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
open BGW.Probability

namespace GrowthFragmentationMartingales.N13

private theorem lintegral_exp_blockSum (J : ProbabilityMeasure ℝ) (q : ℝ) (a k : ℕ) :
    (∫⁻ m, ENNReal.ofReal (Real.exp (q * RealWalk.blockSum m a k)) ∂(RealWalk.iidLaw J : Measure _)) =
      (∫⁻ x, ENNReal.ofReal (Real.exp (q * x)) ∂(J : Measure ℝ)) ^ k := by
  let W (i : ℕ) (m : ℕ → ℝ) := ENNReal.ofReal (Real.exp (q * m (a + i)))
  have hW (i : ℕ) : Measurable (W i) := by unfold W; fun_prop
  have hind : iIndepFun W (RealWalk.iidLaw J : Measure _) :=
    ((RealWalk.iIndepFun_coord J).precomp (add_right_injective a)).comp
      (fun _ x => ENNReal.ofReal (Real.exp (q * x))) (by fun_prop)
  have he (m : ℕ → ℝ) :
      ENNReal.ofReal (Real.exp (q * RealWalk.blockSum m a k)) = ∏ i ∈ Finset.range k, W i m := by
    rw [RealWalk.blockSum, Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  simp_rw [he, lintegral_prod_eq_prod_lintegral_of_indepFun _ W hind hW]
  have h (i : ℕ) :
      (∫⁻ m, W i m ∂(RealWalk.iidLaw J : Measure _)) =
        ∫⁻ x, ENNReal.ofReal (Real.exp (q * x)) ∂(J : Measure ℝ) := by
    rw [← RealWalk.map_coord J (a + i), lintegral_map (by fun_prop) (measurable_pi_apply _)]
  simp_rw [h, Finset.prod_const, Finset.card_range]

private theorem lintegral_poisson_pgf (r : ℝ≥0) (z : ℝ≥0∞) (hz : z ≠ ⊤) :
    (∫⁻ n, z ^ n ∂poissonMeasure r) =
      ENNReal.ofReal (Real.exp ((r : ℝ) * (z.toReal - 1))) := by
  let a := z.toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hpow (n : ℕ) : z ^ n = ENNReal.ofReal (a ^ n) := by
    rw [ENNReal.ofReal_pow ha, ENNReal.ofReal_toReal hz]
  simp_rw [hpow]
  have hsum : HasSum (fun n : ℕ => Real.exp (-r) * (r : ℝ) ^ n / n.factorial * a ^ n)
      (Real.exp ((r : ℝ) * (a - 1))) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * a)).mul_left (Real.exp (-r))
    have he (n : ℕ) : Real.exp (-r) * ((r : ℝ) * a) ^ n / n.factorial =
        Real.exp (-r) * (r : ℝ) ^ n / n.factorial * a ^ n := by
      rw [mul_pow]
      ring
    simp_rw [← he, mul_div_assoc]
    convert h using 1
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
    congr 1
    ring
  have hi : Integrable (fun n : ℕ => a ^ n) (poissonMeasure r) := by
    apply integrable_poissonMeasure_iff.mpr
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ha _)] using hsum.summable
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun n => pow_nonneg ha n),
    integral_poissonMeasure]
  exact congrArg ENNReal.ofReal hsum.tsum_eq

/-- Laplace and count-generating transform of the marked switch contribution. -/
theorem lintegral_markedSwitch_increment (J : ProbabilityMeasure ℝ)
    {rate : ℝ} (hr : 0 ≤ rate) {s t : ℝ≥0} (hst : s ≤ t) (q : ℝ)
    (z : ℝ≥0∞) (hz : z ≠ ⊤)
    (hJ : (∫⁻ x, ENNReal.ofReal (Real.exp (q * x)) ∂(J : Measure ℝ)) ≠ ⊤) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (q * ((markedSwitchPath rate p t).1 -
            (markedSwitchPath rate p s).1))) *
        z ^ (switchCount rate p.1 t - switchCount rate p.1 s) ∂markedSwitchLaw J) =
      ENNReal.ofReal (Real.exp (((t : ℝ) - s) * rate *
        ((z * (∫⁻ x, ENNReal.ofReal (Real.exp (q * x)) ∂(J : Measure ℝ))).toReal - 1))) := by
  let A := ∫⁻ x, ENNReal.ofReal (Real.exp (q * x)) ∂(J : Measure ℝ)
  let k (g : ℕ → ℝ) := switchCount rate g t - switchCount rate g s
  have hk : Measurable k :=
    ((measurable_switchCount rate).comp (measurable_id.prodMk measurable_const) :
      Measurable (fun g => switchCount rate g t)).sub
      ((measurable_switchCount rate).comp (measurable_id.prodMk measurable_const))
  let F (p : (ℕ → ℝ) × (ℕ → ℝ)) :=
    ENNReal.ofReal (Real.exp (q * ((markedSwitchPath rate p t).1 -
      (markedSwitchPath rate p s).1))) * z ^ k p.1
  have hpath (s' : ℝ≥0) : Measurable (fun p : (ℕ → ℝ) × (ℕ → ℝ) =>
      markedSwitchPath rate p s') :=
    (measurable_markedSwitchPath rate).comp (measurable_id.prodMk measurable_const)
  have hF : Measurable F :=
    (((((hpath t).fst.sub (hpath s).fst).const_mul q).exp).ennreal_ofReal).mul
      ((measurable_of_countable (fun n : ℕ => z ^ n)).comp (hk.comp measurable_fst))
  change (∫⁻ p, F p ∂markedSwitchLaw J) = _
  rw [markedSwitchLaw, lintegral_prod _ hF.aemeasurable]
  have he (g : ℕ → ℝ) :
      (∫⁻ m, F (g, m) ∂(RealWalk.iidLaw J : Measure _)) = (z * A) ^ k g := by
    have hblock (m : ℕ → ℝ) :
        F (g, m) = ENNReal.ofReal
          (Real.exp (q * RealWalk.blockSum m (switchCount rate g s) (k g))) * z ^ k g := by
      have hh := congrArg Prod.fst (markedSwitchPath_increment hr (g, m) hst)
      change (markedSwitchPath rate (g, m) t).1 - (markedSwitchPath rate (g, m) s).1 =
        RealWalk.blockSum m (switchCount rate g s) (k g) at hh
      dsimp only [F]
      rw [hh]
    have hm : Measurable (fun m => ENNReal.ofReal
        (Real.exp (q * RealWalk.blockSum m (switchCount rate g s) (k g)))) :=
      ((RealWalk.measurable_blockSum _ _).const_mul q).exp.ennreal_ofReal
    simp_rw [hblock]
    rw [lintegral_mul_const _ hm, lintegral_exp_blockSum J, mul_comm, mul_pow]
  simp_rw [he]
  have hG : Measurable (fun n : ℕ => (z * A) ^ n) := measurable_of_countable _
  rw [← lintegral_map hG hk, map_switchCount_increment hr hst,
    lintegral_poisson_pgf _ _ (ENNReal.mul_ne_top hz hJ)]
  rw [Real.coe_toNNReal _ (mul_nonneg hr (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))), mul_comm rate]

end GrowthFragmentationMartingales.N13
