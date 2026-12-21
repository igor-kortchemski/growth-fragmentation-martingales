/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C35.RenewalSmoothing
public import GrowthFragmentationMartingales.Proofs.Entrance.DirectRiemann

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal Topology
open BGW.Probability

namespace GrowthFragmentationMartingales.N19

open N22

/-- Exponential smoothing with the one-sided kernel from the signed renewal theorem. -/
@[expose] noncomputable def smoothTail (F : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (smoothingKernel (t - x)) * F x

theorem smoothTail_ne_top {F : ℝ → ℝ≥0∞} {b : ℝ} (hb : 0 ≤ b)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hF : ∀ t, F t ≤ C * ENNReal.ofReal (Real.exp (b * t))) (t : ℝ) :
    smoothTail F t ≠ ⊤ := by
  let k (x : ℝ) := ENNReal.ofReal (smoothingKernel (t - x))
  have hk : Measurable k := measurable_smoothingKernel.ennreal_ofReal.comp
    (measurable_const.sub measurable_id)
  have he : (∫⁻ x, k x) = 1 := by
    have h₁ : ∫⁻ x, k x = ∫⁻ x, ENNReal.ofReal (smoothingKernel x) := by
      exact lintegral_sub_left_eq_self (μ := (volume : Measure ℝ))
        (fun x => ENNReal.ofReal (smoothingKernel x)) t
    rw [h₁]
    have h₂ : (fun x : ℝ => ENNReal.ofReal (smoothingKernel x)) =
        (Ici 0).indicator (fun x => ENNReal.ofReal (Real.exp ((-1 : ℝ) * x))) := by
      funext x
      by_cases hx : 0 ≤ x <;> simp [smoothingKernel, Set.indicator, hx]
    rw [h₂, lintegral_indicator measurableSet_Ici, ← Measure.restrict_congr_set Ioi_ae_eq_Ici,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (by norm_num) 0)
        (ae_of_all _ fun _ => (Real.exp_pos _).le), integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0)]
    norm_num
  have hh (x : ℝ) : k x * F x ≤ (C * ENNReal.ofReal (Real.exp (b * t))) * k x := by
    by_cases hx : x ≤ t
    · rw [mul_comm (k x)]
      exact mul_le_mul_left ((hF x).trans (mul_le_mul_right
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hb))) C)) _
    · simp [k, smoothingKernel, sub_nonneg, hx]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hh)
  rw [lintegral_const_mul _ hk, he, mul_one]
  exact ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top

private theorem renewalPotential_eq_step (ν : ProbabilityMeasure ℝ)
    {G : ℝ → ℝ≥0∞} (hG : Measurable G) (t : ℝ) :
    (∫⁻ y, G (t - y) ∂renewalMeasure (ν : Measure ℝ)) =
      G t + ∫⁻ y, ∫⁻ u, G (t - y - u) ∂renewalMeasure (ν : Measure ℝ) ∂(ν : Measure ℝ) := by
  let (n : ℕ) : IsProbabilityMeasure (convPow (ν : Measure ℝ) n) := by
    induction n with
    | zero => rw [convPow_zero]; infer_instance
    | succ n ih => rw [convPow_succ]; infer_instance
  have hm : Measurable (fun y => G (t - y)) := hG.comp (measurable_const.sub measurable_id)
  nth_rw 1 [renewalMeasure_eq_dirac_add_sum]
  rw [lintegral_add_measure, lintegral_dirac' _ hm, sub_zero]
  congr 1
  simp only [renewalMeasure, lintegral_sum_measure]
  have hprod : Measurable (fun p : ℝ × ℝ => G (t - p.1 - p.2)) := by fun_prop
  rw [lintegral_tsum (fun n => (hprod.lintegral_prod_right' (ν := convPow (ν : Measure ℝ) n)).aemeasurable)]
  apply tsum_congr fun n => ?_
  rw [convPow_succ, Measure.conv_comm, Measure.lintegral_conv hm]
  simp only [sub_sub]

/-- Goldie's smoothed limit for a signed integrable defect. The negative part is added
to the solution as its renewal potential before applying the nonnegative theorem. -/
theorem tendsto_smoothTail_of_signed_equation (ν : ProbabilityMeasure ℝ)
    {b : ℝ} (hb : 0 < b)
    (hstep : (∫⁻ y, lowerTailWeight b y ∂(ν : Measure ℝ)) < 1)
    (hmean : (∫⁻ y, ENNReal.ofReal y ∂(ν : Measure ℝ)) < ⊤)
    (hnon : ∀ a : ℝ, 0 < a → 0 < (ν : Measure ℝ) (range fun k : ℤ => (k : ℝ) * a)ᶜ)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) {gp gm : ℝ → ℝ}
    (hpm : Measurable gp) (hmm : Measurable gm) (hp : Integrable gp) (hm : Integrable gm)
    (hp0 : ∀ t, 0 ≤ gp t) (hm0 : ∀ t, 0 ≤ gm t)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hFbound : ∀ t, F t ≤ C * ENNReal.ofReal (Real.exp (b * t)))
    (hmbound : ∀ t, ENNReal.ofReal (gm t) ≤ C * ENNReal.ofReal (Real.exp (b * t)))
    (heq : ∀ t, F t + ENNReal.ofReal (gm t) =
      ENNReal.ofReal (gp t) + ∫⁻ y, F (t - y) ∂(ν : Measure ℝ)) :
    Tendsto (fun t => (smoothTail F t).toReal) atTop
      (𝓝 (((∫ y, gp y) - (∫ y, gm y)) * (beforeAscentOccupation ν).real univ *
        (∫ u, u ∂firstLadderLaw ν)⁻¹)) := by
  let U := renewalMeasure (ν : Measure ℝ)
  let V (t : ℝ) := ∫⁻ y, ENNReal.ofReal (gm (t - y)) ∂U
  let J := ∫⁻ y, lowerTailWeight b y ∂U
  have hJ : J ≠ ⊤ := lintegral_lowerTailWeight_renewal_ne_top _ b hstep
  let : SFinite U := by
    unfold U renewalMeasure
    let (n : ℕ) : IsProbabilityMeasure (convPow (ν : Measure ℝ) n) := by
      induction n with
      | zero => rw [convPow_zero]; infer_instance
      | succ n ih => rw [convPow_succ]; infer_instance
    infer_instance
  have hV : Measurable V := (hmm.ennreal_ofReal.comp
    (measurable_fst.sub measurable_snd)).lintegral_prod_right'
  have hVb (t : ℝ) : V t ≤ (C * J) * ENNReal.ofReal (Real.exp (b * t)) := by
    calc
      _ ≤ ∫⁻ y, (C * ENNReal.ofReal (Real.exp (b * t))) * lowerTailWeight b y ∂U := by
        apply lintegral_mono
        intro y
        refine (hmbound (t - y)).trans_eq ?_
        change _ = C * ENNReal.ofReal (Real.exp (b * t)) * lowerTailWeight b y
        rw [mul_assoc, lowerTailWeight, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        congr 2
        ring_nf
      _ = _ := by
        rw [lintegral_const_mul _ (measurable_lowerTailWeight b), mul_right_comm]
  have hVe (t : ℝ) : V t = ENNReal.ofReal (gm t) + ∫⁻ y, V (t - y) ∂(ν : Measure ℝ) :=
    renewalPotential_eq_step ν hmm.ennreal_ofReal t
  let F' (t : ℝ) := F t + V t
  have hF' : Measurable F' := hF.add hV
  have hCb : C + C * J ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hC, ENNReal.mul_ne_top hC hJ⟩
  have hFb (t : ℝ) : F' t ≤ (C + C * J) * ENNReal.ofReal (Real.exp (b * t)) := by
    rw [add_mul]
    exact add_le_add (hFbound t) (hVb t)
  have hstep' (t : ℝ) : F' t = ENNReal.ofReal (gp t) + ∫⁻ y, F' (t - y) ∂(ν : Measure ℝ) := by
    unfold F'
    rw [hVe t, ← add_assoc, heq t, add_assoc,
      ← lintegral_add_left (show Measurable (fun y => F (t - y)) from
        hF.comp (measurable_const.sub measurable_id))]
  have hPlus := tendsto_smoothed_renewal_solution ν hb hstep hmean hnon hF' hpm hp hp0 hCb hFb hstep'
  have hMinus := tendsto_smoothed_renewal_solution ν hb hstep hmean hnon hV hmm hm hm0
    (ENNReal.mul_ne_top hC hJ) hVb hVe
  have hD (t : ℝ) : (smoothTail F' t).toReal - (smoothTail V t).toReal = (smoothTail F t).toReal := by
    have h₁ : smoothTail F t ≠ ⊤ := smoothTail_ne_top hb.le hC hFbound t
    have h₂ : smoothTail V t ≠ ⊤ := smoothTail_ne_top hb.le (ENNReal.mul_ne_top hC hJ) hVb t
    have hk : Measurable (fun x => ENNReal.ofReal (smoothingKernel (t - x))) :=
      measurable_smoothingKernel.ennreal_ofReal.comp (measurable_const.sub measurable_id)
    have he : smoothTail F' t = smoothTail F t + smoothTail V t := by
      simp only [smoothTail, F', mul_add]
      have hkm : Measurable (fun x => ENNReal.ofReal (smoothingKernel (t - x)) * F x) := hk.mul hF
      exact lintegral_add_left hkm _
    rw [he, ENNReal.toReal_add h₁ h₂, add_sub_cancel_right]
  have ht := hPlus.sub hMinus
  have he : ((∫ y, gp y) * (beforeAscentOccupation ν).real univ * (∫ u, u ∂firstLadderLaw ν)⁻¹) -
        ((∫ y, gm y) * (beforeAscentOccupation ν).real univ * (∫ u, u ∂firstLadderLaw ν)⁻¹) =
      ((∫ y, gp y) - (∫ y, gm y)) * (beforeAscentOccupation ν).real univ *
        (∫ u, u ∂firstLadderLaw ν)⁻¹ := by ring
  rw [he] at ht
  exact ht.congr hD

end GrowthFragmentationMartingales.N19
