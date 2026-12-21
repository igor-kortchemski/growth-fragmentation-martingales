/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C35.Ladder

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal

namespace GrowthFragmentationMartingales.N22

open BGW.Probability

private theorem convPow_probability (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) :
    IsProbabilityMeasure (convPow ν n) := by
  induction n with
  | zero => rw [convPow_zero]; infer_instance
  | succ n ih => rw [convPow_succ]; infer_instance

private theorem sfinite_renewal (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    SFinite (renewalMeasure ν) := by
  unfold renewalMeasure
  let _ (n : ℕ) := convPow_probability ν n
  infer_instance

private theorem lintegral_lowerTailWeight_lt_one (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hpos : ν (Ioi 0)ᶜ = 0) {b : ℝ} (hb : 0 < b) :
    (∫⁻ y, lowerTailWeight b y ∂ν) < 1 := by
  let w := lowerTailWeight b
  have hw : Measurable w := measurable_lowerTailWeight b
  have hlt : ∀ᵐ y ∂ν, w y < 1 := (ae_iff.mpr hpos).mono fun y hy => by
    change 0 < y at hy
    refine ENNReal.ofReal_lt_one.mpr ?_
    rw [← Real.exp_zero, Real.exp_lt_exp]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hb) hy
  have hrest : (∫⁻ y, 1 - w y ∂ν) ≠ 0 := by
    intro hz
    have hh := (lintegral_eq_zero_iff (measurable_const.sub hw)).mp hz
    have hfalse : ∀ᵐ _ ∂ν, False := (hlt.and hh).mono fun _ hy =>
      (tsub_pos_of_lt hy.1).ne' hy.2
    exact hfalse.exists.choose_spec
  have hsum : (∫⁻ y, w y ∂ν) + (∫⁻ y, 1 - w y ∂ν) = 1 := by
    rw [← lintegral_add_left hw]
    calc
      _ = ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂ν :=
        lintegral_congr_ae (hlt.mono fun _ hy => add_tsub_cancel_of_le hy.le)
      _ = 1 := by simp
  refine lt_of_le_of_ne (le_self_add.trans_eq hsum) (fun he => hrest ?_)
  change (∫⁻ y, w y ∂ν) = 1 at he
  have hh : 1 + (∫⁻ y, 1 - w y ∂ν) = 1 + 0 := by
    simpa only [he, add_zero] using hsum
  exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp hh

private theorem lintegral_renewal_factorization_of_le (ν : ProbabilityMeasure ℝ)
    {b : ℝ} (hb : 0 < b)
    (hstep : (∫⁻ y, lowerTailWeight b y ∂(ν : Measure ℝ)) < 1)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hbound : ∀ y, F y ≤ C * lowerTailWeight b y) :
    (∫⁻ y, F y ∂renewalMeasure (ν : Measure ℝ)) =
      ∫⁻ x, ∫⁻ y, F (x + y) ∂beforeAscentOccupation ν ∂renewalMeasure (firstLadderLaw ν) := by
  let H := firstLadderLaw ν
  let D := beforeAscentOccupation ν
  let U := renewalMeasure (ν : Measure ℝ)
  let w := lowerTailWeight b
  let W := ∫⁻ y, w y ∂U
  let ρ := ∫⁻ y, w y ∂H
  let J (x : ℝ) := ∫⁻ y, F (x + y) ∂U
  let K (x : ℝ) := ∫⁻ y, F (x + y) ∂D
  let V (n : ℕ) := ∫⁻ x, J x ∂convPow H n
  let R (n : ℕ) := ∫⁻ x, K x ∂convPow H n
  let _ : IsProbabilityMeasure H :=
    isProbabilityMeasure_firstLadderLaw ν (ae_exists_firstAscent ν hb.le hstep)
  let _ : IsFiniteMeasure D := isFiniteMeasure_beforeAscentOccupation ν hb.le hstep
  let _ : SFinite U := sfinite_renewal _
  have hw : Measurable w := measurable_lowerTailWeight b
  have htest : Measurable (fun p : ℝ × ℝ => F (p.1 + p.2)) := by fun_prop
  have hJ : Measurable J := htest.lintegral_prod_right'
  have hK : Measurable K := htest.lintegral_prod_right'
  have hρ : ρ < 1 := lintegral_lowerTailWeight_lt_one H (firstLadderLaw_Ioi_compl ν) hb
  have hW : W ≠ ⊤ := lintegral_lowerTailWeight_renewal_ne_top _ b hstep
  have hrec (x : ℝ) : J x = K x + ∫⁻ y, J (x + y) ∂H := by
    have he : Measurable (fun y : ℝ => F (x + y)) := by fun_prop
    simpa only [J, K, add_assoc] using lintegral_signedRenewal_firstAscent ν he
  have hJR (x : ℝ) : J x ≤ C * W * w x := calc
    _ ≤ ∫⁻ y, C * (w x * w y) ∂U := lintegral_mono fun y =>
      lowerTailWeight_add b x y ▸ hbound (x + y)
    _ = _ := by
      simp only [← mul_assoc, lintegral_const_mul _ hw, W]
      ac_rfl
  have hVbound (n : ℕ) : V n ≤ C * W * ρ ^ n := calc
    _ ≤ ∫⁻ x, C * W * w x ∂convPow H n := lintegral_mono hJR
    _ = _ := by rw [lintegral_const_mul _ hw, lintegral_lowerTailWeight_convPow]
  have hV (n : ℕ) : V n = R n + V (n + 1) := by
    have hs : Measurable (fun x => ∫⁻ y, J (x + y) ∂H) :=
      (show Measurable (fun p : ℝ × ℝ => J (p.1 + p.2)) by fun_prop).lintegral_prod_right'
    dsimp only [V, R]
    rw [convPow_succ, Measure.lintegral_conv hJ, ← lintegral_add_left hK]
    exact lintegral_congr hrec
  have hvzero : Tendsto V atTop (𝓝 0) := by
    have ht := (ENNReal.continuous_const_mul (ENNReal.mul_ne_top hC hW)).continuousAt.tendsto.comp
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hρ)
    rw [mul_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => zero_le) hVbound
  have hpartial (n : ℕ) : V 0 = (∑ i ∈ Finset.range n, R i) + V n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, Finset.sum_range_succ, hV n, add_assoc]
  have hlim := (ENNReal.tendsto_nat_tsum R).add hvzero
  rw [add_zero] at hlim
  have he : V 0 = ∑' n, R n :=
    tendsto_nhds_unique tendsto_const_nhds (hlim.congr fun n => (hpartial n).symm)
  rw [show (∫⁻ y, F y ∂U) = V 0 by simp [V, J, convPow_zero, lintegral_dirac' _ hJ],
    he, renewalMeasure, lintegral_sum_measure]

/-- The signed walk's renewal measure is the positive ladder renewal measure convolved
with the finite occupation law before the first ascent. -/
theorem signedRenewal_eq_ladder_convolution (ν : ProbabilityMeasure ℝ) {b : ℝ} (hb : 0 < b)
    (hstep : (∫⁻ y, lowerTailWeight b y ∂(ν : Measure ℝ)) < 1) :
    renewalMeasure (ν : Measure ℝ) =
      renewalMeasure (firstLadderLaw ν) ∗ beforeAscentOccupation ν := by
  let _ := isFiniteMeasure_beforeAscentOccupation ν hb.le hstep
  ext S hS
  have hm (n : ℕ) : MeasurableSet (S ∩ Iic (n : ℝ)) := hS.inter measurableSet_Iic
  have hc : ⋃ n : ℕ, S ∩ Iic (n : ℝ) = S := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_Iic]
    exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => by obtain ⟨n, hn⟩ := exists_nat_ge x; exact ⟨n, hx, hn⟩⟩
  have hmono : Monotone (fun n : ℕ => S ∩ Iic (n : ℝ)) := by
    intro m n h
    exact inter_subset_inter_right _ (Iic_subset_Iic.mpr (Nat.cast_le.mpr h))
  rw [← hc, hmono.measure_iUnion, hmono.measure_iUnion]
  congr 1
  funext n
  let C := ENNReal.ofReal (Real.exp (b * n))
  let F : ℝ → ℝ≥0∞ := (S ∩ Iic (n : ℝ)).indicator 1
  have hF : Measurable F := measurable_const.indicator (hm n)
  have hbound (x : ℝ) : F x ≤ C * lowerTailWeight b x := by
    classical
    by_cases hx : x ∈ S ∩ Iic (n : ℝ)
    · dsimp only [F]
      rw [indicator_of_mem hx]
      change 1 ≤ ENNReal.ofReal (Real.exp (b * n)) * ENNReal.ofReal (Real.exp (-b * x))
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp (by
        linarith [mul_le_mul_of_nonneg_left hx.2 hb.le]))
    · simp [F, hx]
  rw [← lintegral_indicator_one (hm n), ← lintegral_indicator_one (hm n)]
  change (∫⁻ y, F y ∂_) = ∫⁻ y, F y ∂_
  rw [Measure.lintegral_conv hF]
  exact lintegral_renewal_factorization_of_le ν hb hstep hF ENNReal.ofReal_ne_top hbound

/-- Nonnegative solutions of the signed renewal equation with an exponential growth bound
are given by convolution with the renewal potential. The contraction controls the remainder
after iteration. -/
theorem signedRenewal_of_equation (ν : ProbabilityMeasure ℝ)
    {b : ℝ} (hstep : (∫⁻ y, lowerTailWeight b y ∂(ν : Measure ℝ)) < 1)
    {F G : ℝ → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hbound : ∀ t, F t ≤ C * ENNReal.ofReal (Real.exp (b * t)))
    (heq : ∀ t, F t = G t + ∫⁻ y, F (t - y) ∂(ν : Measure ℝ)) (t : ℝ) :
    F t = ∫⁻ y, G (t - y) ∂renewalMeasure (ν : Measure ℝ) := by
  let V (n : ℕ) := ∫⁻ y, F (t - y) ∂convPow (ν : Measure ℝ) n
  let R (n : ℕ) := ∫⁻ y, G (t - y) ∂convPow (ν : Measure ℝ) n
  let ρ := ∫⁻ y, lowerTailWeight b y ∂(ν : Measure ℝ)
  let A := C * ENNReal.ofReal (Real.exp (b * t))
  have hFt : Measurable (fun y => F (t - y)) := by fun_prop
  have hGt : Measurable (fun y => G (t - y)) := by fun_prop
  have hVbound (n : ℕ) : V n ≤ A * ρ ^ n := by
    calc
      _ ≤ ∫⁻ y, A * lowerTailWeight b y ∂convPow (ν : Measure ℝ) n := by
        apply lintegral_mono
        intro y
        calc
          _ ≤ C * ENNReal.ofReal (Real.exp (b * (t - y))) := hbound _
          _ = _ := by
            dsimp only [A]
            rw [lowerTailWeight, mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
              ← Real.exp_add]
            congr 2
            ring_nf
      _ = _ := by
        rw [lintegral_const_mul _ (measurable_lowerTailWeight b), lintegral_lowerTailWeight_convPow]
  have hV (n : ℕ) : V n = R n + V (n + 1) := by
    dsimp only [V, R]
    rw [convPow_succ, Measure.lintegral_conv hFt, ← lintegral_add_left hGt]
    apply lintegral_congr
    intro y
    simpa only [sub_sub] using heq (t - y)
  have hvzero : Tendsto V atTop (𝓝 0) := by
    have hA : A ≠ ⊤ := ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
    have hc : Continuous (fun x : ℝ≥0∞ => A * x) := ENNReal.continuous_const_mul hA
    have ht := hc.continuousAt.tendsto.comp (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hstep)
    rw [mul_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => zero_le) hVbound
  have hpartial (n : ℕ) : V 0 = (∑ i ∈ Finset.range n, R i) + V n := by
    induction n with
    | zero => simp
    | succ n ih => rw [ih, Finset.sum_range_succ, hV n, add_assoc]
  have hlim := (ENNReal.tendsto_nat_tsum R).add hvzero
  rw [add_zero] at hlim
  have he : V 0 = ∑' n, R n :=
    tendsto_nhds_unique tendsto_const_nhds (hlim.congr fun n => (hpartial n).symm)
  rw [show F t = V 0 by simp [V, convPow_zero, lintegral_dirac' _ hFt],
    he, renewalMeasure, lintegral_sum_measure]


end GrowthFragmentationMartingales.N22
