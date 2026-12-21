/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C35.OneSidedMaximum

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.N22

open N5 N13 DriverLLN BGW.Skorokhod BGW.StableTrees BGW.Probability
open PlanarMapsGrowthFragmentations (clock)

/-- The first absolute moment of a driver with a finite right derivative grows
at most linearly in the horizon. -/
theorem exists_linear_marginal_norm_bound {Q : Measure ZeroDriver} {d : Characteristics}
    (h : IsDriver d (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    (hk : d.killing = 0) (hz : d.Psi 0 = 0) {m r : ℝ}
    (hD : HasDerivWithinAt (fun q => (d.Psi q).toReal) m (Ici 0) 0)
    (hr : 0 < r) (hfin : ∀ q ∈ Ioo 0 r, d.Psi q ≠ ⊤) :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℝ≥0, Integrable (fun f : ZeroDriver => f.1.1 s) Q ∧
      (∫ f : ZeroDriver, ‖f.1.1 s‖ ∂Q) ≤ B * ((s : ℝ) + 1) := by
  let η (f : ZeroDriver) := f.1.1
  let l (_ : ZeroDriver) : ℝ≥0∞ := ⊤
  let p := r / 2
  have hp : 0 < p := half_pos hr
  have hfp := hfin p ⟨hp, half_lt_self hr⟩
  have hnear : ∀ᶠ q in 𝓝[>] 0, d.Psi q ≠ ⊤ :=
    (nhdsGT_basis (0 : ℝ)).mem_iff.mpr ⟨r, hr, hfin⟩
  have hInt (s : ℝ≥0) : Integrable (fun f => η f s) Q :=
    (integrable_marginal_and_integral_eq d η l Q h hk hz hp hfp hD hnear s).1
  obtain ⟨B, hB, hunit⟩ := exists_uniform_integral_norm_bound d η Q h hk hz hp hfp hD hnear
  let E (s : ℝ≥0) := ∫ f, ‖η f s‖ ∂Q
  have hsub (s t : ℝ≥0) : E (s + t) ≤ E s + E t := by
    have hid := identDistrib_increment d η l Q h hk hr hfin
      (s := s) (t := s + t) (le_self_add : s ≤ s + t)
    rw [add_tsub_cancel_left] at hid
    have he := (hid.comp (measurable_norm : Measurable (fun x : ℝ => ‖x‖))).integral_eq
    have hi : Integrable (fun f => ‖η f (s + t) - η f s‖) Q :=
      ((hInt (s + t)).sub (hInt s)).norm
    calc
      _ ≤ ∫ f, ‖η f s‖ + ‖η f (s + t) - η f s‖ ∂Q := by
        apply integral_mono (hInt (s + t)).norm ((hInt s).norm.add hi)
        intro f
        simpa [add_comm, sub_add_cancel] using norm_add_le (η f (s + t) - η f s) (η f s)
      _ = _ := by rw [integral_add (hInt s).norm hi]; exact congrArg (E s + ·) he
  have hn (n : ℕ) : E n ≤ (n : ℝ) * B := by
    induction n with
    | zero => simp [E, η, h.zero]
    | succ n ih =>
      push_cast
      exact (hsub n 1).trans (by
        have hv := add_le_add ih (hunit 1 le_rfl)
        simpa only [add_mul, one_mul] using hv)
  refine ⟨B, hB, fun s => ⟨hInt s, ?_⟩⟩
  let n := ⌊(s : ℝ)⌋₊
  have hns : (n : ℝ≥0) ≤ s := by exact_mod_cast Nat.floor_le s.coe_nonneg
  have hsn : s ≤ (n : ℝ≥0) + 1 := by exact_mod_cast (Nat.lt_floor_add_one (s : ℝ)).le
  have hrem : s - n ≤ 1 := tsub_le_iff_right.mpr (by simpa only [add_comm] using hsn)
  calc
    E s = E ((n : ℝ≥0) + (s - n)) := by rw [add_tsub_cancel_of_le hns]
    _ ≤ E n + E (s - n) := hsub n _
    _ ≤ (n : ℝ) * B + B := add_le_add (hn n) (hunit _ hrem)
    _ ≤ B * ((s : ℝ) + 1) := by
      have hh : (n : ℝ) ≤ s := by exact_mod_cast hns
      nlinarith

/-- A linearly growing first moment yields safe remainders for the first-crossing bound. -/
theorem exists_linear_oneSided_safe {Q : Measure ZeroDriver} {d : Characteristics}
    (h : IsDriver d (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    (hk : d.killing = 0) (hz : d.Psi 0 = 0) {m r : ℝ}
    (hD : HasDerivWithinAt (fun q => (d.Psi q).toReal) m (Ici 0) 0)
    (hr : 0 < r) (hfin : ∀ q ∈ Ioo 0 r, d.Psi q ≠ ⊤) (γ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s t : ℝ≥0), t ≤ s → (1 / 2 : ℝ≥0∞) ≤
      Q {f | -(C * ((s : ℝ) + 1)) ≤ γ * f.1.1 t} := by
  let _ := h.isProbabilityMeasure
  obtain ⟨B, hB, hbound⟩ := exists_linear_marginal_norm_bound h hk hz hD hr hfin
  let C := 2 * (‖γ‖ + 1) * B
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun s t hts => ?_⟩
  let R := C * ((s : ℝ) + 1)
  have hR : 0 < R := by dsimp [R]; positivity
  let X (f : ZeroDriver) := γ * f.1.1 t
  have hX : Measurable X := (h.measurable t).const_mul γ
  have hi : Integrable X Q := ((hbound t).1).const_mul γ
  have hmean : (∫ f, ‖X f‖ ∂Q) ≤ R / 2 := by
    simp only [X, norm_mul, integral_const_mul]
    have ht : (t : ℝ) ≤ s := by exact_mod_cast hts
    have hBt : B * ((t : ℝ) + 1) ≤ B * ((s : ℝ) + 1) := by gcongr
    have H := mul_le_mul_of_nonneg_left ((hbound t).2.trans hBt) (norm_nonneg γ)
    have haux : ‖γ‖ * (B * ((s : ℝ) + 1)) ≤ R / 2 := by
      dsimp [R, C]
      nlinarith [mul_nonneg hB.le (show 0 ≤ (s : ℝ) + 1 by positivity)]
    exact H.trans haux
  have htail : Q.real {f | R < |X f|} ≤ 1 / 2 := by
    calc
      _ ≤ R⁻¹ * ∫ f, ‖X f‖ ∂Q := measureReal_abs_tail_le_integral_norm hX hi hR
      _ ≤ R⁻¹ * (R / 2) := mul_le_mul_of_nonneg_left hmean (inv_nonneg.mpr hR.le)
      _ = _ := by field_simp
  have hm : MeasurableSet {f | R < |X f|} := measurableSet_lt measurable_const (by simpa only [Real.norm_eq_abs] using hX.norm)
  have hs : (1 / 2 : ℝ) ≤ Q.real {f | R < |X f|}ᶜ := by
    rw [measureReal_compl hm, show Q.real univ = 1 by simp]
    linarith
  have hl : (1 / 2 : ℝ≥0∞) ≤ Q {f | R < |X f|}ᶜ := by
    apply (ENNReal.toReal_le_toReal (by norm_num) (measure_ne_top _ _)).mp
    simpa [measureReal_def] using hs
  refine hl.trans (measure_mono ?_)
  intro f hf
  change ¬ R < |X f| at hf
  change -R ≤ X f
  linarith [(abs_le.mp (le_of_not_gt hf)).1]

/-- At the faster exponential cut, an exponential weight in the horizon changes
the rate back to one. -/
theorem lintegral_switchTimeLaw_mul_exp {C : ℝ}
    {G : ℝ≥0 → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ s, expWeight (C * s) * G s ∂switchTimeLaw (-(C + 1))) =
      ENNReal.ofReal (C + 1) * ∫⁻ s, G s ∂switchTimeLaw (-1) := by
  let μ := BGW.Probability.lebNN.restrict (Ioi 0)
  have hm (a : ℝ) : Measurable (fun s : ℝ≥0 => ENNReal.ofReal (-a) * expWeight (s * a)) :=
    measurable_const.mul ((show Measurable (fun s : ℝ≥0 => (s : ℝ) * a) by fun_prop).exp.ennreal_ofReal)
  have hw : Measurable (fun s : ℝ≥0 => expWeight (C * s)) := by unfold expWeight; fun_prop
  let W (a : ℝ) (s : ℝ≥0) := ENNReal.ofReal (-a) * expWeight (s * a)
  change (∫⁻ s, expWeight (C * s) * G s ∂μ.withDensity (W (-(C + 1)))) =
    ENNReal.ofReal (C + 1) * ∫⁻ s, G s ∂μ.withDensity (W (-1))
  rw [lintegral_withDensity_eq_lintegral_mul μ
      (f := W (-(C + 1))) (g := fun s => expWeight (C * s) * G s) (hm _) (hw.mul hG),
    lintegral_withDensity_eq_lintegral_mul μ (f := W (-1)) (hm _) hG]
  simp only [Pi.mul_apply]
  rw [← lintegral_const_mul _ (f := fun s => W (-1) s * G s) ((hm _).mul hG)]
  apply lintegral_congr
  intro s
  have hs : (s : ℝ) * -(C + 1) + C * s = s * (-1) := by ring
  have he : expWeight (s * -(C + 1)) * expWeight (C * s) = expWeight (s * (-1)) := by
    unfold expWeight
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, hs]
  simp only [W, neg_neg, ENNReal.ofReal_one, one_mul]
  rw [← he]
  ac_rfl

/-- For any positive Cramér power, the clock at a sufficiently fast exponential
cut has a finite critical moment. -/
theorem exists_spineCutLaw_clock_rpow_lt_top {Q : Measure ZeroDriver} {d : Characteristics}
    (h : IsDriver d (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    (hk : d.killing = 0) (hz : d.Psi 0 = 0) {m r : ℝ}
    (hD : HasDerivWithinAt (fun q => (d.Psi q).toReal) m (Ici 0) 0)
    (hr : 0 < r) (hfin : ∀ q ∈ Ioo 0 r, d.Psi q ≠ ⊤) {α β : ℝ}
    (hβ : 0 < β)
    (hcrit : ∀ s : ℝ≥0, (∫⁻ f : ZeroDriver, expWeight (β * (-α * f.1.1 s)) ∂Q) = 1) :
    ∃ a : ℝ, a < 0 ∧ (∫⁻ z, z.2 ^ β ∂spineCutLaw Q α a) < ⊤ := by
  let _ := h.isProbabilityMeasure
  let γ := β * -α
  obtain ⟨C, hC, hsafe⟩ := exists_linear_oneSided_safe h hk hz hD hr hfin γ
  let a := -(C + 1)
  have ha : a < 0 := by dsimp [a]; linarith
  let _ := isProbabilityMeasure_switchTimeLaw ha
  have hpath (s : ℝ≥0) (f : ZeroDriver) : clock (-α) f.1.1 s ^ β ≤
      (s : ℝ≥0∞) ^ β * expWeight (supRunning (scaledDriverPath γ f) s) := by
    let U := supRunning (scaledDriverPath γ f) s
    have hclock : clock (-α) f.1.1 s ≤ (s : ℝ≥0∞) * expWeight (U / β) := by
      change (∫⁻ t in Ioc (0 : ℝ) (s : ℝ), expWeight (-α * f.1.1 t.toNNReal)) ≤ _
      have hvol : volume (Ioc (0 : ℝ) (s : ℝ)) = (s : ℝ≥0∞) := by simp
      calc
        _ ≤ ∫⁻ _ in Ioc (0 : ℝ) (s : ℝ), expWeight (U / β) := by
          apply setLIntegral_mono' measurableSet_Ioc
          intro t ht
          have ht' : t.toNNReal ≤ s := (Real.toNNReal_le_iff_le_coe).mpr ht.2
          have hu := eval_le_supRunning (scaledDriverPath γ f) ht'
          rw [scaledDriverPath_apply] at hu
          have hu' : (-α * f.1.1 t.toNNReal) * β ≤ U := by
            dsimp [γ] at hu
            calc
              _ = β * -α * f.1.1 t.toNNReal := by ring
              _ ≤ _ := hu
          unfold expWeight
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            ((le_div_iff₀ hβ).mpr hu'))
        _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ, hvol, mul_comm]
    have H := ENNReal.rpow_le_rpow hclock hβ.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hβ.le] at H
    have he : expWeight (U / β) ^ β = expWeight U := by
      unfold expWeight
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, div_mul_cancel₀ _ hβ.ne']
    rw [he] at H
    exact H
  have hrow (s : ℝ≥0) : (∫⁻ f : ZeroDriver, clock (-α) f.1.1 s ^ β ∂Q) ≤
      (2 * expWeight C) * (expWeight (C * s) * (s : ℝ≥0∞) ^ β) := by
    have hmax := lintegral_expWeight_supRunning_le h γ s (C * ((s : ℝ) + 1)) (hsafe s)
    have hcrit' : (∫⁻ f : ZeroDriver, expWeight (γ * f.1.1 s) ∂Q) = 1 := by
      simpa only [γ, mul_assoc] using hcrit s
    rw [hcrit', mul_one] at hmax
    have hm : Measurable (fun f => expWeight (supRunning (scaledDriverPath γ f) s)) :=
      ((measurable_supRunning s).comp (measurable_scaledDriverPath γ)).exp.ennreal_ofReal
    calc
      _ ≤ ∫⁻ f, (s : ℝ≥0∞) ^ β * expWeight (supRunning (scaledDriverPath γ f) s) ∂Q :=
        lintegral_mono (hpath s)
      _ ≤ (s : ℝ≥0∞) ^ β * (2 * expWeight (C * ((s : ℝ) + 1))) := by
        rw [lintegral_const_mul _ hm]
        exact mul_le_mul_right hmax _
      _ = _ := by
        have hs : expWeight (C * ((s : ℝ) + 1)) = expWeight (C * s) * expWeight C := by
          unfold expWeight
          rw [mul_add, mul_one, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
        rw [hs]
        ac_rfl
  refine ⟨a, ha, ?_⟩
  have hm := measurable_spineCutData h α
  rw [spineCutLaw, lintegral_map (measurable_snd.pow_const β) hm]
  rw [lintegral_prod (fun p : ℝ≥0 × ZeroDriver => clock (-α) p.2.1.1 p.1 ^ β)
    (hm.snd.pow_const β).aemeasurable]
  refine (lintegral_mono hrow).trans_lt ?_
  have hG : Measurable (fun s : ℝ≥0 => (s : ℝ≥0∞) ^ β) := measurable_coe_nnreal_ennreal.pow_const β
  have hw : Measurable (fun s : ℝ≥0 => expWeight (C * s)) := by unfold expWeight; fun_prop
  rw [lintegral_const_mul _ (f := fun s : ℝ≥0 => expWeight (C * s) * (s : ℝ≥0∞) ^ β)
    (hw.mul hG)]
  change (2 * expWeight C) * (∫⁻ s : ℝ≥0, expWeight (C * s) * (s : ℝ≥0∞) ^ β
    ∂switchTimeLaw (-(C + 1))) < ⊤
  rw [lintegral_switchTimeLaw_mul_exp (C := C) hG]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lintegral_switchTimeLaw_rpow_lt_top (by norm_num) hβ))

end GrowthFragmentationMartingales.N22
