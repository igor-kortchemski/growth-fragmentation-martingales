/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C35.PerpetuityRenewal
public import GrowthFragmentationMartingales.Proofs.C35.CramerTilt
public import GrowthFragmentationMartingales.Proofs.DriverLLN.Safety
public import Mathlib.MeasureTheory.Integral.Layercake

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.N22

open N13 BGW.Skorokhod DriverLLN
open PlanarMapsGrowthFragmentations (clock)

variable {Qm Qp : Measure ZeroDriver} {c cm cp : Characteristics} {wm wp : ℝ}

/-- The scaled endpoint of a canonical spine sampled at independent exponential time. -/
noncomputable def sampledIncrementLaw (Q : Measure ZeroDriver) (γ a : ℝ) : Measure ℝ :=
  (Q.prod (switchTimeLaw a)).map (fun p => γ * p.1.1.1 p.2)

private theorem measurable_sampledIncrement (γ : ℝ) :
    Measurable (fun p : ZeroDriver × ℝ≥0 => γ * p.1.1.1 p.2) :=
  (DLoc.measurable_eval₂.comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)).const_mul γ

theorem isProbabilityMeasure_sampledIncrementLaw {Q : Measure ZeroDriver} [IsProbabilityMeasure Q]
    (γ : ℝ) {a : ℝ} (ha : a < 0) : IsProbabilityMeasure (sampledIncrementLaw Q γ a) := by
  let _ := isProbabilityMeasure_switchTimeLaw ha
  exact (Measure.isProbabilityMeasure_map_iff (measurable_sampledIncrement γ).aemeasurable).2
    inferInstance

theorem map_spineCutLaw_fst {Q : Measure ZeroDriver} {d : Characteristics}
    (h : IsDriver d (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    (α : ℝ) {a : ℝ} (ha : a < 0) :
    (spineCutLaw Q α a).map Prod.fst = sampledIncrementLaw Q (-α) a := by
  let _ := h.isProbabilityMeasure
  let _ := isProbabilityMeasure_switchTimeLaw ha
  rw [spineCutLaw, Measure.map_map measurable_fst (measurable_spineCutData h α), sampledIncrementLaw]
  let f (p : ZeroDriver × ℝ≥0) := -α * p.1.1.1 p.2
  change Measure.map (f ∘ Prod.swap) ((switchTimeLaw a).prod Q) = _
  rw [← Measure.prod_swap (μ := Q) (ν := switchTimeLaw a),
    Measure.map_map ((measurable_sampledIncrement (-α)).comp measurable_swap) measurable_swap]
  rfl

/-- In the finite-lifetime lower-spine regime, weighting the log multiplier by its
Cramér exponential gives the scaled upper-spine sampled law. -/
theorem tiltedLogMultiplier_eq_upper
    (hm : IsDriver cm (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Qm)
    (hp : IsDriver cp (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Qp)
    (hsm : cm.IsShiftOf c wm) (hsp : cp.IsShiftOf c wp)
    (hrm : c.kappa wm = 0) (hrp : c.kappa wp = 0) (hmp : wm ≤ wp)
    {r : ℝ} (hr : 0 < r) (hstrip : ∀ q ∈ Icc 0 r, c.kappa (q + wp) ≠ ⊤)
    {a : ℝ} (ha : a < 0) {α β : ℝ} (hβ : β * (-α) = wp - wm) :
    tiltedLogMultiplier (spineCutLaw Qm α a) β = sampledIncrementLaw Qp (-α) a := by
  rw [tiltedLogMultiplier, map_spineCutLaw_fst hm α ha]
  apply Measure.ext_of_lintegral
  intro F hF
  have hw : Measurable (fun z => expWeight (β * z)) := by unfold expWeight; fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hF, sampledIncrementLaw, sampledIncrementLaw,
    lintegral_map (hw.mul hF) (measurable_sampledIncrement (-α)),
    lintegral_map hF (measurable_sampledIncrement (-α))]
  have hf : Measurable (fun z => F (-α * z)) := hF.comp (measurable_const.mul measurable_id)
  simpa only [expWeight, Pi.mul_apply, Function.comp_apply, ← mul_assoc, hβ] using
    lintegral_sampled_spine_tilt hm hp hsm hsp hrm hrp hmp hr hstrip ha hf

/-- In the finite-lifetime upper-spine regime, weighting the log multiplier by its
Cramér exponential gives the scaled lower-spine sampled law. -/
theorem tiltedLogMultiplier_eq_lower
    (hm : IsDriver cm (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Qm)
    (hp : IsDriver cp (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Qp)
    (hsm : cm.IsShiftOf c wm) (hsp : cp.IsShiftOf c wp)
    (hrm : c.kappa wm = 0) (hrp : c.kappa wp = 0) (hmp : wm ≤ wp)
    {r : ℝ} (hr : 0 < r) (hstrip : ∀ q ∈ Icc 0 r, c.kappa (q + wp) ≠ ⊤)
    {a : ℝ} (ha : a < 0) {α β : ℝ} (hβ : β * (-α) = -(wp - wm)) :
    tiltedLogMultiplier (spineCutLaw Qp α a) β = sampledIncrementLaw Qm (-α) a := by
  rw [tiltedLogMultiplier, map_spineCutLaw_fst hp α ha]
  apply Measure.ext_of_lintegral
  intro F hF
  have hw : Measurable (fun z => expWeight (β * z)) := by unfold expWeight; fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hF, sampledIncrementLaw, sampledIncrementLaw,
    lintegral_map (hw.mul hF) (measurable_sampledIncrement (-α)),
    lintegral_map hF (measurable_sampledIncrement (-α))]
  have hf : Measurable (fun z => F (-α * z)) := hF.comp (measurable_const.mul measurable_id)
  simpa only [expWeight, Pi.mul_apply, Function.comp_apply, ← mul_assoc, hβ] using
    lintegral_sampled_spine_tilt_reverse hm hp hsm hsp hrm hrp hmp hr hstrip ha hf

/-- Non-arithmeticity of an exponentially sampled spine is preserved by nonzero scaling. -/
theorem sampledIncrementLaw_nonArithmetic {Q : Measure ZeroDriver} {d : Characteristics}
    (h : IsDriver d (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    (hnon : ¬ IsLatticeProcess (fun f : ZeroDriver => f.1.1) Q)
    {γ a : ℝ} (hγ : γ ≠ 0) (ha : a < 0) (b : ℝ) (hb : 0 < b) :
    0 < sampledIncrementLaw Q γ a (range fun k : ℤ => (k : ℝ) * b)ᶜ := by
  let S (d : ℝ) := range fun k : ℤ => (k : ℝ) * d
  let z (p : ZeroDriver × ℝ≥0) := p.1.1.1 p.2
  have hm : Measurable z := DLoc.measurable_eval₂.comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  have he (x : ℝ) : γ * x ∈ S b ↔ x ∈ S (b / |γ|) := by
    rcases lt_or_gt_of_ne hγ with hneg | hpos
    · rw [abs_of_neg hneg]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨-k, ?_⟩
        push_cast
        field_simp [hγ]
        linarith
      · rintro ⟨k, hk⟩
        refine ⟨-k, ?_⟩
        push_cast
        field_simp [hγ] at hk
        linarith
    · rw [abs_of_pos hpos]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨k, ?_⟩
        field_simp [hγ]
        linarith
      · rintro ⟨k, hk⟩
        refine ⟨k, ?_⟩
        field_simp [hγ] at hk
        linarith
  have hset (d : ℝ) : MeasurableSet (S d) := (countable_range _).measurableSet
  have hpos := sampledDriver_compl_lattice_pos h hnon ha (div_pos hb (abs_pos.mpr hγ))
  change 0 < sampledIncrementLaw Q γ a (S b)ᶜ
  rw [sampledIncrementLaw, Measure.map_apply (measurable_sampledIncrement γ) (hset b).compl]
  rw [Measure.map_apply hm (hset (b / |γ|)).compl] at hpos
  have hs : (fun p : ZeroDriver × ℝ≥0 => γ * p.1.1.1 p.2) ⁻¹' (S b)ᶜ =
      z ⁻¹' (S (b / |γ|))ᶜ := Set.ext fun p => not_congr (he (z p))
  rwa [hs]

/-- At every strictly positive time, a negative Laplace exponent gives a strict
exponential-moment contraction. It remains strict after exponential sampling. -/
theorem lintegral_sampled_exp_lt_one {Q : Measure ZeroDriver} {d : Characteristics}
    (h : IsDriver d (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    (hk : d.killing = 0) {q a : ℝ} (hq : 0 ≤ q) (hfin : d.Psi q ≠ ⊤)
    (hneg : (d.Psi q).toReal < 0) (ha : a < 0) :
    (∫⁻ y, expWeight y ∂sampledIncrementLaw Q q a) < 1 := by
  let _ := h.isProbabilityMeasure
  let _ := isProbabilityMeasure_switchTimeLaw ha
  have hE : Measurable expWeight := Real.measurable_exp.ennreal_ofReal
  have hf (s : ℝ≥0) : (∫⁻ f : ZeroDriver, expWeight (q * f.1.1 s) ∂Q) =
      expWeight (s * (d.Psi q).toReal) := by
    unfold expWeight
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_exp_marginal d (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q h hk s hq hfin)
      (ae_of_all _ fun _ => Real.exp_nonneg _)]
    congr 1
    exact mgf_marginal d (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q h hk s hq hfin
  have hme : Measurable (fun p : ZeroDriver × ℝ≥0 => expWeight (q * p.1.1.1 p.2)) :=
    hE.comp (measurable_sampledIncrement q)
  rw [sampledIncrementLaw, lintegral_map hE (measurable_sampledIncrement q),
    lintegral_prod_symm _ hme.aemeasurable]
  simp_rw [hf]
  let F (s : ℝ≥0) := expWeight (s * (d.Psi q).toReal)
  have hF : Measurable F := hE.comp (show Measurable (fun s : ℝ≥0 => (s : ℝ) * (d.Psi q).toReal) by fun_prop)
  have hpos : ∀ᵐ s ∂switchTimeLaw a, 0 < s := by
    have he : switchTimeLaw a (Ioi 0) = 1 := by rw [switchTimeLaw_Ioi ha]; simp
    rw [← mem_ae_iff_prob_eq_one measurableSet_Ioi] at he
    exact he
  have hlt : ∀ᵐ s ∂switchTimeLaw a, F s < 1 := hpos.mono fun s hs =>
    ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (by exact_mod_cast hs) hneg))
  have hs : (∫⁻ s, F s ∂switchTimeLaw a) + ∫⁻ s, 1 - F s ∂switchTimeLaw a = 1 := by
    rw [← lintegral_add_left hF]
    calc
      _ = ∫⁻ _ : ℝ≥0, (1 : ℝ≥0∞) ∂switchTimeLaw a :=
        lintegral_congr_ae (hlt.mono fun _ hy => add_tsub_cancel_of_le hy.le)
      _ = 1 := by simp
  change (∫⁻ s, F s ∂switchTimeLaw a) < 1
  refine lt_of_le_of_ne (le_self_add.trans_eq hs) fun hzero => ?_
  have hsub : (∫⁻ s, 1 - F s ∂switchTimeLaw a) = 0 := by
    apply (ENNReal.add_right_inj ENNReal.one_ne_top).mp
    simpa only [hzero, add_zero] using hs
  have hh := (lintegral_eq_zero_iff (measurable_const.sub hF)).mp hsub
  exact ((hlt.and hh).mono (fun _ hy => (tsub_pos_of_lt hy.1).ne' hy.2)).exists.choose_spec


private theorem lintegral_switchTime_coe_ne_top {a : ℝ} (ha : a < 0) :
    (∫⁻ s : ℝ≥0, ENNReal.ofReal (s : ℝ) ∂switchTimeLaw a) < ⊤ := by
  have hm : Measurable (fun s : ℝ≥0 => (s : ℝ)) := measurable_subtype_coe
  have heq := lintegral_eq_lintegral_meas_lt (switchTimeLaw a)
    (ae_of_all _ fun s : ℝ≥0 => s.coe_nonneg) hm.aemeasurable
  rw [heq]
  have he (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      {s : ℝ≥0 | t < (s : ℝ)} = Ioi t.toNNReal := by
    ext s
    change t < (s : ℝ) ↔ t.toNNReal < s
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ht.le]
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (a * t)) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro t ht
      change switchTimeLaw a {s : ℝ≥0 | t < (s : ℝ)} = _
      rw [he t ht, switchTimeLaw_Ioi ha, Real.coe_toNNReal _ ht.le, mul_comm]
    _ < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi ha 0)
        (ae_of_all _ fun _ => Real.exp_nonneg _)]
      exact ENNReal.ofReal_lt_top

/-- The exponentially sampled increment has finite first absolute moment whenever
the unkilled driver has a finite right derivative of its exponent. -/
theorem integrable_sampledIncrementLaw {Q : Measure ZeroDriver} {d : Characteristics}
    (h : IsDriver d (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    (hk : d.killing = 0) (hz : d.Psi 0 = 0) {m : ℝ}
    (hm : HasDerivWithinAt (fun q => (d.Psi q).toReal) m (Ici 0) 0)
    {r : ℝ} (hr : 0 < r) (hfin : ∀ q ∈ Ioo 0 r, d.Psi q ≠ ⊤)
    (γ : ℝ) {a : ℝ} (ha : a < 0) :
    Integrable id (sampledIncrementLaw Q γ a) := by
  let η (f : ZeroDriver) := f.1.1
  let l (_ : ZeroDriver) : ℝ≥0∞ := ⊤
  let p := r / 2
  have hp : 0 < p := half_pos hr
  have hfp := hfin p ⟨hp, half_lt_self hr⟩
  have hnear : ∀ᶠ q in 𝓝[>] 0, d.Psi q ≠ ⊤ :=
    (nhdsGT_basis (0 : ℝ)).mem_iff.mpr ⟨r, hr, hfin⟩
  let _ := h.isProbabilityMeasure
  let _ := isProbabilityMeasure_switchTimeLaw ha
  have hInt (s : ℝ≥0) : Integrable (fun f => η f s) Q :=
    (integrable_marginal_and_integral_eq d η l Q h hk hz hp hfp hm hnear s).1
  obtain ⟨B, hB, hbound⟩ := exists_uniform_integral_norm_bound d η Q h hk hz hp hfp hm hnear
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
  have hle (n : ℕ) (s : ℝ≥0) (hs : s ≤ (n : ℝ≥0) + 1) : E s ≤ ((n : ℝ) + 1) * B := by
    induction n generalizing s with
    | zero => simpa [E] using hbound s (by simpa using hs)
    | succ n ih =>
      by_cases hsmall : s ≤ 1
      · exact (hbound s hsmall).trans (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n])
      · have hbig : 1 ≤ s := (lt_of_not_ge hsmall).le
        have hred : s - 1 ≤ (n : ℝ≥0) + 1 := by
          apply (tsub_le_iff_right).mpr
          simpa only [Nat.cast_succ, add_assoc] using hs
        have hsum : E s ≤ E (1 : ℝ≥0) + E (s - 1) := by
          have he := hsub 1 (s - 1)
          rwa [add_comm 1, tsub_add_cancel_of_le hbig] at he
        exact hsum.trans (by
          have he := add_le_add (hbound 1 le_rfl) (ih _ hred)
          push_cast
          linarith)
  have hall (s : ℝ≥0) : E s ≤ B * ((s : ℝ) + 1) := by
    let n := ⌊(s : ℝ)⌋₊
    have hsn : s ≤ (n : ℝ≥0) + 1 := by
      exact_mod_cast (Nat.lt_floor_add_one (s : ℝ)).le
    have hn : (n : ℝ) ≤ s := Nat.floor_le s.coe_nonneg
    exact (hle n s hsn).trans (by nlinarith)
  have htest : Measurable (fun p : ZeroDriver × ℝ≥0 =>
      ENNReal.ofReal ‖γ * η p.1 p.2‖) :=
    (measurable_sampledIncrement γ).norm.ennreal_ofReal
  refine ⟨measurable_id.aestronglyMeasurable, (hasFiniteIntegral_iff_norm id).mpr ?_⟩
  change (∫⁻ x, ENNReal.ofReal ‖x‖ ∂sampledIncrementLaw Q γ a) < ⊤
  have hnorm : Measurable (fun x : ℝ => ENNReal.ofReal ‖x‖) := measurable_id.norm.ennreal_ofReal
  rw [sampledIncrementLaw, lintegral_map hnorm
    (measurable_sampledIncrement γ), lintegral_prod_symm _ htest.aemeasurable]
  have hrow (s : ℝ≥0) :
      (∫⁻ f : ZeroDriver, ENNReal.ofReal ‖γ * η f s‖ ∂Q) ≤
        ENNReal.ofReal (‖γ‖ * B) * (ENNReal.ofReal (s : ℝ) + 1) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((hInt s).const_mul γ).norm
      (ae_of_all _ fun _ => norm_nonneg _)]
    simp_rw [norm_mul, integral_const_mul]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add s.coe_nonneg zero_le_one,
      ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) hB.le)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_left (hall s) (norm_nonneg γ)])
  refine lt_of_le_of_lt (lintegral_mono hrow) ?_
  rw [lintegral_const_mul, lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨lintegral_switchTime_coe_ne_top ha, ENNReal.one_lt_top⟩)
  · fun_prop


/-- A nonconstant log multiplier with a Cramér moment has strictly subunit moments
at all intervening positive exponents. -/
theorem lintegral_expWeight_lt_one_between {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {β p : ℝ} (hp : 0 < p) (hpβ : p < β)
    (hβ : (∫⁻ y, expWeight (β * y) ∂ν) = 1) (hnonzero : 0 < ν {y | y ≠ 0}) :
    (∫⁻ y, expWeight (p * y) ∂ν) < 1 := by
  let u := p / β
  have hβp : 0 < β := hp.trans hpβ
  have hu : 0 < u := div_pos hp hβp
  have hu1 : u < 1 := (div_lt_one hβp).mpr hpβ
  let A (y : ℝ) := u * Real.exp (β * y) + (1 - u)
  let E (y : ℝ) := Real.exp (p * y)
  let R (y : ℝ) := A y - E y
  have he (y : ℝ) : Real.exp (β * y) ^ u = E y := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    dsimp [u]
    field_simp [hβp.ne']
  have hcoal (y : ℝ) : E y ≤ A y := by
    have hh := Real.geom_mean_le_arith_mean2_weighted hu.le (sub_nonneg.mpr hu1.le)
      (Real.exp_nonneg (β * y)) (zero_le_one : (0 : ℝ) ≤ 1) (show u + (1 - u) = 1 by ring)
    simpa only [he y, Real.one_rpow, mul_one] using hh
  have hstrict {y : ℝ} (hy : y ≠ 0) : E y < A y := by
    have hh := (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos hu (sub_pos.mpr hu1)
      (Real.exp_nonneg (β * y)) (zero_le_one : (0 : ℝ) ≤ 1)
      (show u + (1 - u) = 1 by ring)).2 (fun he' =>
        hy ((mul_eq_zero.mp (Real.exp_injective (he'.trans Real.exp_zero.symm))).resolve_left hβp.ne'))
    simpa only [he y, Real.one_rpow, mul_one] using hh
  have hIm : Integrable (fun y : ℝ => Real.exp (β * y)) ν := by
    refine ⟨(by fun_prop), (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => Real.exp_nonneg _)).mpr ?_⟩
    change (∫⁻ y, expWeight (β * y) ∂ν) < ⊤
    rw [hβ]
    exact ENNReal.one_lt_top
  have hA : Integrable A ν := hIm.const_mul u |>.add (integrable_const (1 - u))
  have hE : Integrable E ν := hA.mono' (by dsimp [E]; fun_prop)
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]; exact hcoal y)
  have hR : Integrable R ν := hA.sub hE
  have hR0 (y : ℝ) : 0 ≤ R y := sub_nonneg.mpr (hcoal y)
  have hRpos : 0 < ∫ y, R y ∂ν := by
    rw [integral_pos_iff_support_of_nonneg hR0 hR]
    exact hnonzero.trans_le (measure_mono fun y hy => (sub_pos.mpr (hstrict hy)).ne')
  have hIm' : (∫ y : ℝ, Real.exp (β * y) ∂ν) = 1 := by
    have hh := ofReal_integral_eq_lintegral_ofReal hIm (ae_of_all _ fun _ => Real.exp_nonneg _)
    change ENNReal.ofReal (∫ y : ℝ, Real.exp (β * y) ∂ν) = ∫⁻ y, expWeight (β * y) ∂ν at hh
    rw [hβ] at hh
    exact ENNReal.ofReal_eq_one.mp hh
  have hA' : (∫ y, A y ∂ν) = 1 := by
    change (∫ y, u * Real.exp (β * y) + (1 - u) ∂ν) = 1
    rw [integral_add (hIm.const_mul u) (integrable_const (1 - u)), integral_const_mul, hIm',
      integral_const]
    simp
  have hE' : (∫ y, E y ∂ν) < 1 := by
    change 0 < ∫ y, A y - E y ∂ν at hRpos
    rw [integral_sub hA hE, hA'] at hRpos
    exact sub_pos.mp hRpos
  unfold expWeight
  rw [← ofReal_integral_eq_lintegral_ofReal hE (ae_of_all _ fun _ => Real.exp_nonneg _)]
  exact ENNReal.ofReal_lt_one.mpr hE'

/-- The subcritical Cramér moment gives the contraction for the tilted renewal walk. -/
theorem tiltedLogMultiplier_contraction (M : Measure (ℝ × ℝ≥0∞)) [IsProbabilityMeasure M]
    {β b : ℝ} (hb : 0 < b) (hbβ : b < β)
    (hβ : IsProbabilityMeasure (tiltedLogMultiplier M β))
    (hnonzero : 0 < (M.map Prod.fst) {z | z ≠ 0}) :
    (∫⁻ z, lowerTailWeight b z ∂tiltedLogMultiplier M β) < 1 := by
  let P := M.map Prod.fst
  let _ : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  let _ := hβ
  have hW : Measurable (fun z => expWeight (β * z)) := by unfold expWeight; fun_prop
  have hm : (∫⁻ z, expWeight (β * z) ∂P) = 1 := by
    have he := withDensity_apply (μ := P) (fun z => expWeight (β * z)) MeasurableSet.univ
    rw [Measure.restrict_univ] at he
    rw [← he]
    exact measure_univ (μ := tiltedLogMultiplier M β)
  rw [tiltedLogMultiplier, lintegral_withDensity_eq_lintegral_mul _ hW (measurable_lowerTailWeight b)]
  have he (z : ℝ) : expWeight (β * z) * lowerTailWeight b z = expWeight ((β - b) * z) := by
    unfold expWeight lowerTailWeight
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  change (∫⁻ z, expWeight (β * z) * lowerTailWeight b z ∂P) < 1
  simp_rw [he]
  exact lintegral_expWeight_lt_one_between (sub_pos.mpr hbβ) (by linarith) hm hnonzero


end GrowthFragmentationMartingales.N22
