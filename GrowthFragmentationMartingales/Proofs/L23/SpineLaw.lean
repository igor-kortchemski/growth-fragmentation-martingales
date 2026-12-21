/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L23.LimitMoments
public import Mathlib.MeasureTheory.Measure.WithDensity

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Probability
open PlanarMapsGrowthFragmentations.Xi (jumpTimes signedJump)

namespace GrowthFragmentationMartingales.N19

open N5 N6 N2Shift

/-- The annealed measure of log weights, tilted by the indicated power of the weight. -/
noncomputable def tiltedLogWeights {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (a : ι → Ω → ℝ≥0∞) (r : ℝ) : Measure ℝ :=
  Measure.sum (fun j => (μ.withDensity fun w => a j w ^ r).map
    (fun w => Real.log (a j w).toReal))

theorem lintegral_tiltedLogWeights {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} {a : ι → Ω → ℝ≥0∞} (ha : ∀ j, Measurable (a j)) (r : ℝ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂tiltedLogWeights μ a r) =
      ∫⁻ w, ∑' j, a j w ^ r * f (Real.log (a j w).toReal) ∂μ := by
  unfold tiltedLogWeights
  rw [lintegral_sum_measure]
  have hlog (j : ι) : Measurable (fun w => Real.log (a j w).toReal) :=
    (ha j).ennreal_toReal.log
  have he (j : ι) :
      (∫⁻ y, f y ∂(μ.withDensity fun w => a j w ^ r).map
        (fun w => Real.log (a j w).toReal)) =
        ∫⁻ w, a j w ^ r * f (Real.log (a j w).toReal) ∂μ := by
    rw [lintegral_map hf (hlog j)]
    exact lintegral_withDensity_eq_lintegral_mul μ ((ha j).pow_const _) (hf.comp (hlog j))
  simp_rw [he]
  exact (lintegral_tsum (f := fun j w => a j w ^ r * f (Real.log (a j w).toReal))
    (fun j => (((ha j).pow_const _).mul (hf.comp (hlog j))).aemeasurable)).symm

/-- Exponential moments of the tilted log law are Mellin moments of the original weights. -/
theorem lintegral_exp_tiltedLogWeights {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} {a : ι → Ω → ℝ≥0∞} (ha : ∀ j, Measurable (a j))
    (hfin : ∀ j w, a j w ≠ ⊤) {r t : ℝ} (hr : 0 < r) (hrt : 0 < r + t) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (t * y)) ∂tiltedLogWeights μ a r) =
      ∫⁻ w, ∑' j, a j w ^ (r + t) ∂μ := by
  rw [lintegral_tiltedLogWeights ha r (by fun_prop)]
  apply lintegral_congr
  intro w
  apply tsum_congr
  intro j
  by_cases hz : a j w = 0
  · simp [hz, ENNReal.zero_rpow_of_pos hr, ENNReal.zero_rpow_of_pos hrt]
  · have hpos := ENNReal.toReal_pos hz (hfin j w)
    have he : ENNReal.ofReal (Real.exp (t * Real.log (a j w).toReal)) = a j w ^ t := by
      rw [mul_comm t, ← Real.rpow_def_of_pos hpos, ← ENNReal.ofReal_rpow_of_pos hpos,
        ENNReal.ofReal_toReal (hfin j w)]
    rw [he, ENNReal.rpow_add _ _ hz (hfin j w)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- The increment measure for implicit renewal at the Cramér ratio. -/
@[expose] noncomputable def spineIncrementLaw (μ : Measure Ω) (ξ : Ω → Ulam → Path)
    (ζ : Ω → Ulam → ℝ≥0∞) (α q p : ℝ) : Measure ℝ :=
  tiltedLogWeights μ (fun j w => birthWeight (ξ := ξ) (ζ := ζ) α 1 q w [j]) (p / q)

theorem lintegral_exp_spineIncrementLaw (h : IsCellDriving c ξ ζ μ)
    {q p : ℝ} (hm : c.IsLowerRoot q p) (had : c.IsAdmissible p) (α : ℝ) {t : ℝ}
    (ht : 0 < p / q + t) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (t * y)) ∂spineIncrementLaw μ ξ ζ α q p) =
      ∫⁻ w, driverJumpPowerSum (p + t * q) (ξ w []) (ζ w []) ⊤ ∂μ := by
  have hp : 0 < p / q := div_pos had.2.1 hm.1
  have hf (j : ℕ) (w : Ω) : birthWeight (ξ := ξ) (ζ := ζ) α 1 q w [j] ≠ ⊤ := by
    unfold birthWeight sizeWeight
    split_ifs <;> simp
  rw [spineIncrementLaw, lintegral_exp_tiltedLogWeights
    (fun j => measurable_birthWeight h α 1 q [j]) hf hp ht]
  have he : (p / q + t) * q = p + t * q := by
    rw [add_mul, div_mul_cancel₀ _ hm.1.ne']
  exact lintegral_congr_ae (he ▸ ae_sum_daughter_birthWeight_rpow h ⟨hm.1.le, hm.2.2.1⟩ had.1 α ht)

/-- The upper-root identity normalizes the tilted increment measure. -/
theorem isProbabilityMeasure_spineIncrementLaw (h : IsCellDriving c ξ ζ μ)
    {q p : ℝ} (hm : c.IsLowerRoot q p) (had : c.IsAdmissible p) (α : ℝ) :
    IsProbabilityMeasure (spineIncrementLaw μ ξ ζ α q p) := by
  have hh := lintegral_exp_spineIncrementLaw h hm had α (t := 0)
    (by simpa using div_pos had.2.1 hm.1)
  have he := lintegral_driverJumpPowerSum_top (h.isDriver [])
    ⟨had.2.1.le, had.2.2.2.1⟩ had.1
  exact ⟨by simpa [he] using hh⟩

/-- A negative exponential moment of the tilted increment is strictly less than one. -/
theorem lintegral_exp_spineIncrementLaw_lt_one (h : IsCellDriving c ξ ζ μ)
    {q p : ℝ} (hm : c.IsLowerRoot q p) (had : c.IsAdmissible p) (α : ℝ) {t : ℝ}
    (hl : q < p + t * q) (hu : p + t * q < p) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (t * y)) ∂spineIncrementLaw μ ξ ζ α q p) < 1 := by
  have ht : 0 < p / q + t := by
    by_contra! hh
    have hh' := mul_nonpos_of_nonpos_of_nonneg hh hm.1.le
    rw [add_mul, div_mul_cancel₀ _ hm.1.ne'] at hh'
    exact (hm.1.trans hl).not_ge hh'
  rw [lintegral_exp_spineIncrementLaw h hm had α ht]
  exact lintegral_driverJumpPowerSum_lt_one (h.isDriver []) had hm hl hu

private theorem exists_right_finite_reproductionMoment (h : IsDriver c
    (fun w => ξ w []) (fun w => ζ w []) μ) {p : ℝ} (had : c.IsAdmissible p) :
    ∃ s > p, (∫⁻ w, driverJumpPowerSum s (ξ w []) (ζ w []) ⊤ ∂μ) < ⊤ := by
  obtain ⟨l, u, ⟨hl, hu⟩, hfin⟩ := mem_nhds_iff_exists_Ioo_subset.mp had.2.2.1
  obtain ⟨v, hpv, hvu⟩ := exists_between hu
  have hp0 : 0 < p := had.2.1
  have hroot : c.IsRoot p := ⟨hp0.le, had.2.2.2.1⟩
  have hΨv : c.Psi v ≠ ⊤ := (psi_ne_top_iff c v).mpr
    (largeMoment_ne_top_of_kappa_ne_top (hfin ⟨hl.trans hpv, hvu⟩))
  let a := Real.exp (c.Psi p).toReal
  let b := Real.exp (c.Psi v).toReal
  have ha : a < 1 := Real.exp_lt_one_iff.mpr (root_psi_toReal_neg hroot had.1)
  have hc : Continuous (fun t : ℝ => (1 - t) * a + t * b) := by fun_prop
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, (1 - t) * a + t * b < 1 :=
    nhdsWithin_le_nhds (hc.continuousAt.eventually (Iio_mem_nhds (by simpa using ha)))
  let : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hone : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  obtain ⟨t, ht, ht', htab⟩ := (hpos.and (hone.and hsmall)).exists
  let s := (1 - t) * p + t * v
  have hps : p < s := by dsimp [s]; nlinarith [mul_pos ht (sub_pos.mpr hpv)]
  have hsv : s < v := by
    dsimp [s]
    nlinarith [mul_pos (sub_pos.mpr ht') (sub_pos.mpr hpv)]
  have hκs : c.kappa s ≠ ⊤ := hfin ⟨hl.trans hps, hsv.trans hvu⟩
  have hΨs : c.Psi s ≠ ⊤ := (psi_ne_top_iff c s).mpr (largeMoment_ne_top_of_kappa_ne_top hκs)
  let J (q : ℝ) (w : Ω) : ℝ≥0∞ :=
    if (1 : ℝ≥0∞) < ζ w [] then ENNReal.ofReal (Real.exp (q * ξ w [] 1)) else 0
  have hJ (q : ℝ) : Measurable (J q) :=
    ((measurable_const.mul (h.measurable 1)).exp.ennreal_ofReal).ite
      (measurableSet_lt measurable_const h.measurable_lifetime) measurable_const
  have hpoint (w : Ω) : J s w ≤ ENNReal.ofReal (1 - t) * J p w + ENNReal.ofReal t * J v w := by
    by_cases hw : (1 : ℝ≥0∞) < ζ w []
    · simp only [J, hw, ite_true]
      rw [← ENNReal.ofReal_mul (sub_nonneg.mpr ht'.le), ← ENNReal.ofReal_mul ht.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hh := convexOn_exp.2
        (mem_univ (p * ξ w [] 1)) (mem_univ (v * ξ w [] 1))
        (sub_nonneg.mpr ht'.le) ht.le (sub_add_cancel 1 t)
      simpa only [smul_eq_mul, s, add_mul, mul_assoc] using hh
    · simp [J, hw]
  have hbound := lintegral_mono (μ := μ) hpoint
  have he (q : ℝ) (hq : 0 ≤ q) (hq' : c.Psi q ≠ ⊤) :
      (∫⁻ w, J q w ∂μ) = ENNReal.ofReal (Real.exp (c.Psi q).toReal) := by
    simpa [J] using lintegral_killed_exp h hq hq' 1
  rw [lintegral_add_left ((hJ p).const_mul _), lintegral_const_mul _ (hJ p),
    lintegral_const_mul _ (hJ v), he s (hp0.trans hps).le hΨs,
    he p hp0.le (root_negativeMoment hroot).1, he v (hp0.trans hpv).le hΨv] at hbound
  change _ ≤ ENNReal.ofReal (1 - t) * ENNReal.ofReal a + ENNReal.ofReal t * ENNReal.ofReal b at hbound
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr ht'.le), ← ENNReal.ofReal_mul ht.le,
    ← ENNReal.ofReal_add (by dsimp [a]; positivity) (by dsimp [b]; positivity)] at hbound
  have hΨs' : c.Psi s < 0 := by
    rw [← EReal.coe_toReal hΨs (psi_ne_bot c s)]
    exact EReal.coe_lt_coe_iff.mpr (Real.exp_lt_one_iff.mp
      (ENNReal.ofReal_lt_one.mp (hbound.trans_lt (ENNReal.ofReal_lt_one.mpr htab))))
  have hi := lintegral_cell_jumpPowerSum h (hp0.trans hps).le had.1 (x := 1) one_pos 0
  simp_rw [jumpPowerSum_top_eq_driver (h.cadlag _) one_pos, Real.one_rpow, ENNReal.ofReal_one,
    one_mul] at hi
  rw [ite_eq_left ⟨hΨs', hκs⟩] at hi
  exact ⟨s, hps, hi ▸ ENNReal.ofReal_lt_top⟩

/-- The tilted increment law has exponential moments on both sides of zero. -/
theorem exists_two_sided_exp_spineIncrementLaw (h : IsCellDriving c ξ ζ μ)
    {q p : ℝ} (hm : c.IsLowerRoot q p) (had : c.IsAdmissible p) (α : ℝ) :
    ∃ tNeg tPos : ℝ, tNeg < 0 ∧ 0 < tPos ∧
      (∫⁻ y, ENNReal.ofReal (Real.exp (tNeg * y)) ∂spineIncrementLaw μ ξ ζ α q p) < 1 ∧
      (∫⁻ y, ENNReal.ofReal (Real.exp (tPos * y)) ∂spineIncrementLaw μ ξ ζ α q p) < ⊤ := by
  obtain ⟨s, hps, hs⟩ := exists_right_finite_reproductionMoment (h.isDriver []) had
  obtain ⟨u, hqu, hup⟩ := exists_between hm.2.1
  let tNeg := (u - p) / q
  let tPos := (s - p) / q
  have heNeg : p + tNeg * q = u := by
    change p + (u - p) / q * q = u
    rw [div_mul_cancel₀ _ hm.1.ne']; ring
  have hePos : p + tPos * q = s := by
    change p + (s - p) / q * q = s
    rw [div_mul_cancel₀ _ hm.1.ne']; ring
  have htPos : 0 < tPos := div_pos (sub_pos.mpr hps) hm.1
  refine ⟨tNeg, tPos, div_neg_of_neg_of_pos (sub_neg.mpr hup) hm.1, htPos, ?_, ?_⟩
  · exact lintegral_exp_spineIncrementLaw_lt_one h hm had α (heNeg ▸ hqu) (heNeg ▸ hup)
  · rw [lintegral_exp_spineIncrementLaw h hm had α (add_pos (div_pos had.2.1 hm.1) htPos), hePos]
    exact hs

/-- The random walk in the implicit renewal equation has an integrable increment of positive mean. -/
theorem spineIncrementLaw_positive_mean (h : IsCellDriving c ξ ζ μ)
    {q p : ℝ} (hm : c.IsLowerRoot q p) (had : c.IsAdmissible p) (α : ℝ) :
    Integrable id (spineIncrementLaw μ ξ ζ α q p) ∧
      0 < ∫ y, y ∂spineIncrementLaw μ ξ ζ α q p := by
  let ν := spineIncrementLaw μ ξ ζ α q p
  let : IsProbabilityMeasure ν := isProbabilityMeasure_spineIncrementLaw h hm had α
  obtain ⟨u, v, hu, hv, hμu, hμv⟩ := exists_two_sided_exp_spineIncrementLaw h hm had α
  have hexp (t : ℝ) (ht : (∫⁻ y, ENNReal.ofReal (Real.exp (t * y)) ∂ν) < ⊤) :
      Integrable (fun y => Real.exp (t * y)) ν :=
    ⟨((measurable_const.mul measurable_id).exp).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)).mpr ht⟩
  have heu := hexp u (hμu.trans ENNReal.one_lt_top)
  have hev := hexp v hμv
  have hI : Integrable id ν := by
    refine ((heu.const_mul (-u)⁻¹).add (hev.const_mul v⁻¹)).mono'
      measurable_id.aestronglyMeasurable (ae_of_all ν fun y => ?_)
    change ‖y‖ ≤ (-u)⁻¹ * Real.exp (u * y) + v⁻¹ * Real.exp (v * y)
    rw [Real.norm_eq_abs]
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]
      have ht : y ≤ v⁻¹ * Real.exp (v * y) := by
        rw [← div_eq_inv_mul, le_div_iff₀ hv, mul_comm y]
        linarith [Real.add_one_le_exp (v * y)]
      exact ht.trans (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr (neg_nonneg.mpr hu.le))
        (Real.exp_pos _).le))
    · rw [abs_of_nonpos hy]
      have ht : -y ≤ (-u)⁻¹ * Real.exp (u * y) := by
        rw [← div_eq_inv_mul, le_div_iff₀ (neg_pos.mpr hu)]
        nlinarith [Real.add_one_le_exp (u * y)]
      exact ht.trans (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hv.le) (Real.exp_pos _).le))
  refine ⟨hI, ?_⟩
  have hle := integral_mono ((hI.const_mul u).add (integrable_const 1)) heu
    (fun y => Real.add_one_le_exp (u * y))
  change (∫ y, u * id y + 1 ∂ν) ≤ ∫ y, Real.exp (u * y) ∂ν at hle
  rw [integral_add (hI.const_mul u) (integrable_const 1), integral_const_mul, integral_const,
    probReal_univ, smul_eq_mul, one_mul] at hle
  have hlt : (∫ y, Real.exp (u * y) ∂ν) < 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all ν (fun _ => (Real.exp_pos _).le))
      heu.aestronglyMeasurable]
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal (hμu.trans ENNReal.one_lt_top).ne ENNReal.one_ne_top).mpr hμu
  change u * (∫ y, y ∂ν) + 1 ≤ ∫ y, Real.exp (u * y) ∂ν at hle
  exact pos_of_mul_neg_right (by linarith : u * (∫ y, y ∂ν) < 0) hu.le

/-- The tilted law is the killed occupation measure of the driver, weighted by the
upper-root exponential, with an independent translated daughter mark. -/
theorem lintegral_spineIncrementLaw_eq_compensation (h : IsCellDriving c ξ ζ μ)
    {q p : ℝ} (hm : c.IsLowerRoot q p) (had : c.IsAdmissible p) (α : ℝ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂spineIncrementLaw μ ξ ζ α q p) =
      ∫⁻ s in Ioi (0 : ℝ≥0), ∫⁻ w, ∫⁻ z,
        (if (s : ℝ≥0∞) < ζ w [] then
          ENNReal.ofReal (Real.exp (p * ξ w [] s)) * negativeMarkPower p z *
            f (q * (ξ w [] s + Real.log (1 - Real.exp z))) else 0) ∂c.levy ∂μ ∂lebNN := by
  let X (w : Ω) := cellProcess α 1 (ξ w []) (ζ w [])
  let H (d : ℝ≥0 × ℝ × ℝ) :=
    ENNReal.ofReal (Real.exp (p * d.2.1)) * negativeMarkPower p d.2.2 *
      f (q * (d.2.1 + Real.log (1 - Real.exp d.2.2)))
  have hH : Measurable H := (by fun_prop :
      Measurable (fun d : ℝ≥0 × ℝ × ℝ => ENNReal.ofReal (Real.exp (p * d.2.1)))).mul
    ((measurable_negativeMarkPower p).comp measurable_snd.snd) |>.mul
      (hf.comp (by fun_prop))
  let F (z : ℝ) : ℝ≥0∞ := ENNReal.ofReal (z ^ p) * f (q * Real.log z)
  have he (z : ℝ) (hz : 0 < z) :
      sizeWeight q z ^ (p / q) * f (Real.log (sizeWeight q z).toReal) = F z := by
    have hqz : 0 < z ^ q := Real.rpow_pos_of_pos hz q
    simp only [sizeWeight, hz, ite_true, F]
    rw [ENNReal.ofReal_rpow_of_pos hqz, ← Real.rpow_mul hz.le, mul_div_cancel₀ p hm.1.ne',
      ENNReal.toReal_ofReal hqz.le, Real.log_rpow hz]
  rw [spineIncrementLaw, lintegral_tiltedLogWeights
    (fun j => measurable_birthWeight h α 1 q [j]) _ hf]
  have hEq : ∀ᵐ w ∂μ,
      (∑' j, birthWeight (ξ := ξ) (ζ := ζ) α 1 q w [j] ^ (p / q) *
        f (Real.log (birthWeight (ξ := ξ) (ζ := ζ) α 1 q w [j]).toReal)) =
      ∑' s : jumpTimes (ξ w []), if (s.1 : ℝ≥0∞) < ζ w [] then
        H (s.1, Function.leftLim (ξ w []) s.1, signedJump (ξ w []) s.1) else 0 := by
    filter_upwards [ae_cell_jumpPowerSum_ne_top h ⟨hm.1.le, hm.2.2.1⟩ had.1 α 1] with w hw
    calc
      _ = ∑' j, if negJumpTime (X w) j ≠ ⊤ then F (negJumpSize (X w) j) else 0 := by
        apply tsum_congr
        intro j
        change sizeWeight q (negJumpSize (X w) j) ^ (p / q) *
          f (Real.log (sizeWeight q (negJumpSize (X w) j)).toReal) = _
        by_cases hj : negJumpTime (X w) j ≠ ⊤
        · obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp hj
          rw [ite_eq_left hj, negJumpSize_of_rank hs]
          exact he _ hs.1
        · have hn : ¬∃ s, IsRankedNegJump (X w) j s :=
            fun hs => hj (negJumpTime_ne_top_iff.mpr hs)
          simp [hj, negJumpSize, hn, sizeWeight, ENNReal.zero_rpow_of_pos (div_pos had.2.1 hm.1)]
      _ = _ := by
        rw [N13.tsum_daughters_eq_driver ((h.isDriver []).cadlag w) one_pos hm.1.le
          (hw []) (fun _ z => F z)]
        apply tsum_congr
        intro s
        by_cases hs : (s.1 : ℝ≥0∞) < ζ w []
        · by_cases hj : signedJump (ξ w []) s.1 < 0
          · have hpos := one_sub_exp_pos hj
            simp only [hs, hj, and_true, ite_true, H, F, negativeMarkPower, one_mul]
            rw [Real.mul_rpow (Real.exp_pos _).le hpos.le,
              ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _), ← Real.exp_mul,
              mul_comm (Function.leftLim _ _) p, Real.log_mul (Real.exp_pos _).ne' hpos.ne',
              Real.log_exp]
          · simp [hs, hj, H, negativeMarkPower]
        · simp [hs]
  rw [lintegral_congr_ae hEq, compensation_killed (h.isDriver []) hH]

end GrowthFragmentationMartingales.N19
