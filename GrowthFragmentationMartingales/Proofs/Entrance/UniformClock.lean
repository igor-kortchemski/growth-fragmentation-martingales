/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.LayerMoment
public import GrowthFragmentationMartingales.Proofs.Entrance.Clock
public import GrowthFragmentationMartingales.Proofs.Entrance.CycleCuts

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open PlanarMapsGrowthFragmentations (clock)

namespace GrowthFragmentationMartingales.N17

private theorem scaled_clock_le_sum_layers {β a : ℝ} (hβ : 0 ≤ β) {y : Path}
    (hy0 : y 0 = 0) (hdrift : Tendsto y atTop atTop) :
    ENNReal.ofReal (Real.exp (-(β * a))) * clock β y (upperPassage a y).toNNReal ≤
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(β * n))) *
        (upperPassage (a - n) y - upperPassage (a - (n + 1 : ℕ)) y) := by
  let T (n : ℕ) := upperPassage (a - n) y
  let t (n : ℕ) := (T n).toNNReal
  let f (s : ℝ) := ENNReal.ofReal (Real.exp (-(β * a))) *
    ENNReal.ofReal (Real.exp (β * y s.toNNReal))
  let I (n : ℕ) := Ioc (t (n + 1) : ℝ) (t n : ℝ)
  let W (n : ℕ) := ENNReal.ofReal (Real.exp (-(β * n))) * (T n - T (n + 1))
  have hfin (n : ℕ) : T n ≠ ⊤ := (upperPassage_lt_top hdrift).ne
  have ht (n : ℕ) : t (n + 1) ≤ t n := ENNReal.toNNReal_mono (hfin n)
    (upperPassage_mono y (by push_cast; linarith))
  have ht0 (n : ℕ) : t n ≤ t 0 := ENNReal.toNNReal_mono (hfin 0)
    (upperPassage_mono y (by simp))
  have hW (n : ℕ) : (∫⁻ s in I n, f s) ≤ W n := by
    change (∫⁻ s in Ioc (t (n + 1) : ℝ) (t n : ℝ), f s) ≤ W n
    rw [← restrict_Ioo_eq_restrict_Ioc]
    calc
      _ ≤ ∫⁻ _ in Ioo (t (n + 1) : ℝ) (t n : ℝ), ENNReal.ofReal (Real.exp (-(β * n))) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hs₀ : 0 ≤ s := (t (n + 1)).2.trans hs.1.le
        have hst : s.toNNReal < t n :=
          NNReal.coe_lt_coe.mp (by simpa only [Real.coe_toNNReal _ hs₀] using hs.2)
        have hside := le_level_before_upperPassage (y := y) (a := a - n)
          (by
            have hh := ENNReal.coe_lt_coe.mpr hst
            simpa only [t, T, ENNReal.coe_toNNReal (hfin n)] using hh)
        change ENNReal.ofReal (Real.exp (-(β * a))) *
          ENNReal.ofReal (Real.exp (β * y s.toNNReal)) ≤ _
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        apply ENNReal.ofReal_le_ofReal
        rw [Real.exp_le_exp]
        linarith [mul_le_mul_of_nonneg_left hside hβ]
      _ = W n := by
        rw [setLIntegral_const, Real.volume_Ioo]
        have he : ENNReal.ofReal ((t n : ℝ) - t (n + 1)) = T n - T (n + 1) := by
          calc
            _ = ((t n - t (n + 1) : ℝ≥0) : ℝ≥0∞) := by
              rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub (ht n)]
            _ = _ := by simp only [ENNReal.coe_sub, t, ENNReal.coe_toNNReal (hfin _)]
        rw [he]
  have hsum (N : ℕ) : (∫⁻ s in Ioc (t N : ℝ) (t 0 : ℝ), f s) ≤
      ∑ n ∈ Finset.range N, W n := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hA : Disjoint (I N) (Ioc (t N : ℝ) (t 0 : ℝ)) :=
        Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.1.not_ge h₁.2
      have hU : I N ∪ Ioc (t N : ℝ) (t 0 : ℝ) = Ioc (t (N + 1) : ℝ) (t 0 : ℝ) :=
        Ioc_union_Ioc_eq_Ioc (NNReal.coe_le_coe.mpr (ht N)) (NNReal.coe_le_coe.mpr (ht0 N))
      rw [← hU, Measure.restrict_union hA measurableSet_Ioc, lintegral_add_measure,
        Finset.sum_range_succ, add_comm (∫⁻ s in I N, f s)]
      exact add_le_add ih (hW N)
  obtain ⟨N, hN⟩ := exists_nat_gt a
  have hTN : T N = 0 := le_antisymm (by
    simpa using upperPassage_le_of_lt (t := 0) (show a - (N : ℝ) < y 0 by rw [hy0]; linarith)) bot_le
  have htn : t N = 0 := by simp [t, hTN]
  have hw := (hsum N).trans (ENNReal.sum_le_tsum (Finset.range N))
  rw [htn, NNReal.coe_zero] at hw
  change _ ≤ ∑' n, W n
  rw [clock, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simpa only [t, T, Nat.cast_zero, sub_zero, f] using hw

/-- The expected Lamperti clock up to the log barrier `a`, after scaling by
`exp (-β a)`, is bounded uniformly in `a`. -/
theorem lintegral_scaled_passageClock_le {Ω : Type*} [MeasurableSpace Ω]
    {c : Characteristics} {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) (hdrift : ∀ᵐ w ∂μ, ζ w = ⊤ ∧ Tendsto (y w) atTop atTop)
    {β : ℝ} (hβ : 0 < β) (a : ℝ) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (-(β * a))) *
      clock β (y w) (upperPassage a (y w)).toNNReal ∂μ) ≤
      (∑' n : ℕ, ENNReal.ofReal (Real.exp (-(β * n)))) *
        (∫⁻ w, upperPassage 1 (y w) ∂μ) := by
  have hτ (b : ℝ) : Measurable (fun w => upperPassage b (y w)) :=
    measurable_upperPassage measurable_const hy.measurable hy.cadlag
  calc
    _ ≤ ∫⁻ w, ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(β * n))) *
        (upperPassage (a - n) (y w) - upperPassage (a - (n + 1 : ℕ)) (y w)) ∂μ :=
      lintegral_mono_ae (hdrift.mono fun w hw => scaled_clock_le_sum_layers hβ.le (hy.zero w) hw.2)
    _ ≤ _ := by
      have hDiff (n : ℕ) : Measurable (fun w => upperPassage (a - n) (y w) -
          upperPassage (a - (n + 1 : ℕ)) (y w)) :=
        (hτ (a - n)).sub (hτ (a - (n + 1 : ℕ)))
      have hm (n : ℕ) : Measurable (fun w => ENNReal.ofReal (Real.exp (-(β * n))) *
          (upperPassage (a - n) (y w) - upperPassage (a - (n + 1 : ℕ)) (y w))) :=
        measurable_const.mul (hDiff n)
      rw [lintegral_tsum (fun n => (hm n).aemeasurable), ← ENNReal.tsum_mul_right]
      apply ENNReal.tsum_le_tsum
      intro n
      rw [lintegral_const_mul _ (hDiff n)]
      exact mul_le_mul_right (lintegral_passageLayer_duration_le hy hdrift
        (a := a - (n + 1 : ℕ)) (b := a - n) (by push_cast; linarith)) _

/-- For an admissible shift, the expected physical passage time to a size
`b > 0` is bounded by a finite constant times `b ^ β`, uniformly over positive
starting sizes. The log barrier is `log b - log x`. -/
theorem exists_uniform_lampertiClock_bound {c c' : Characteristics} {ωp : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {x b : ℝ}, 0 < x → 0 < b →
      (∫⁻ w, ENNReal.ofReal (x ^ β) * clock β (y w)
        (upperPassage (Real.log b - Real.log x) (y w)).toNNReal ∂μ) ≤
          ENNReal.ofReal (b ^ β) * C := by
  let _ := hy.isProbabilityMeasure
  obtain ⟨hk, hzero, d, hd, hder⟩ := shift_positive_mean hc hs
  obtain ⟨r, hr, hfin⟩ := DriverLLN.exists_psi_ne_top_Ioo_of_deriv c' hd.ne' hzero hder
  have hevent : ∀ᶠ q in 𝓝[>] (0 : ℝ), c'.Psi q ≠ ⊤ :=
    (nhdsGT_basis (0 : ℝ)).mem_iff.mpr ⟨r, hr, hfin⟩
  have hhalf : r / 2 ∈ Ioo (0 : ℝ) r := ⟨half_pos hr, half_lt_self hr⟩
  obtain ⟨hi, hmean⟩ := DriverLLN.integrable_marginal_and_integral_eq c' y ζ μ hy hk hzero
    hhalf.1 (hfin _ hhalf) hder hevent 1
  simp only [NNReal.coe_one, one_mul] at hmean
  obtain ⟨B, m, _, _, hpass⟩ := exists_lin_upperPassage_bound hy hi (hmean ▸ hd)
  have h1 : (∫⁻ w, upperPassage 1 (y w) ∂μ) < ⊤ :=
    (hpass 1 zero_le_one).trans_lt ENNReal.ofReal_lt_top
  have hsum : (∑' n : ℕ, ENNReal.ofReal (Real.exp (-(β * n)))) < ⊤ := by
    have he (n : ℕ) : ENNReal.ofReal (Real.exp (-(β * n))) =
        (ENNReal.ofReal (Real.exp (-β))) ^ n := by
      rw [show -(β * (n : ℝ)) = n * (-β) by ring, Real.exp_nat_mul,
        ENNReal.ofReal_pow (Real.exp_nonneg _)]
    simp_rw [he]
    exact tsum_geometric_lt_top.mpr (ENNReal.ofReal_lt_one.mpr
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ)))
  let C := (∑' n : ℕ, ENNReal.ofReal (Real.exp (-(β * n)))) *
    (∫⁻ w, upperPassage 1 (y w) ∂μ)
  refine ⟨C, ENNReal.mul_lt_top hsum h1, fun {x b} hx hb => ?_⟩
  let a := Real.log b - Real.log x
  have he : ENNReal.ofReal (x ^ β) =
      ENNReal.ofReal (b ^ β) * ENNReal.ofReal (Real.exp (-(β * a))) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _)]
    congr 1
    rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hb, ← Real.exp_add]
    congr 1
    dsimp [a]
    ring
  change (∫⁻ w, ENNReal.ofReal (x ^ β) * clock β (y w)
      (upperPassage a (y w)).toNNReal ∂μ) ≤ _
  simp_rw [he, mul_assoc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right
    (lintegral_scaled_passageClock_le hy (shifted_driver_tendsto_atTop hc hs hy) hβ a) _

/-- The expected Lamperti event time of passage to `b` is bounded by
`C * b ^ (-α)` uniformly in the initial positive size. -/
theorem exists_uniform_lampertiPassage_bound {c c' : Characteristics} {ωp α : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hα : α < 0) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {x b : ℝ}, 0 < x → 0 < b →
      (∫⁻ w, (N5.eventTime α x (y w)
        (upperPassage (Real.log b - Real.log x) (y w)).toNNReal : ℝ≥0∞) ∂μ) ≤
          ENNReal.ofReal (b ^ (-α)) * C := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_lampertiClock_bound hc hs hy (neg_pos.mpr hα)
  refine ⟨C, hC, fun {x b} hx hb => ?_⟩
  have he (w : Ω) (t : ℝ≥0) :
      (N5.eventTime α x (y w) t : ℝ≥0∞) =
        ENNReal.ofReal (x ^ (-α)) * clock (-α) (y w) t := by
    rw [N5.eventTime, ENNReal.coe_div (N5.clockScale_pos hx).ne',
      ENNReal.coe_toNNReal (PlanarMapsGrowthFragmentations.LampertiPath.clock_ne_top (hy.cadlag w) t),
      N5.clockScale, Real.rpow_neg hx.le, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hx _),
      div_eq_mul_inv]
    change clock (-α) (y w) t * (ENNReal.ofReal (x ^ α))⁻¹ = _
    exact mul_comm _ _
  simp_rw [he]
  exact hbound hx hb


/-- For a cut before the first crossing of size `b`, the probability of
discarding at least `δ` units of Lamperti time is bounded uniformly in the
positive starting size. The cut may depend on the driver sample. -/
theorem exists_uniform_preWindowClock_tail_bound {c c' : Characteristics} {ωp α : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hα : α < 0) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {x b : ℝ}, 0 < x → 0 < b →
      ∀ {δ : ℝ≥0}, 0 < δ → ∀ {T : Ω → ℝ≥0},
        (∀ᵐ w ∂μ, (T w : ℝ≥0∞) ≤ upperPassage (Real.log b - Real.log x) (y w)) →
        μ {w | δ ≤ N5.eventTime α x (y w) (T w)} ≤
          ENNReal.ofReal (b ^ (-α)) * C / (δ : ℝ≥0∞) := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_lampertiPassage_bound hc hs hy hα
  refine ⟨C, hC, fun {x b} hx hb {δ} hδ {T} hT => ?_⟩
  let a := Real.log b - Real.log x
  let P (w : Ω) := (upperPassage a (y w)).toNNReal
  let E (w : Ω) : ℝ≥0∞ := N5.eventTime α x (y w) (P w)
  have hP : Measurable P := ENNReal.measurable_toNNReal.comp
    (measurable_upperPassage measurable_const hy.measurable hy.cadlag)
  have hclock : Measurable (fun w => clock (-α) (y w) (P w)) :=
    (PlanarMapsGrowthFragmentations.CellMeasurable.measurable_clock hy.cadlag hy.measurable
      (-α)).comp (measurable_id.prodMk hP)
  have hE : Measurable E := measurable_coe_nnreal_ennreal.comp
    (hclock.ennreal_toNNReal.div measurable_const)
  have hle : ∀ᵐ w ∂μ, N5.eventTime α x (y w) (T w) ≤ N5.eventTime α x (y w) (P w) := by
    filter_upwards [hT, shifted_driver_tendsto_atTop hc hs hy] with w hw hd
    apply (N5.eventTime_strictMono (hy.cadlag w) hx).monotone
    have hfin := (upperPassage_lt_top (a := a) hd.2).ne
    exact ENNReal.coe_le_coe.mp (by simpa only [P, ENNReal.coe_toNNReal hfin] using hw)
  calc
    _ ≤ μ {w | (δ : ℝ≥0∞) ≤ E w} := by
      apply measure_mono_ae
      filter_upwards [hle] with w hw h
      exact ENNReal.coe_le_coe.mpr (h.trans hw)
    _ ≤ (∫⁻ w, E w ∂μ) / (δ : ℝ≥0∞) :=
      meas_ge_le_lintegral_div hE.aemeasurable (by simpa using hδ.ne') ENNReal.coe_ne_top
    _ ≤ _ := by rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left (hbound hx hb) _


/-- For a cut that can exceed the reference passage time, the same clock
bound holds with the probability of exceeding that passage added. -/
theorem exists_uniform_preWindowClock_tail_bound_with_exception
    {c c' : Characteristics} {ωp α : ℝ} (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hα : α < 0) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {x b : ℝ}, 0 < x → 0 < b →
      ∀ {δ : ℝ≥0}, 0 < δ → ∀ T : Ω → ℝ≥0,
        μ {w | δ ≤ N5.eventTime α x (y w) (T w)} ≤
          ENNReal.ofReal (b ^ (-α)) * C / (δ : ℝ≥0∞) +
            μ {w | upperPassage (Real.log b - Real.log x) (y w) < (T w : ℝ≥0∞)} := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_preWindowClock_tail_bound hc hs hy hα
  refine ⟨C, hC, fun {x b} hx hb {δ} hδ T => ?_⟩
  let P (w : Ω) := upperPassage (Real.log b - Real.log x) (y w)
  let S (w : Ω) := min (T w) (P w).toNNReal
  let E : Set Ω := {w | δ ≤ N5.eventTime α x (y w) (S w)}
  let B : Set Ω := {w | P w < (T w : ℝ≥0∞)}
  have hP : ∀ᵐ w ∂μ, P w ≠ ⊤ :=
    (shifted_driver_tendsto_atTop hc hs hy).mono fun _ h => (upperPassage_lt_top h.2).ne
  have hS : ∀ᵐ w ∂μ, (S w : ℝ≥0∞) ≤ P w := by
    filter_upwards [hP] with w hw
    rw [← ENNReal.coe_toNNReal hw]
    exact ENNReal.coe_le_coe.mpr (min_le_right _ _)
  have he : μ E ≤ ENNReal.ofReal (b ^ (-α)) * C / (δ : ℝ≥0∞) := hbound hx hb hδ hS
  have hsub : ∀ᵐ w ∂μ, δ ≤ N5.eventTime α x (y w) (T w) → w ∈ E ∪ B := by
    filter_upwards [hP] with w hp hw
    by_cases h : w ∈ B
    · exact Or.inr h
    · have hle : (T w : ℝ≥0∞) ≤ P w := le_of_not_gt h
      rw [← ENNReal.coe_toNNReal hp] at hle
      have hh : S w = T w := min_eq_left (ENNReal.coe_le_coe.mp hle)
      exact Or.inl (by simpa only [E, Set.mem_ofPred_eq, hh] using hw)
  exact (measure_mono_ae hsub).trans ((measure_union_le _ _).trans (add_le_add_left he _))


/-- For a cut chosen among successive driver cycles, the only error term in
the clock bound is the probability that the retained window begins above
the reference log level. The choice of cycle may depend on the sample. -/
theorem exists_uniform_driverCycleCut_clock_bound {c c' : Characteristics} {ωp α : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hα : α < 0) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {x b : ℝ}, 0 < x → 0 < b →
      ∀ {δ : ℝ≥0}, 0 < δ → ∀ {a : Ω → ℕ → ℝ}, (∀ᵐ w ∂μ, ∀ i, 0 ≤ a w i) →
        ∀ n : Ω → ℕ,
          let T (w : Ω) := driverCycleCut (N4.driverPath hy w) (a w) (n w)
          μ {w | δ ≤ N5.eventTime α x (y w) (T w)} ≤
            ENNReal.ofReal (b ^ (-α)) * C / (δ : ℝ≥0∞) +
              μ {w | Real.log b - Real.log x < y w (T w)} := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_preWindowClock_tail_bound_with_exception hc hs hy hα
  refine ⟨C, hC, fun {x b} hx hb {δ} hδ {a} ha n => ?_⟩
  let T (w : Ω) := driverCycleCut (N4.driverPath hy w) (a w) (n w)
  refine (hbound hx hb hδ T).trans (add_le_add_right ?_ _)
  apply measure_mono_ae
  filter_upwards [shifted_driver_tendsto_atTop hc hs hy, ha] with w hw hp h
  change Real.log b - Real.log x < y w (T w)
  by_contra! hheight
  exact h.not_ge (coe_driverCycleCut_le_upperPassage (N4.driverPath hy w) (a w)
    (hy.zero w) hw.2 hp (n w) hheight)

end GrowthFragmentationMartingales.N17
