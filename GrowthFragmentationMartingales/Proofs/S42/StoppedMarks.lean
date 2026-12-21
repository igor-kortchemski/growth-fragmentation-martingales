/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.BackwardClock
public import GrowthFragmentationMartingales.Proofs.P22.JumpMoments
public import GrowthFragmentationMartingales.Proofs.Jumps.Predictable
public import GrowthFragmentationMartingales.Proofs.T33.DaughterMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.StableTrees
open BGW.Skorokhod (DLoc)
open PlanarMapsGrowthFragmentations.Xi (jumpTimes signedJump)

namespace GrowthFragmentationMartingales.N28

open N17 N5

/-- The negative-mark moment of the upper-spine Lévy measure is finite at a
subcritical exponent, including the endpoints. -/
theorem lintegral_negativeMarkPower_tilted_lt_top {c : Characteristics} {w q : ℝ}
    (hw : 0 ≤ w) (hroot : c.kappa w = 0) (hq : 0 ≤ q) (hk : c.kappa q ≤ 0) :
    (∫⁻ z, negativeMarkPower q z ∂tiltedLevy c w) < ⊤ := by
  rw [N13.tiltedLevy_eq_add_daughterLevy, lintegral_add_measure,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (measurable_negativeMarkPower q)]
  apply ENNReal.add_lt_top.mpr
  constructor
  · have hbound (z : ℝ) :
        ENNReal.ofReal (Real.exp (w * z)) * negativeMarkPower q z ≤ negativeMarkPower q z := by
      by_cases hz : z < 0
      · conv_rhs => rw [← one_mul (negativeMarkPower q z)]
        exact mul_le_mul_left (ENNReal.ofReal_le_one.mpr
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hw hz.le))) _
      · simp [negativeMarkPower, hz]
    exact (lintegral_mono hbound).trans_lt (by
      rw [lintegral_negativeMarkPower]
      exact (N2Shift.negativeMoment_ne_top_of_kappa_ne_top
        (ne_top_of_le_ne_top EReal.zero_ne_top hk)).lt_top)
  · have hbound (z : ℝ) : negativeMarkPower q z ≤ 1 := by
      by_cases hz : z < 0
      · rw [negativeMarkPower, ite_eq_left hz]
        exact ENNReal.ofReal_le_one.mpr
          (Real.rpow_le_one (N2Shift.one_sub_exp_pos hz).le (by linarith [Real.exp_pos z]) hq)
      · simp [negativeMarkPower, hz]
    refine (lintegral_mono hbound).trans_lt ?_
    rw [lintegral_const, one_mul, N13.daughterLevy_rate ⟨hw, hroot⟩]
    exact ENNReal.ofReal_lt_top

/-- The total negative mark weight strictly before a cut in driver time. -/
noncomputable def markSumBefore (q : ℝ) (f : Path) (T : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' s : jumpTimes f, if (s.1 : ℝ≥0∞) < T then negativeMarkPower q (signedJump f s.1) else 0

theorem measurable_markSumBefore (q : ℝ) :
    Measurable (fun p : ℝ≥0∞ × DLoc => markSumBefore q p.2.1 p.1) :=
  measurable_killed_jumpSum ((measurable_negativeMarkPower q).comp measurable_snd.snd)

private def noEarlierCrossing (a : ℝ) : Set (ℝ≥0 × Path) :=
  {p | ∀ r : ℚ, Real.toNNReal r < p.1 → p.2 (Real.toNNReal r) ≤ a}

private theorem measurableSet_noEarlierCrossing (a : ℝ) :
    MeasurableSet (noEarlierCrossing a) := by
  have he : noEarlierCrossing a = ⋂ r : ℚ,
      {p : ℝ≥0 × Path | p.1 ≤ Real.toNNReal r} ∪ {p : ℝ≥0 × Path | p.2 (Real.toNNReal r) ≤ a} := by
    ext p
    simp only [noEarlierCrossing, mem_ofPred_eq, mem_iInter, mem_union]
    exact forall_congr' fun r => by
      simp only [← not_lt]
      tauto
  rw [he]
  exact MeasurableSet.iInter fun r => (measurableSet_le measurable_fst measurable_const).union
    (measurableSet_le ((measurable_pi_apply _).comp measurable_snd) measurable_const)

private theorem mem_noEarlierCrossing {f : Path} (hf : IsCadlag f) (a : ℝ) (s : ℝ≥0) :
    (s, N4.preJumpPath f s) ∈ noEarlierCrossing a ↔ (s : ℝ≥0∞) ≤ upperPassage a f := by
  rw [← not_lt, upperPassage_lt_iff]
  constructor
  · intro h
    rintro ⟨t, hts, ht⟩
    have hnh := (hf.isRightContinuous t).tendsto (Ioi_mem_nhds ht)
    obtain ⟨b, hb, hB⟩ := (nhdsGT_basis t).mem_iff.mp hnh
    obtain ⟨r, _, htr, hr⟩ := (NNReal.lt_iff_exists_rat_btwn t (min b s)).mp (lt_min hb hts)
    have hrs := hr.trans_le (min_le_right _ _)
    have he : N4.preJumpPath f s (Real.toNNReal r) ≤ a := h r hrs
    rw [show N4.preJumpPath f s (Real.toNNReal r) = f (Real.toNNReal r) by
      simp [N4.preJumpPath, hrs]] at he
    exact (hB ⟨htr, hr.trans_le (min_le_left _ _)⟩).not_ge he
  · intro h r hr
    change N4.preJumpPath f s (Real.toNNReal r) ≤ a
    rw [show N4.preJumpPath f s (Real.toNNReal r) = f (Real.toNNReal r) by
      simp [N4.preJumpPath, hr]]
    exact le_of_not_gt fun hlt => h ⟨_, hr, hlt⟩

/-- Left limits before or at the upper passage are bounded by the trigger. -/
theorem leftLim_le_of_le_upperPassage {f : Path} (hf : IsCadlag f) {a : ℝ} {s : ℝ≥0}
    (hs : 0 < s) (hT : (s : ℝ≥0∞) ≤ upperPassage a f) :
    Function.leftLim f s ≤ a := by
  let _ : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  have he : ∀ᶠ t in 𝓝[<] s, f t ≤ a := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact le_level_before_upperPassage ((ENNReal.coe_lt_coe.mpr (show t < s from ht)).trans_le hT)
  exact le_of_tendsto (hf.tendsto_nhdsLT_leftLim s) he

/-- Negative jumps cannot occur at the first upper passage. -/
theorem negativeMarkPower_upperPassage_eq_zero {f : Path} (hf : IsCadlag f) {a : ℝ} {s : ℝ≥0}
    (hs : 0 < s) (hT : (s : ℝ≥0∞) = upperPassage a f) (q : ℝ) :
    negativeMarkPower q (signedJump f s) = 0 := by
  have hleft := leftLim_le_of_le_upperPassage hf hs hT.le
  have hval := level_le_at_upperPassage hf (hT ▸ ENNReal.coe_lt_top)
  rw [← hT, ENNReal.toNNReal_coe] at hval
  simp [negativeMarkPower, signedJump, not_lt.mpr (sub_nonneg.mpr (hleft.trans hval))]

private theorem lintegral_cutMark_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {f : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hf : IsDriver c f ζ μ) (q : ℝ) {T : Ω → ℝ≥0∞} (hT : Measurable T)
    (hfin : ∀ᵐ w ∂μ, T w < ⊤)
    (hcomp : (∫⁻ w, markSumBefore q (f w) (T w) ∂μ) =
      ∫⁻ s in Ioi (0 : ℝ≥0), ∫⁻ w,
        if (s : ℝ≥0∞) ≤ T w then (∫⁻ z, negativeMarkPower q z ∂c.levy) else 0 ∂μ ∂lebNN) :
    (∫⁻ w, markSumBefore q (f w) (T w) ∂μ) =
      (∫⁻ w, T w ∂μ) * (∫⁻ z, negativeMarkPower q z ∂c.levy) := by
  let _ := hf.isProbabilityMeasure
  let _ : SigmaFinite lebNN := sigmaFinite_lebNN
  let m := ∫⁻ z, negativeMarkPower q z ∂c.levy
  let K (p : ℝ≥0 × Ω) := if (p.1 : ℝ≥0∞) ≤ T p.2 then m else 0
  have hK : Measurable K := measurable_const.ite
    (measurableSet_le (measurable_coe_nnreal_ennreal.comp measurable_fst) (hT.comp measurable_snd))
    measurable_const
  rw [hcomp]
  change (∫⁻ s in Ioi (0 : ℝ≥0), ∫⁻ w, K (s, w) ∂μ ∂lebNN) = (∫⁻ w, T w ∂μ) * m
  rw [lintegral_lintegral_swap hK.aemeasurable, ← lintegral_mul_const _ hT]
  apply lintegral_congr_ae
  filter_upwards [hfin] with w hw
  have he (s : ℝ≥0) : K (s, w) = (Iic (T w).toNNReal).indicator (fun _ => m) s := by
    have hc : (s : ℝ≥0∞) ≤ T w ↔ s ≤ (T w).toNNReal := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hw.ne]
    simp [K, hc, Set.indicator]
  simp_rw [he]
  rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioi, setLIntegral_const, lebNN_Ioc, tsub_zero, ENNReal.coe_toNNReal hw.ne, mul_comm]

/-- Compensation up to the first upper passage of a deterministic level. -/
theorem lintegral_markSumBefore_upperPassage {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {f : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hf : IsDriver c f ζ μ) (hfin : ∀ᵐ w ∂μ, Tendsto (f w) atTop atTop) (q a : ℝ) :
    (∫⁻ w, markSumBefore q (f w) (upperPassage a (f w)) ∂μ) =
      (∫⁻ w, upperPassage a (f w) ∂μ) * (∫⁻ z, negativeMarkPower q z ∂c.levy) := by
  classical
  apply lintegral_cutMark_eq hf q (measurable_upperPassage measurable_const hf.measurable hf.cadlag)
    (hfin.mono fun _ hw => upperPassage_lt_top hw)
  let H (p : (ℝ≥0 × Path) × ℝ) :=
    if p.1 ∈ noEarlierCrossing a then negativeMarkPower q p.2 else 0
  have hH : Measurable H := ((measurable_negativeMarkPower q).comp measurable_snd).ite
    (measurable_fst (measurableSet_noEarlierCrossing a)) measurable_const
  have he (w : Ω) (s : ℝ≥0) (z : ℝ) :
      H ((s, N4.preJumpPath (f w) s), z) =
        if (s : ℝ≥0∞) ≤ upperPassage a (f w) then negativeMarkPower q z else 0 := by
    simp only [H, mem_noEarlierCrossing (hf.cadlag w) a s]
  have hs (w : Ω) : markSumBefore q (f w) (upperPassage a (f w)) =
      ∑' s : jumpTimes (f w), H ((s.1, N4.preJumpPath (f w) s.1), signedJump (f w) s.1) := by
    unfold markSumBefore
    apply tsum_congr
    intro s
    rw [he w s.1 (signedJump (f w) s.1)]
    rcases lt_trichotomy (s.1 : ℝ≥0∞) (upperPassage a (f w)) with h | h | h
    · simp [h, h.le]
    · simp [h, negativeMarkPower_upperPassage_eq_zero (hf.cadlag w) s.2.1 h q]
    · simp [h.not_gt, h.not_ge]
  simp_rw [hs]
  rw [N4.compensation_preJumpPath hf hH]
  congr 1
  funext s
  congr 1
  funext w
  simp_rw [he]
  split <;> simp_all

/-- A stopped cycle has an integrable sum of negative mark weights. -/
theorem lintegral_markSumBefore_cycle_lt_top {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c c' : Characteristics} {f : Ω → Path} {ζ : Ω → ℝ≥0∞} {w q : ℝ}
    (hc : c.IsAdmissible w) (hs : c'.IsShiftOf c w) (hf : IsDriver c' f ζ μ)
    (hq : (∫⁻ z, negativeMarkPower q z ∂c'.levy) < ⊤) :
    (∫⁻ p : Ω × ℝ, markSumBefore q (f p.1) (upperPassage p.2 (f p.1))
      ∂μ.prod (expMeasure 1)) < ⊤ := by
  let _ := hf.isProbabilityMeasure
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have hmT : Measurable (fun p : Ω × ℝ => upperPassage p.2 (f p.1)) :=
    measurable_upperPassage measurable_snd (fun t => (hf.measurable t).comp measurable_fst)
      (fun p => hf.cadlag p.1)
  have hm : Measurable (fun p : Ω × ℝ => markSumBefore q (f p.1) (upperPassage p.2 (f p.1))) :=
    (measurable_markSumBefore q).comp (hmT.prodMk ((N4.measurable_driverPath hf).comp measurable_fst))
  have hd := (shifted_driver_tendsto_atTop hc hs hf).mono fun _ hw => hw.2
  rw [lintegral_prod_symm _ hm.aemeasurable]
  simp_rw [lintegral_markSumBefore_upperPassage hf hd q]
  rw [lintegral_mul_const _ hmT.lintegral_prod_left', ← lintegral_prod_symm _ hmT.aemeasurable]
  exact ENNReal.mul_lt_top (lintegral_cycleDuration_lt_top hc hs hf) hq

/-- On every finite interval the unweighted negative-mark sum is finite almost surely. -/
theorem ae_markSumBefore_lt_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {f : Ω → Path} {ζ : Ω → ℝ≥0∞} {q : ℝ}
    (hf : IsDriver c f ζ μ) (hq : (∫⁻ z, negativeMarkPower q z ∂c.levy) < ⊤) :
    ∀ᵐ w ∂μ, ∀ T : ℝ≥0, markSumBefore q (f w) T < ⊤ := by
  let _ := hf.isProbabilityMeasure
  have h (n : ℕ) : ∀ᵐ w ∂μ, markSumBefore q (f w) (n : ℝ≥0) < ⊤ := by
    apply ae_lt_top ((measurable_markSumBefore q).comp
      (measurable_const.prodMk (N4.measurable_driverPath hf)))
    let H (p : ℝ≥0 × ℝ × ℝ) :=
      if p.1 < (n : ℝ≥0) then negativeMarkPower q p.2.2 else 0
    have hH : Measurable H := ((measurable_negativeMarkPower q).comp measurable_snd.snd).ite
      (measurableSet_lt measurable_fst measurable_const) measurable_const
    have he (s : ℝ≥0) (v z : ℝ) : H (s, v, z) =
        if (s : ℝ≥0∞) < ((n : ℝ≥0) : ℝ≥0∞) then negativeMarkPower q z else 0 := by
      simp only [H, ENNReal.coe_lt_coe]
    have hcomp := N4.compensation hf hH
    simp_rw [he] at hcomp
    change (∫⁻ w, ∑' s : jumpTimes (f w),
      if (s.1 : ℝ≥0∞) < ((n : ℝ≥0) : ℝ≥0∞) then negativeMarkPower q (signedJump (f w) s.1)
      else 0 ∂μ) ≠ ⊤
    rw [hcomp]
    let m := ∫⁻ z, negativeMarkPower q z ∂c.levy
    have htime (s : ℝ≥0) : (∫⁻ w, ∫⁻ z,
        (if (s : ℝ≥0∞) < ((n : ℝ≥0) : ℝ≥0∞) then negativeMarkPower q z else 0) ∂c.levy ∂μ)
        ≤ (Iic (n : ℝ≥0)).indicator (fun _ => m) s := by
      by_cases hs : s < (n : ℝ≥0)
      · simp only [ENNReal.coe_lt_coe, hs, ite_true, lintegral_const, measure_univ, mul_one,
          indicator_of_mem (show s ∈ Iic (n : ℝ≥0) from hs.le), m, le_rfl]
      · simp only [ENNReal.coe_lt_coe, hs, ite_false, lintegral_zero, zero_le]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono htime)
    rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Iic_inter_Ioi, setLIntegral_const, BGW.Probability.lebNN_Ioc, tsub_zero]
    exact (ENNReal.mul_lt_top hq ENNReal.coe_lt_top).ne
  filter_upwards [ae_all_iff.mpr h] with w hw T
  obtain ⟨n, hn⟩ := exists_nat_gt T
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun s => ?_) (hw n)
  by_cases hs : (s.1 : ℝ≥0∞) < (T : ℝ≥0∞)
  · rw [ite_eq_left hs, ite_eq_left (hs.trans (ENNReal.coe_lt_coe.mpr hn))]
  · rw [ite_eq_right hs]
    exact zero_le

end GrowthFragmentationMartingales.N28
