/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.AccumulatedLimit

public section

open Filter MeasureTheory Set Topology PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.T68

open LampertiPath K4InverseSampling

private theorem live_limit_lower_bound {θ : ℝ} {y : Path} (hy : IsCadlag y)
    {ζ : ℝ≥0∞} {qtime T : ℝ≥0}
    (hT : ((qtime*T : ℝ≥0) : ℝ≥0∞) < lampertiTotal (-θ) y ζ) :
    ∃ d > 0, ∀ t ≤ T, d ≤ cellProcess (-θ) 1 y ζ (qtime*t) := by
  let v := inverseClock θ y (qtime*T)
  obtain ⟨L, hL⟩ := (isBounded_iff_bddBelow_bddAbove.mp
    (isBounded_image_of_isCadlag_of_isCompact hy (isCompact_Icc (a := 0) (b := v)))).1
  refine ⟨Real.exp L, Real.exp_pos _, ?_⟩
  intro t ht
  have hlive : ((qtime*t : ℝ≥0) : ℝ≥0∞) < lampertiTotal (-θ) y ζ :=
    (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_left ht qtime.2)).trans_lt hT
  have hlt : ((qtime*t : ℝ≥0) : ℝ≥0∞) < lifetime θ y := by
    simpa only [neg_neg] using N5.inverseClock_lt_lifetime hy hlive
  have hlt' : ((qtime*T : ℝ≥0) : ℝ≥0∞) < lifetime θ y := by
    simpa only [neg_neg] using N5.inverseClock_lt_lifetime hy hT
  have hv : inverseClock θ y (qtime*t) ≤ v :=
    (strictMonoOn_inverseClock hy).monotoneOn hlt hlt'
      (mul_le_mul_of_nonneg_left ht qtime.2)
  have he : cellProcess (-θ) 1 y ζ (qtime*t) = Real.exp (y (inverseClock θ y (qtime*t))) := by
    have hlive' : (qtime : ℝ≥0∞) * t < lampertiTotal (-θ) y ζ := by
      simpa only [ENNReal.coe_mul] using hlive
    simpa [N5.clockScale, hlive'] using
      N5.cellProcess_eq_inverse (α := -θ) (x := 1) (ζ := ζ) hy zero_lt_one (qtime*t)
  rw [he]
  exact Real.exp_le_exp.mpr (hL (mem_image_of_mem y ⟨zero_le, hv⟩))

/-- The peeling scaling implies a common eventual positive lower bound on
the limiting and discrete perimeters throughout each compact live interval. -/
theorem eventually_live_lower_bound {θ : ℝ} {y : Path} (hy : IsCadlag y) {ζ : ℝ≥0∞}
    {qtime T : ℝ≥0} (hq : 0 < qtime)
    (hT : T ∈ beforeAbsorption (lampertiTotal (-θ) y ζ / qtime))
    {u : ℕ → Path}
    (hj : J1Tendsto u (fun t => cellProcess (-θ) 1 y ζ (qtime*t))) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ t ≤ T, ε ≤ cellProcess (-θ) 1 y ζ (qtime*t)) ∧
      ∀ᶠ n in atTop, ∀ t ≤ T, ε ≤ u n t := by
  let X (t : ℝ≥0) := cellProcess (-θ) 1 y ζ (qtime*t)
  let B := lampertiTotal (-θ) y ζ / (qtime : ℝ≥0∞)
  obtain ⟨b, hb, hB⟩ := exists_between (show (T : ℝ≥0∞) < B from hT)
  have hbt : b ≠ ⊤ := ne_of_lt (hB.trans_le le_top)
  let T' := b.toNNReal
  have htlt : T < T' := ENNReal.coe_lt_coe.mp (by simpa only [T', ENNReal.coe_toNNReal hbt] using hb)
  have hT' : ((qtime*T' : ℝ≥0) : ℝ≥0∞) < lampertiTotal (-θ) y ζ := by
    have H : (T' : ℝ≥0∞) < B := by simpa only [T', ENNReal.coe_toNNReal hbt] using hB
    rw [show B = _ from rfl, ENNReal.lt_div_iff_mul_lt (Or.inl (by exact_mod_cast hq.ne'))
      (Or.inl ENNReal.coe_ne_top), mul_comm (↑T' : ℝ≥0∞), ← ENNReal.coe_mul] at H
    exact H
  obtain ⟨d, hd, hlower⟩ := live_limit_lower_bound hy hT'
  let ε := d/2
  have hε : 0 < ε := half_pos hd
  refine ⟨ε, hε, fun t ht => (half_le_self hd.le).trans (hlower t (ht.trans htlt.le)), ?_⟩
  obtain ⟨σ, hσ, hu⟩ := hj
  have hσ' := K4Clocks.tendstoUniformly_orderIso_symm hσ
  rw [Metric.tendstoUniformly_iff] at hσ'
  have hu' := Metric.tendstoUniformlyOn_iff.mp (hu T') ε hε
  have hgap : 0 < (T' : ℝ) - T := sub_pos.mpr (NNReal.coe_lt_coe.mpr htlt)
  filter_upwards [hσ' _ hgap, hu'] with n hn hnu
  intro t ht
  let z := (σ n).symm t
  have hz : z ≤ T' := by
    have H : dist z t < (T' : ℝ) - T := by simpa [z, dist_comm] using hn t
    rw [NNReal.dist_eq, abs_lt] at H
    exact NNReal.coe_le_coe.mp (by linarith [H.2, NNReal.coe_le_coe.mpr ht])
  have H := hnu z hz
  change dist (X z) (u n (σ n z)) < ε at H
  rw [show σ n z = t from (σ n).apply_symm_apply t, Real.dist_eq, abs_lt] at H
  dsimp [ε] at H ⊢
  linarith [hlower z hz, H.2]

/-- The height-time cell law from peeling-time scaling and the reciprocal
clock estimate. The two tail conditions are those of inverse sampling. -/
theorem tendstoInLaw_cycleHeight_of_reciprocalClock
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {θ : ℝ} {a d : ℕ → ℝ≥0}
    (ha : Tendsto a atTop atTop) (hd : Tendsto d atTop atTop)
    {qtime speed : ℝ≥0} (hq : 0 < qtime) (hspeed : 0 < speed)
    (h : ℕ → Ω → ℕ → ℕ) (u : ℕ → Ω → ℕ → ℝ)
    (y : Ω → Path) (ζ : Ω → ℝ≥0∞) :
    let τ w := lampertiTotal (-θ) (y w) (ζ w) / (qtime : ℝ≥0∞)
    let B w := lampertiTotal (1 - θ) (y w) (ζ w) / (speed : ℝ≥0∞)
    let X w t := cellProcess (-θ) 1 (y w) (ζ w) (qtime*t)
    let Z w t := cellProcess (1 - θ) 1 (y w) (ζ w) (speed*t)
    let Y l w := sampledPath (d l) (h l w) (u l w)
    let U l w := meshPath (a l) (u l w)
    let H l w := meshPath (a l) (fun j => (h l w j : ℝ≥0) / d l)
    (∀ l, AEPath μ (Y l)) → AEPath μ Z →
    (∀ᵐ w ∂μ, J1Tendsto (fun l => U l w) (X w)) →
    (∀ᵐ w ∂μ, IsCadlag (y w) ∧ IsCadlag (cellProcess (-θ) 1 (y w) (ζ w)) ∧
      (∀ l, Monotone (h l w) ∧ IsCadlag (U l w)) ∧
      SmallAfterEntrance (fun l => u l w) ∧
      (B w < ⊤ → SmallBeforeAbsorption (τ w) (X w))) →
    (∀ᵐ w ∂μ, ∀ T ∈ beforeAbsorption (τ w),
      TendstoUniformlyOn (fun l t => (H l w t : ℝ) - ((qtime : ℝ) / speed) *
        ∫ s in (0 : ℝ)..(t : ℝ), 1 / U l w s.toNNReal) (fun _ => 0) atTop (Iic T)) →
    TendstoInLaw atTop (fun _ => μ) Y μ Z := by
  dsimp only
  intro hY hZ hScaling hPath hApprox
  refine tendstoInLaw_cycleHeight_of_coupling ha hd h u _
    (fun w => lampertiTotal (-θ) (y w) (ζ w) / (qtime : ℝ≥0∞))
    (fun w => lampertiTotal (1 - θ) (y w) (ζ w) / (speed : ℝ≥0∞))
    (fun w => calibratedHeight θ (y w) qtime speed) _ hY hZ hScaling ?_ ?_
  · filter_upwards [hScaling, hPath, hApprox] with w hs hp he
    obtain ⟨hy, hcell, hmesh, htail, hEnd⟩ := hp
    obtain ⟨hcont, hmono, hzero⟩ := calibratedHeight_regular (ζ := ζ w) hy hq hspeed
    have hc : IsCadlag (fun t => cellProcess (-θ) 1 (y w) (ζ w) (qtime*t)) :=
      isCadlag_comp_monotone hcell (continuous_const.mul continuous_id)
        (fun a b hab => mul_le_mul_of_nonneg_left hab qtime.2)
    refine ⟨fun l => (hmesh l).1, hc, ?_, hcont, hzero, hmono,
      calibratedHeight_endpoint hy hq hspeed, htail, hEnd⟩
    intro T hT
    obtain ⟨ε, hε, hl, hln⟩ := eventually_live_lower_bound hy hq hT hs
    exact tendstoUniformlyOn_accumulatedHeight hy hcell hq hspeed hT
      (fun l => meshPath (a l) (u l w)) (fun l => (hmesh l).2) hs hε hl hln
      (fun l => meshPath (a l) (fun j => (h l w j : ℝ≥0) / d l)) (he T hT)
  · filter_upwards [hPath] with w hw
    exact inverseClockPath_calibratedHeight hw.1 hq hspeed

/-- The peeling and height speeds are positive in the dilute range,
and their ratio is the mean turn consumption divided by two. -/
theorem reciprocal_clock_factor {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (hθ : 1 < θ) :
    let qtime := Real.toNNReal (cq c θ)
    let speed := Real.toNNReal (2 * cq c θ / aq q γ)
    0 < qtime ∧ 0 < speed ∧ (qtime : ℝ) / (speed : ℝ) = aq q γ / 2 := by
  dsimp only
  have ha : 0 < aq q γ := by
    unfold aq
    have H := ENNReal.toReal_nonneg (a := aqSeries q γ)
    linarith
  have hcos : 0 < Real.cos ((1 + θ) * Real.pi) := by
    have hθ' := hq.2.2.2.2.1
    rw [show (1 + θ) * Real.pi = (θ-1)*Real.pi + 2*Real.pi by ring, Real.cos_add_two_pi]
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [Real.pi_pos, mul_pos Real.pi_pos (sub_pos.mpr hθ),
      mul_pos Real.pi_pos (sub_pos.mpr hθ')]
  have hq' : 0 < cq c θ :=
    div_pos (mul_pos Real.pi_pos hq.2.1) (mul_pos (Real.Gamma_pos_of_pos (by linarith)) hcos)
  have hs : 0 < 2 * cq c θ / aq q γ := by positivity
  refine ⟨Real.toNNReal_pos.mpr hq', Real.toNNReal_pos.mpr hs, ?_⟩
  rw [Real.coe_toNNReal _ hq'.le, Real.coe_toNNReal _ hs.le]
  field_simp [hq'.ne', ha.ne']

end GrowthFragmentationMartingales.T68
