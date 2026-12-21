/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.ClockCalibration
public import GrowthFragmentationMartingales.Proofs.P66.DriverDirection

public section

open MeasureTheory Filter Set PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68

open LampertiPath K4InverseSampling

/-- An unkilled driver that drifts to minus infinity gives a cell that
stays small near absorption and afterwards. -/
theorem smallBeforeAbsorption_cellProcess_top {θ : ℝ} {y : Path} (hy : IsCadlag y)
    (hdecay : Tendsto y atTop atBot) {qtime : ℝ≥0} (hq : 0 < qtime) :
    SmallBeforeAbsorption (lampertiTotal (-θ) y ⊤ / qtime)
      (fun t => cellProcess (-θ) 1 y ⊤ (qtime*t)) := by
  intro ε hε
  obtain ⟨U, hU⟩ := eventually_atTop.1 (hdecay.eventually_lt_atBot (Real.log ε))
  let v := U + 1
  let T := (clock θ y v).toNNReal / qtime
  have hT : qtime * T = (clock θ y v).toNNReal := mul_div_cancel₀ _ hq.ne'
  have hlive (t : ℝ≥0) :
      t ∈ beforeAbsorption (lampertiTotal (-θ) y ⊤ / qtime) ↔
      ((qtime*t : ℝ≥0) : ℝ≥0∞) < lifetime θ y := by
    rw [before_div_iff hq, N5.lampertiTotal_top, neg_neg]
  have hlt : T ∈ beforeAbsorption (lampertiTotal (-θ) y ⊤ / qtime) := by
    rw [hlive, hT, ENNReal.coe_toNNReal (clock_ne_top hy _)]
    exact clock_lt_lifetime hy v
  have hv : 0 < (clock θ y v).toNNReal := by
    rw [← ENNReal.coe_pos, ENNReal.coe_toNNReal (clock_ne_top hy _), ← clock_zero (γ := θ)]
    exact strictMono_clock hy (by dsimp [v]; positivity)
  refine ⟨T, hlt, div_pos hv hq, ?_⟩
  intro t ht
  change |cellProcess (-θ) 1 y ⊤ (qtime*t)| < ε
  have hscale : N5.clockScale (-θ) 1 = 1 := by simp [N5.clockScale]
  rw [N5.cellProcess_eq_inverse hy zero_lt_one, hscale, one_mul, neg_neg,
    N5.lampertiTotal_top, neg_neg]
  split
  · rename_i h
    have H := (strictMonoOn_inverseClock hy).monotoneOn
      ((hlive T).mp hlt) h (mul_le_mul_of_nonneg_left ht qtime.2)
    rw [hT, inverseClock_clock hy] at H
    rw [one_mul, abs_of_pos (Real.exp_pos _), ← Real.exp_log hε]
    exact Real.exp_lt_exp.mpr (hU _ ((le_self_add (a := U) (b := 1)).trans H))
  · simpa

/-- Negative Laplace exponent and the corresponding perimeter Lévy
identification supply the continuous tail condition in the inverse-clock
coupling. -/
theorem ae_smallBeforeAbsorption_of_Psi_neg {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : P66.PerimeterRule) {ch : Characteristics}
    (hσ : ch.sigmaSq = 0) (hk : ch.killing = 0)
    (hl : P66.perimeterJumpMeasure rule c θ = ENNReal.ofReal (cq c θ) • ch.levy)
    {r : ℝ} (hr : 0 < r) (hneg : ch.Psi r < 0)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver ch ξ ζ μ) :
    ∀ᵐ w ∂μ, SmallBeforeAbsorption (lampertiTotal (-θ) (ξ w) (ζ w) / (cq c θ).toNNReal)
      (fun t => cellProcess (-θ) 1 (ξ w) (ζ w) ((cq c θ).toNNReal*t)) := by
  let a := (cq c θ).toNNReal
  have ha : 0 < a := Real.toNNReal_pos.mpr (P66.cq_pos hq)
  have hc : Tendsto (fun t : ℝ≥0 => t / a) atTop atTop := by
    simpa only [div_eq_mul_inv, mul_comm, id_eq] using
      (tendsto_const_mul_atTop_of_pos (α := ℝ≥0) (inv_pos.mpr ha)).mpr tendsto_id
  filter_upwards [P66.driver_driftsToBot_of_Psi_neg hq rule hσ hk hl hr hneg hξ,
    DriverLLN.ae_lifetime_eq_top ch ξ ζ μ hξ hk] with w hw hz
  have hdecay : Tendsto (ξ w) atTop atBot := by
    change Tendsto (fun t => ξ w (a*t)) atTop atBot at hw
    have H := hw.comp hc
    simpa only [Function.comp_def, mul_div_cancel₀ _ ha.ne'] using H
  rw [hz]
  exact smallBeforeAbsorption_cellProcess_top (hξ.cadlag w) hdecay ha

/-- For a driver drifting to positive infinity the height lifetime is
infinite at the dilute height exponent. -/
theorem lampertiTotal_height_top_of_drift {θ : ℝ} (hθ : 1 < θ) {y : Path}
    (hy : Tendsto y atTop atTop) : lampertiTotal (1 - θ) y ⊤ = ⊤ := by
  obtain ⟨U, hU⟩ := eventually_atTop.1 (hy.eventually_ge_atTop (0 : ℝ))
  have hnon (s : ℝ) (hs : s ∈ Ioi (U : ℝ)) :
      0 ≤ (-(1 - θ)) * y s.toNNReal := by
    have H : U ≤ s.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (U.2.trans hs.le)]
      exact hs.le
    exact mul_nonneg (by linarith) (hU _ H)
  rw [N5.lampertiTotal_top, lifetime]
  apply top_unique
  calc
    ⊤ = ∫⁻ s in Ioi (U : ℝ), (1 : ℝ≥0∞) := by simp
    _ ≤ ∫⁻ s in Ioi (U : ℝ), ENNReal.ofReal (Real.exp (-(1-θ) * y s.toNNReal)) := by
      apply setLIntegral_mono' measurableSet_Ioi
      intro s hs
      exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp_iff.mpr (hnon s hs))
    _ ≤ _ := lintegral_mono_set (Ioi_subset_Ioi U.2)

/-- The upper shift has infinite height lifetime almost surely. -/
theorem ae_upper_height_lifetime_top {θ : ℝ} (hθ : 1 < θ)
    {cL cp : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ + 3 / 2))
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver cp ξ ζ μ) :
    ∀ᵐ w ∂μ, lampertiTotal (1 - θ) (ξ w) (ζ w) = ⊤ := by
  obtain ⟨hr, _⟩ := P52.roots_of_kappaTheta (by linarith) hL.2.2
  have hkill := N13.killing_eq_zero_of_shift hr.2.2.1 hp
  have hzero : cp.Psi 0 = 0 := by rw [hp 0 le_rfl, zero_add, hr.2.2.1]
  obtain ⟨d, hd, hder⟩ := hr.2.2.2
  have hder' : HasDerivWithinAt (fun z => (cp.Psi z).toReal) d (Ici 0) 0 := by
    have hs : HasDerivAt (fun z : ℝ => z + (θ + 3 / 2)) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).add_const _
    have hder₀ : HasDerivAt cL.kappaReal d ((fun z : ℝ => z + (θ + 3 / 2)) 0) := by
      simpa only [zero_add] using hder
    have hh := hder₀.comp 0 hs
    rw [mul_one] at hh
    apply hh.hasDerivWithinAt.congr
    · intro z hz
      rw [hp z hz]
      rfl
    · simp [Characteristics.kappaReal, hzero, hr.2.2.1]
  filter_upwards [driver_tendsto_atTop cp hkill hzero ⟨d, hd, hder'⟩ μ ξ ζ hξ] with w hw
  rw [hw.1]
  exact lampertiTotal_height_top_of_drift hθ hw.2

/-- For the ordinary and pointed limiting cells, the continuous
absorption condition follows from the identified perimeter limits. -/
theorem ae_smallBeforeAbsorption_largest_pointed {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {cL cp cm : Characteristics}
    (hL : IsKappaThetaCell θ cL) (hp : cp.IsShiftOf cL (θ+3/2))
    (hm : cm.IsShiftOf cL (θ+1/2))
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver cL ξ ζ μ)
    {Ωm : Type} [MeasurableSpace Ωm] {μm : Measure Ωm} {η : Ωm → Path} {ζm : Ωm → ℝ≥0∞}
    (hη : IsDriver cm η ζm μm) :
    (∀ᵐ w ∂μ, SmallBeforeAbsorption (lampertiTotal (-θ) (ξ w) (ζ w) / (cq c θ).toNNReal)
      (fun t => cellProcess (-θ) 1 (ξ w) (ζ w) ((cq c θ).toNNReal*t))) ∧
    (∀ᵐ w ∂μm, SmallBeforeAbsorption (lampertiTotal (-θ) (η w) (ζm w) / (cq c θ).toNNReal)
      (fun t => cellProcess (-θ) 1 (η w) (ζm w) ((cq c θ).toNNReal*t))) := by
  have hθ : θ ∈ Ioo (1/2 : ℝ) (3/2) := ⟨hq.2.2.2.1, hq.2.2.2.2.1⟩
  obtain ⟨_, hl, hml⟩ := P66.perimeterJumpMeasure_eq_characteristics hq hL hp hm
  obtain ⟨hσ, _⟩ := P66.kappaThetaCell_data hθ hL
  obtain ⟨_, ⟨hσm, hkm, _, _⟩⟩ := P66.kappaTheta_shifts_data hθ hL hp hm
  obtain ⟨hn, hmn⟩ := P66.largest_lower_Psi_neg hθ.1 hL hm
  exact ⟨ae_smallBeforeAbsorption_of_Psi_neg hq .largest hσ hL.1 hl (by linarith [hθ.1]) hn hξ,
    ae_smallBeforeAbsorption_of_Psi_neg hq .pointed hσm hkm hml (by norm_num) hmn hη⟩

end GrowthFragmentationMartingales.T68
