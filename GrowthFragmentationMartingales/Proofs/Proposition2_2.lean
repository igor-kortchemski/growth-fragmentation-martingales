/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.Jumps.Predictable
public import GrowthFragmentationMartingales.Proofs.Jumps.Compensation
public import GrowthFragmentationMartingales.Proofs.P22.CellAdapted
public import GrowthFragmentationMartingales.Proofs.P22.TimeChange
public import GrowthFragmentationMartingales.Proofs.P22.TerminalMoment

/-!
# Proof of `Proposition2_2`

The expected terminal jump sum and the time-change identities for `P0`.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod
open PlanarMapsGrowthFragmentations.LampertiPath

namespace GrowthFragmentationMartingales.N5

open Classical

private theorem alivePow_eq_clockLiveMass {x : ℝ} (hx : 0 < x)
    (α q : ℝ) (t : ℝ≥0) (l : ℝ≥0∞) (f : DLoc) :
    alivePow (cellProcess α x f.1 l) q t = ENNReal.ofReal (x ^ q) * clockLiveMass α x q t l f := by
  rw [alivePow, cellProcess_eq_inverse f.2 hx]
  by_cases ht : ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α f.1 l
  · rw [ite_eq_left ht, clockLiveMass, ite_eq_left ht,
      ite_eq_left (mul_pos hx (Real.exp_pos _)),
      Real.mul_rpow hx.le (Real.exp_pos _).le,
      ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _)]
    simp [clockDriverValue, Real.exp_mul, mul_comm q]
  · rw [ite_eq_right ht, clockLiveMass, ite_eq_right ht, mul_zero, ite_eq_right (lt_irrefl _)]

private theorem jumpPowerSum_eq_past_add_tail {x : ℝ} (hx : 0 < x)
    (α q : ℝ) (t : ℝ≥0) (l : ℝ≥0∞) (f : DLoc) :
    jumpPowerSum (cellProcess α x f.1 l) q ⊤ =
      jumpPowerSum (cellProcess α x f.1 l) q t + ENNReal.ofReal (x ^ q) * clockJumpTail α x q t l f := by
  let d := clockScale α x
  let r := inverseClock (-α) f.1 (d * t)
  by_cases ht : ((d * t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α f.1 l
  · have he : eventTime α x f.1 r = t := eventTime_inverseClock f.2 hx ht
    have hc (s : ℝ≥0) : (eventTime α x f.1 s : ℝ≥0∞) ≤ (t : ℝ≥0∞) ↔
        (s : ℝ≥0∞) ≤ (r : ℝ≥0∞) := by
      rw [ENNReal.coe_le_coe, ENNReal.coe_le_coe, ← he, (eventTime_strictMono f.2 hx).le_iff_le]
    have hJ : jumpPowerSum (cellProcess α x f.1 l) q t =
        ENNReal.ofReal (x ^ q) * driverJumpPowerSum q f.1 l r := by
      rw [jumpPowerSum_eq_driver f.2 hx, driverJumpPowerSum]
      simp_rw [hc]
    rw [jumpPowerSum_top_eq_driver f.2 hx, driverJumpPowerSum_split q f.1 l r,
      hJ, clockJumpTail, ite_eq_left ht, mul_add]
  · rw [clockJumpTail, ite_eq_right ht, mul_zero, add_zero,
      jumpPowerSum_top_eq_driver f.2 hx, jumpPowerSum_eq_driver f.2 hx, driverJumpPowerSum]
    congr 1
    apply tsum_congr
    intro s
    by_cases hs : (s.1 : ℝ≥0∞) < l
    · have hlt : ((d * eventTime α x f.1 s.1 : ℝ≥0) : ℝ≥0∞) < ((d * t : ℝ≥0) : ℝ≥0∞) :=
        ((clockScale_eventTime f.2 hx s.1).trans_lt ((clock_lt_lampertiTotal_iff f.2 s.1).mpr hs)).trans_le
          (le_of_not_gt ht)
      have hst : eventTime α x f.1 s.1 ≤ t := by
        apply le_of_lt
        exact lt_of_mul_lt_mul_left (ENNReal.coe_lt_coe.mp hlt) zero_le
      simp [hs, hst]
    · simp [hs]

end GrowthFragmentationMartingales.N5

namespace GrowthFragmentationMartingales

open Classical N5

/-- Proposition 2.2 (`P0`). -/
theorem proposition2_2_proof : Proposition2_2 := by
  intro c ωp α q x hc hq hx Ω m μ ξ ζ hξ
  let := hξ.isProbabilityMeasure
  let X (w : Ω) := cellProcess α x (ξ w) (ζ w)
  let J (w : Ω) := jumpPowerSum (X w) q ⊤
  have hJmean : ∫⁻ w, J w ∂μ = ENNReal.ofReal (x ^ q) :=
    lintegral_cell_jumpPowerSum_top hξ hq hc.1 hx
  have hJfin : ∫⁻ w, J w ∂μ < ⊤ := hJmean ▸ ENNReal.ofReal_lt_top
  refine ⟨hJfin, ?_⟩
  intro t
  let M := pathFiltration X t
  let _ : MeasurableSpace Ω := m
  let P (w : Ω) := alivePow (X w) q t + jumpPowerSum (X w) q t
  let Z := N4.driverPath hξ
  let S := ENNReal.ofReal (x ^ q)
  have hZ := N4.measurable_driverPath hξ
  have hpair := hξ.measurable_lifetime.prodMk hZ
  have hJ : Measurable J := by
    have he (w : Ω) : J w = S * driverJumpPowerSum q (Z w).1 (ζ w) ⊤ :=
      jumpPowerSum_top_eq_driver (hξ.cadlag w) hx q
    rw [show J = _ from funext he]
    exact measurable_const.mul ((measurable_driverJumpPowerSum q ⊤).comp hpair)
  have hX (s : ℝ≥0) : Measurable (fun w => X w s) :=
    (measurable_dloc_cellProcess hx α s).comp hpair
  have hM : M ≤ m := by
    change (⨆ s ≤ t, MeasurableSpace.comap (fun w => X w s) inferInstance) ≤ m
    exact iSup_le fun s => iSup_le fun _ => (hX s).comap_le
  have hcad := hξ.cadlag
  have hP : Measurable[M] P := by
    let _ : MeasurableSpace Ω := M
    have h : Measurable (fun w => X w t) := measurable_pathFiltration_eval X (le_rfl : t ≤ t)
    have hmass : Measurable[M] (fun w => alivePow (X w) q t) :=
      (h.pow_const q).ennreal_ofReal.ite (measurableSet_lt measurable_const h) measurable_const
    exact hmass.add (measurable_jumpPowerSum_pathFiltration hcad hx q t)
  have hPamb := hP.mono hM le_rfl
  have hEqual (B : Set Ω) (hB : MeasurableSet[M] B) :
      ∫⁻ w in B, P w ∂μ = ∫⁻ w in B, J w ∂μ := by
    let V (w : Ω) (s : Iic t) := X w s.1
    have hcomap : M = MeasurableSpace.comap V inferInstance := pathFiltration_eq_comap_prefix X t
    obtain ⟨D, hD, hBD⟩ := MeasurableSpace.measurableSet_comap.mp (hcomap ▸ hB)
    let K (p : Iic t → ℝ) : ℝ≥0∞ := D.indicator 1 p
    have hK : Measurable K := measurable_const.indicator hD
    have hK1 (p : Iic t → ℝ) : K p ≤ 1 := by by_cases hp : p ∈ D <;> simp [K, hp]
    have htest := lintegral_clockJumpTail_mul_prefix hξ hq hc.1 hx α t hK hK1
    let F (w : Ω) := clockJumpTail α x q t (ζ w) (Z w)
    let G (w : Ω) := clockLiveMass α x q t (ζ w) (Z w)
    have hBa : MeasurableSet B := hM B hB
    have hrestrict (H : Ω → ℝ≥0∞) :
        (∫⁻ w, K (V w) * H w ∂μ) = ∫⁻ w in B, H w ∂μ := by
      rw [← lintegral_indicator hBa]
      apply lintegral_congr
      intro w
      by_cases hw : V w ∈ D
      · have hb : w ∈ B := hBD ▸ hw
        simp [K, hw, hb]
      · have hb : w ∉ B := hBD ▸ hw
        simp [K, hw, hb]
    have hFG : (∫⁻ w in B, S * F w ∂μ) = ∫⁻ w in B, S * G w ∂μ := by
      have hF : Measurable F := (measurable_clockJumpTail α x q t).comp hpair
      have hG : Measurable G := (measurable_clockLiveMass α x q t).comp hpair
      rw [lintegral_const_mul S hF, lintegral_const_mul S hG, ← hrestrict F, ← hrestrict G]
      exact congrArg (S * ·) htest
    have hJT : Measurable (fun w => jumpPowerSum (X w) q t) :=
      (measurable_jumpPowerSum_pathFiltration hcad hx q t).mono hM le_rfl
    have hJsplit (w : Ω) : J w = jumpPowerSum (X w) q t + S * F w :=
      jumpPowerSum_eq_past_add_tail hx α q t (ζ w) (Z w)
    have hPsplit (w : Ω) : P w = jumpPowerSum (X w) q t + S * G w := by
      change alivePow (X w) q t + jumpPowerSum (X w) q t = _
      have hEq : alivePow (X w) q t = S * G w :=
        alivePow_eq_clockLiveMass hx α q t (ζ w) (Z w)
      rw [hEq, add_comm]
    rw [show J = _ from funext hJsplit, show P = _ from funext hPsplit]
    rw [lintegral_add_left hJT, lintegral_add_left hJT, hFG]
  have hPfin : (∫⁻ w, P w ∂μ) < ⊤ := by
    simpa only [Measure.restrict_univ] using
      (hEqual univ MeasurableSet.univ).trans_lt (by simpa only [Measure.restrict_univ] using hJfin)
  have hPi : Integrable (fun w => (P w).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hPamb.aemeasurable hPfin.ne
  have hJi : Integrable (fun w => (J w).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hJ.aemeasurable hJfin.ne
  change (fun w => (P w).toReal) =ᵐ[μ] μ[fun w => (J w).toReal | M]
  refine ae_eq_condExp_of_forall_setIntegral_eq hM hJi (fun _ _ _ => hPi.integrableOn)
    (fun B hB _ => ?_) (hP.ennreal_toReal.stronglyMeasurable.aestronglyMeasurable)
  rw [integral_toReal hPamb.aemeasurable (ae_restrict_of_ae (ae_lt_top hPamb hPfin.ne)),
    integral_toReal hJ.aemeasurable (ae_restrict_of_ae (ae_lt_top hJ hJfin.ne)), hEqual B hB]

end GrowthFragmentationMartingales
