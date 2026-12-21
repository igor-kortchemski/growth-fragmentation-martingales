/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.NormalizedLabelLaw
public import GrowthFragmentationMartingales.Proofs.T42.SwitchTrajectory

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

open N6

/-- At the root, replacing the tested side populations by their means gives
the same birth-weighted integral, with an arbitrary test of the segment. -/
theorem lintegral_rootSide_means {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (D₀ : DrivingArray)
    (x : PositiveMass) {α q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (e : ℕ → JumpCutIndex) (he : Function.Surjective e) (S : Finset ℕ)
    {C : TagSegment → ℝ≥0∞} (hC : Measurable C)
    {B : ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞} (hB : ∀ j, Measurable (B j))
    {A : Ω → ℕ → ℕ → ℝ} (hA : ∀ j r, Measurable (fun w => A w j r))
    (hAe : ∀ w j r, negJumpTime (motherPath α x.1 (drivingArray hξ w [])) j ≠ ⊤ →
      A w j r = labelJumpSize α x.1 (ξ w) (ζ w) (fun _ => j) 0 r) :
    let Y := drivingArray hξ
    let M := μ.map Y
    let Z := (ENNReal.ofReal (x.1 ^ q))⁻¹
    Z * (∫⁻ w, ∑' j, N20.daughterBirthWeight α q x.1 (Y w []) j *
      rootRankLabelTest α x.1 S (fun p => C p.1) B (Y w) j ∂μ) =
    Z * ∫⁻ w, ∑' j, N20.daughterBirthWeight α q x.1 (Y w []) j *
      (C (birthSegment α x.1 (Y w []) j) *
        ∏ r ∈ S, arrayPopMean α M (B r) (A w j r)) ∂μ := by
  let := (hξ.isDriver []).isProbabilityMeasure
  let M := μ.map (drivingArray hξ)
  let : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (μ.map _))
  let d (w : Ω) := drivingArray hξ w []
  let H (n : ℕ) (w : Ω) := jumpCutHistory (e n) (d w).1
  let U (n : ℕ) := {w | firstLiveJump e n (d w)}
  let W := switchBirthWeight α q x.2
  let Z := (ENNReal.ofReal (x.1 ^ q))⁻¹
  let K (p : SwitchHistory × DrivingArray) := C (switchBirthSegment α x.2 p.1)
  let F (w : Ω) (j : ℕ) := C (birthSegment α x.1 (d w) j) *
    ∏ r ∈ S, arrayPopMean α M (B r) (A w j r)
  have hd : Measurable d := (measurable_pi_apply []).comp (measurable_drivingArray hξ)
  have hK : Measurable K := hC.comp ((measurable_switchBirthSegment α x.2).comp measurable_fst)
  have hm := measurable_labelSwitchMean α x.2 M S hK hB
  have hW : Measurable W := measurable_switchBirthWeight α q x.2
  have hZW : Measurable (fun a => Z * W a) := measurable_const.mul hW
  have hTest : Measurable (fun a => W a * labelSwitchMean α x.2 M S K B a) := hW.mul hm
  have hF (j : ℕ) : Measurable (fun w => F w j) :=
    (hC.comp ((measurable_birthSegment α).comp
      ((measurable_const.prodMk hd).prodMk measurable_const))).mul
      (S.measurable_prod fun r _ => (measurable_arrayPopMean α M (hB r)).comp (hA j r))
  have hfin := ae_driver_motherJumpPowerSum_ne_top (α := α) (hξ.isDriver []) x.2 hq hneg
  change _ = Z * ∫⁻ w, ∑' j, N20.daughterBirthWeight α q x.1 (d w) j * F w j ∂μ
  refine (lintegral_normalizedRootRankLabelTest hξ D₀ x (α := α) hq hneg e he S
    (T := fun p => C p.1) (hC.comp measurable_fst) hB).trans ?_
  change (∫⁻ a, labelSwitchMean α x.2 M S K B a
    ∂switchHistoryKernel (hξ.isDriver []) e α q x) = _
  rw [switchHistoryKernel_apply, lintegral_withDensity_eq_lintegral_mul _ hZW hm]
  change (∫⁻ a, (Z * W a) * labelSwitchMean α x.2 M S K B a
    ∂cutHistoryMeasure (hξ.isDriver []) e) = _
  simp only [mul_assoc]
  rw [lintegral_const_mul Z hTest, cutHistoryMeasure, lintegral_sum_measure,
    lintegral_daughterBirthWeight_eq_switchCuts x.2 hq.1 e he hd hfin hF]
  congr 1
  apply tsum_congr
  intro n
  have hH : Measurable (H n) := (measurable_jumpCutHistory (e n)).comp hd.fst
  change (∫⁻ a, W a * labelSwitchMean α x.2 M S K B a ∂(μ.restrict (U n)).map (H n)) = _
  rw [lintegral_map hTest hH]
  apply lintegral_congr_ae
  have hU : MeasurableSet (U n) := hd (measurableSet_firstLiveJump e n)
  filter_upwards [ae_restrict_mem hU, ae_restrict_of_ae hfin (s := U n)] with w hw hf
  let a := H n w
  let j := switchOriginalRank α x.1 (e n) (d w)
  change W a * labelSwitchMean α x.2 M S K B a = W a * F w j
  by_cases hp : 0 < switchBirthSize α x.2 a
  · have ht := negJumpTime_switchOriginalRank x.2 hq.1 (e n) (d w) hw.2 hf hp
    have hh := switchBirthSegment_eq_birthSegment x.2 (e n) (d w) hw.2 ht
    have hactive : ∃ k, negJumpTime (switchPrefix α x.2 a).1 k = (switchAge α x.1 a : ℝ≥0∞) :=
      (switchSelected_iff_active x.2 hq.1 (e n) (d w) hw.2 hf .tagged).mp
        ⟨ENNReal.coe_ne_top, j, ht⟩
    simp only [labelSwitchMean, hactive, ite_true, K, lintegral_const, measure_univ,
      mul_one, F]
    rw [hh]
    congr 2
    apply Finset.prod_congr rfl
    intro r _
    have hr := prefixSidePopulation_eq_sideFamily (drivingArray hξ w)
      (ℓ := fun _ => j) (n := 0) (r := r) D₀ (e n) hq.1 ENNReal.zero_ne_top ht x.2 hw.2 hf
    have hsz : prefixLabelJumpSize (switchAge α x.1 a) (switchPrefix α x.2 a).1 r = A w j r :=
      hr.1.trans (hAe w j r (ht.trans_ne ENNReal.coe_ne_top)).symm
    rw [← hsz]
    split_ifs with h
    · have hzero : prefixLabelJumpSize (switchAge α x.1 a) (switchPrefix α x.2 a).1 r = 0 := by
        unfold prefixLabelJumpSize
        rw [h]
      rw [hzero, arrayPopMean_zero]
    · rfl
  · have hz : W a = 0 := by
      unfold W switchBirthWeight N20.birthWeight
      rw [ite_eq_right hp]
    simp only [hz, zero_mul]

end GrowthFragmentationMartingales.N21
