/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P41.RowTrajectory
public import GrowthFragmentationMartingales.Proofs.T42.FirstSwitch
public import GrowthFragmentationMartingales.Proofs.T33.Reduction

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open BGW.Probability BGW.Skorokhod
open PlanarMapsGrowthFragmentations.Xi (signedJump)

namespace GrowthFragmentationMartingales.N21

open N4 (preJumpPath)
open N6 (KilledDriver)

local instance : MeasurableSpace Ulam := ⊤

/-- Duration, strict history and next starting mass for one segment of the tag. -/
abbrev TagSegment := (ℝ≥0 × Path) × ℝ

/-- Extract the strict history and daughter mark at the chosen birth. -/
@[expose] noncomputable def birthSegment (α x : ℝ) (d : KilledDriver) (j : ℕ) : TagSegment :=
  let f := cellProcess α x d.1.1 d.2
  let b := (negJumpTime f j).toNNReal
  ((b, preJumpPath f b), negJumpSize f j)

theorem measurable_birthSegment (α : ℝ) :
    Measurable (fun p : (ℝ × KilledDriver) × ℕ => birthSegment α p.1.1 p.1.2 p.2) := by
  apply measurable_from_prod_countable_left
  intro j
  let f (p : ℝ × KilledDriver) := cellProcess α p.1 p.2.1.1 p.2.2
  have hf (t : ℝ≥0) : Measurable (fun p => f p t) :=
    N6.measurable_cellProcess_eval measurable_fst measurable_snd.fst measurable_snd.snd
      measurable_const α
  obtain ⟨hb, hz⟩ := N6.measurable_ranked_cellProcess measurable_fst measurable_snd.fst
    measurable_snd.snd α j
  have hpre : Measurable (fun p => preJumpPath (f p) (negJumpTime (f p) j).toNNReal) :=
    Measurable.of_eval fun t => (hf t).ite (measurableSet_lt measurable_const hb.ennreal_toNNReal)
      measurable_const
  exact (hb.ennreal_toNNReal.prodMk hpre).prodMk hz

private theorem lintegral_weighted_segment_eq_esscher
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {c : Characteristics}
    {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} {η : Ω' → Path} {ζ' : Ω' → ℝ≥0∞}
    {α x w r : ℝ} (hx : 0 < x) (hw : 0 < w) (hroot : c.kappa w = 0)
    (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) (hr : 0 < r)
    (hstrip : ∀ q ∈ Icc 0 r, c.Psi (q + w) ≠ ⊤) (hξ : IsDriver c ξ ζ μ) {hexp}
    (hη : IsDriver (N13.esscherCharacteristics c w hw (hroot.symm ▸ EReal.zero_ne_top) hexp) η ζ' ν)
    {F : TagSegment → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ v, ∑' j, let f := cellProcess α x (ξ v) (ζ v)
        if negJumpTime f j ≠ ⊤ then N13.relativePower x w (negJumpSize f j) *
          F (((negJumpTime f j).toNNReal, preJumpPath f (negJumpTime f j).toNNReal), negJumpSize f j)
        else 0 ∂μ) =
      ∫⁻ s in Ioi (0 : ℝ≥0), ENNReal.ofReal (Real.exp (s * (c.Psi w).toReal)) *
        (∫⁻ v, ∫⁻ z, F ((N5.eventTime α x (η v) s,
          preJumpPath (cellProcess α x (η v) ⊤) (N5.eventTime α x (η v) s)),
          x * Real.exp (η v s + z)) ∂N13.daughterLevy c w ∂ν) ∂lebNN := by
  classical
  obtain ⟨B, hB, hBe⟩ := N13.exists_measurable_eventTime_history α x
  choose D hD hDe using fun t : ℝ≥0 => N13.exists_measurable_cellProcess_history (α := α) hx t
  let C (p : ℝ≥0 × Path) (t : ℝ≥0) := if t < B p then D t p else 0
  have hC : Measurable C := Measurable.of_eval fun t =>
    (hD t).ite (measurableSet_lt measurable_const hB) measurable_const
  have hCe (f : DLoc) (s : ℝ≥0) (l : ℝ≥0∞) (hs : (s : ℝ≥0∞) < l) :
      C (s, preJumpPath f.1 s) = preJumpPath (cellProcess α x f.1 l) (N5.eventTime α x f.1 s) := by
    funext t
    by_cases ht : t < N5.eventTime α x f.1 s
    · simp [C, hBe, preJumpPath, ht, hDe t f s l hs ht]
    · simp [C, hBe, preJumpPath, ht]
  let H (p : (ℝ≥0 × Path) × ℝ) :=
    F ((B p.1, C p.1), x * Real.exp (N13.historyLeftValue p.1 + p.2))
  have hH : Measurable H := hF.comp
    (((hB.prodMk hC).comp measurable_fst).prodMk
      (((N13.measurable_historyLeftValue.comp measurable_fst).add measurable_snd).exp.const_mul x))
  have hf : ∀ᵐ v ∂μ, jumpPowerSum (cellProcess α x (ξ v) (ζ v)) w ⊤ ≠ ⊤ := by
    have hm : Measurable (fun v => N5.driverJumpPowerSum w (ξ v) (ζ v) ⊤) :=
      (N5.measurable_driverJumpPowerSum w ⊤).comp
        (hξ.measurable_lifetime.prodMk (N4.measurable_driverPath hξ))
    have hmean := N5.lintegral_driverJumpPowerSum_top hξ ⟨hw.le, hroot⟩ hneg
    filter_upwards [ae_lt_top hm (by rw [hmean]; exact ENNReal.one_ne_top)] with v hv
    rw [N5.jumpPowerSum_top_eq_driver (hξ.cadlag v) hx]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv.ne
  calc
    _ = N13.birthBiasedSegmentIntegral μ ξ ζ w H := by
      unfold N13.birthBiasedSegmentIntegral
      apply lintegral_congr_ae
      filter_upwards [hf] with v hv
      let f := cellProcess α x (ξ v) (ζ v)
      let W (b : ℝ≥0) (z : ℝ) := N13.relativePower x w z * F ((b, preJumpPath f b), z)
      refine Eq.trans ?_ ((N13.tsum_daughters_eq_driver (hξ.cadlag v) hx hw.le hv W).trans ?_)
      · apply tsum_congr
        intro j
        by_cases hj : negJumpTime f j ≠ ⊤
        · rw [ite_eq_left hj]
        · rw [ite_eq_right hj]
      · apply tsum_congr
        intro s
        by_cases hs : (s.1 : ℝ≥0∞) < ζ v ∧ signedJump (ξ v) s.1 < 0
        · simp only [hs.1, hs.2, and_self, ite_true, W, H, N13.historyLeftValue_eq (hξ.cadlag v) s.2.1]
          rw [Real.exp_add, N2Shift.jumpMap, Real.exp_log (N2Shift.one_sub_exp_pos hs.2)]
          have ht := hBe (N4.driverPath hξ v) s.1
          have hpre := hCe (N4.driverPath hξ v) s.1 (ζ v) hs.1
          have hsize :
              (x * Real.exp (Function.leftLim (ξ v) s.1) * (1 - Real.exp (signedJump (ξ v) s.1))) / x =
                Real.exp (Function.leftLim (ξ v) s.1) * (1 - Real.exp (signedJump (ξ v) s.1)) := by
            field_simp [hx.ne']
          simp only [N4.driverPath] at ht hpre
          simp only [ht, hpre, f, N13.relativePower, hsize]
          rw [mul_assoc x]
        · simp [hs]
    _ = _ := by
      rw [N13.birthBiasedSegmentIntegral_eq_esscher hw (hroot.symm ▸ EReal.zero_ne_top)
        hr hstrip hξ hη hH]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := lebNN) measurableSet_Ioi] with s hs
      congr 1
      apply lintegral_congr_ae
      filter_upwards [N4.ae_signedJump_eq_zero hη s] with v hv
      have hleft : Function.leftLim (η v) s = η v s := (sub_eq_zero.mp hv).symm
      have ht := hBe (N4.driverPath hη v) s
      have hpre := hCe (N4.driverPath hη v) s ⊤ ENNReal.coe_lt_top
      simp only [N4.driverPath] at ht hpre
      simp only [H, ht, hpre, N13.historyLeftValue_eq (hη.cadlag v) hs, hleft]

set_option maxHeartbeats 350000 in
/-- The selected segment at an arbitrary positive mass has the physical
Esscher first-switch law. -/
theorem lintegral_daughterSelection_segment_eq_esscher
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {c : Characteristics}
    {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} {η : Ω' → Path} {ζ' : Ω' → ℝ≥0∞}
    {α x w r : ℝ} (hx : 0 < x) (hw : 0 < w) (hroot : c.kappa w = 0)
    (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) (hr : 0 < r)
    (hstrip : ∀ q ∈ Icc 0 r, c.Psi (q + w) ≠ ⊤) (hξ : IsDriver c ξ ζ μ) {hexp}
    (hη : IsDriver (N13.esscherCharacteristics c w hw (hroot.symm ▸ EReal.zero_ne_top) hexp) η ζ' ν)
    {F : TagSegment → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (birthSegment α x (N4.driverPath hξ p.1, ζ p.1) p.2)
        ∂N20.daughterSelectionKernel hξ α w x) =
      ∫⁻ s in Ioi (0 : ℝ≥0), ENNReal.ofReal (Real.exp (s * (c.Psi w).toReal)) *
        (∫⁻ v, ∫⁻ z, F ((N5.eventTime α x (η v) s,
          preJumpPath (cellProcess α x (η v) ⊤) (N5.eventTime α x (η v) s)),
          x * Real.exp (η v s + z)) ∂N13.daughterLevy c w ∂ν) ∂lebNN := by
  let := hξ.isProbabilityMeasure
  let input (p : Ω × ℕ) : (ℝ × KilledDriver) × ℕ := ((x, (N4.driverPath hξ p.1, ζ p.1)), p.2)
  let segment (p : (ℝ × KilledDriver) × ℕ) := birthSegment α p.1.1 p.1.2 p.2
  let E := F ∘ segment ∘ input
  have hm : Measurable (fun v : Ω => (N4.driverPath hξ v, ζ v)) :=
    (N4.measurable_driverPath hξ).prodMk hξ.measurable_lifetime
  have hi : Measurable input :=
    (measurable_const.prodMk (hm.comp measurable_fst)).prodMk measurable_snd
  have hs : Measurable segment := measurable_birthSegment α
  have hE : Measurable E := hF.comp (hs.comp hi)
  have hd := (N20.measurable_daughterSelectionDensity hξ α w).of_uncurry_left (x := x)
  change (∫⁻ p, E p ∂N20.daughterSelectionKernel hξ α w x) = _
  rw [N20.daughterSelectionKernel_apply, lintegral_withDensity_eq_lintegral_mul _ hd hE,
    lintegral_prod _ (hd.mul hE).aemeasurable]
  simp_rw [lintegral_count]
  refine Eq.trans ?_ (lintegral_weighted_segment_eq_esscher hx hw hroot hneg hr hstrip hξ hη hF)
  apply lintegral_congr
  intro v
  apply tsum_congr
  intro j
  let f := cellProcess α x (ξ v) (ζ v)
  let b := negJumpTime f j
  let z := negJumpSize f j
  change N20.daughterSelectionDensity hξ α w x (v, j) * E (v, j) =
    if b ≠ ⊤ then N13.relativePower x w z * E (v, j) else 0
  have hd' : N20.daughterSelectionDensity hξ α w x (v, j) =
      (ENNReal.ofReal (x ^ w))⁻¹ * N20.birthWeight w z := by
    unfold N20.daughterSelectionDensity N20.daughterBirthWeight
    rw [ite_eq_left hx]
    rfl
  rw [hd']
  by_cases hb : b ≠ ⊤
  · obtain ⟨s, hs⟩ := N6.negJumpTime_ne_top_iff.mp hb
    have hz : 0 < z := by
      change 0 < negJumpSize f j
      rw [N6.negJumpSize_of_rank hs]
      exact hs.1
    rw [ite_eq_left hb, N20.birthWeight, ite_eq_left hz, N13.relativePower,
      Real.div_rpow hz.le hx.le, ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hx w),
      div_eq_mul_inv, mul_comm (ENNReal.ofReal (z ^ w))]
  · have hn := mt N6.negJumpTime_ne_top_iff.mpr hb
    have hz : z = 0 := by simp [z, negJumpSize, hn]
    simp [hz, hb, N20.birthWeight]

/-- The selected driver and daughter index in a whole generation row have the
one-parent selection law. -/
theorem map_rowSelection_daughter {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (α q x : ℝ) (u : Ulam) :
    (N20.rowSelectionKernel hξ α q (u, x)).map
      (fun p : (Ulam → Ω) × ℕ => (p.1 u, p.2)) =
        N20.daughterSelectionKernel hξ α q x := by
  let := hξ.isProbabilityMeasure
  let π := Prod.map (fun d : Ulam → Ω => d u) (id : ℕ → ℕ)
  have hπ : Measurable π := (measurable_pi_apply u).prodMap measurable_id
  have hπlaw : ((Measure.infinitePi fun _ : Ulam => μ).prod Measure.count).map π =
      μ.prod (Measure.count : Measure ℕ) := by
    rw [← Measure.map_prod_map _ _ (measurable_pi_apply u) measurable_id,
      (measurePreserving_eval_infinitePi (fun _ : Ulam => μ) u).map_eq, Measure.map_id]
  have hd := (N20.measurable_daughterSelectionDensity hξ α q).of_uncurry_left (x := x)
  ext S hS
  change ((N20.rowSelectionKernel hξ α q (u, x)).map π) S = _
  rw [Measure.map_apply hπ hS, N20.rowSelectionKernel_apply, N20.daughterSelectionKernel_apply,
    withDensity_apply _ (hπ hS), withDensity_apply _ hS,
    ← lintegral_indicator (hπ hS), ← lintegral_indicator hS, ← hπlaw,
    lintegral_map (hd.indicator hS) hπ]
  rfl

end GrowthFragmentationMartingales.N21
