/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.RankHistory
public import GrowthFragmentationMartingales.Proofs.T42.TiltedCylinder
public import GrowthFragmentationMartingales.Proofs.T33.BirthClock
public import GrowthFragmentationMartingales.Proofs.T33.BirthRank
public import GrowthFragmentationMartingales.Proofs.T33.BirthSegment

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Probability BGW.Skorokhod
open PlanarMapsGrowthFragmentations.Xi (signedJump)

namespace GrowthFragmentationMartingales.N21

open N4 (preJumpPath)

variable {Ω : Type*} [MeasurableSpace Ω] {c : Characteristics} {α ω : ℝ}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
  {μ : Measure Ω} {P : Measure (Ω × (ℕ → ℕ))}

private theorem ae_driver_lifetime_pos (h : IsCellDriving c ξ ζ μ) (u : Ulam) :
    ∀ᵐ w ∂μ, 0 < ζ w u := by
  let := (h.isDriver u).isProbabilityMeasure
  apply (ae_iff_measure_eq
    (measurableSet_lt measurable_const (h.isDriver u).measurable_lifetime).nullMeasurableSet).mpr
  simpa using (h.isDriver u).lifetime_gt 0

private noncomputable def singletonAddress : ℕ ≃ {u : Ulam // u.length = 1} :=
  Equiv.ofBijective (fun j => ⟨[j], rfl⟩) ⟨
    fun _ _ he => by simpa using congrArg Subtype.val he,
    fun u => by
      obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp u.2
      exact ⟨j, Subtype.ext hj.symm⟩⟩

/-- The first tagged segment, including the birth time and size of the selected daughter,
has the normalized birth-power-weighted law of the root cell's daughter births. -/
theorem lintegral_tiltedFirstSegment (h : IsCellDriving c ξ ζ μ)
    (hP : IsTiltedLaw α 1 ξ ζ μ ω P) {F : (ℝ≥0 × Path) × ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (((negJumpTime (cell α 1 (ξ p.1) (ζ p.1) []) (p.2 0)).toNNReal,
      preJumpPath (cell α 1 (ξ p.1) (ζ p.1) [])
        (negJumpTime (cell α 1 (ξ p.1) (ζ p.1) []) (p.2 0)).toNNReal),
      negJumpSize (cell α 1 (ξ p.1) (ζ p.1) []) (p.2 0)) ∂P) =
      ∫⁻ w, ∑' j : ℕ,
        if negJumpTime (cell α 1 (ξ w) (ζ w) []) j ≠ ⊤ then
          ENNReal.ofReal (negJumpSize (cell α 1 (ξ w) (ζ w) []) j ^ ω) *
            F (((negJumpTime (cell α 1 (ξ w) (ζ w) []) j).toNNReal,
              preJumpPath (cell α 1 (ξ w) (ζ w) [])
                (negJumpTime (cell α 1 (ξ w) (ζ w) []) j).toNNReal),
              negJumpSize (cell α 1 (ξ w) (ζ w) []) j) else 0 ∂μ := by
  let f (w : Ω) := cell α 1 (ξ w) (ζ w) []
  let β (j : ℕ) (w : Ω) := negJumpTime (f w) j
  let z (j : ℕ) (w : Ω) := negJumpSize (f w) j
  let test (j : ℕ) (w : Ω) :=
    F (((β j w).toNNReal, preJumpPath (f w) (β j w).toNNReal), z j w)
  let J (u : Ulam) := test (u.headD 0)
  have hrank (j : ℕ) : Measurable[genFiltration α 1 ξ ζ 0] (β j) ∧
      Measurable[genFiltration α 1 ξ ζ 0] (z j) :=
    @measurable_ranked_birth_of_cell_history Ω (genFiltration α 1 ξ ζ 0) α f
      (measurable_cell_eval_generation (u := []) (by simp))
      (fun w => ⟨1, ξ w [], ζ w [], (h.isDriver []).cadlag w, rfl⟩) j
  have hEval (t : ℝ≥0) : Measurable[genFiltration α 1 ξ ζ 0] (fun w => f w t) :=
    measurable_cell_eval_generation (u := []) (by simp) t
  have htest (j : ℕ) : Measurable[genFiltration α 1 ξ ζ 0] (test j) := by
    let := genFiltration α 1 ξ ζ 0
    have hj := hrank j
    have hb := hj.1.ennreal_toNNReal
    have hpre : Measurable (fun w => preJumpPath (f w) (β j w).toNNReal) :=
      Measurable.of_eval fun t =>
        (hEval t).ite
          (measurableSet_lt measurable_const hb) measurable_const
    exact hF.comp ((hb.prodMk hpre).prodMk hj.2)
  have hJ (u : Ulam) : Measurable[genFiltration α 1 ξ ζ 0] (J u) := htest _
  have he (ℓ : ℕ → ℕ) : leafAncestor ℓ (0 + 1) = [ℓ 0] := by
    rw [leafAncestor_succ, leafAncestor_zero]
  have hid := lintegral_tiltedGeneration h hP 0 (F := J) hJ
  simp only [he, J, List.headD_cons, Nat.zero_add, Real.one_rpow, ENNReal.ofReal_one, one_mul] at hid
  change (∫⁻ p, test (p.2 0) p.1 ∂P) = _
  rw [hid, ← singletonAddress.tsum_eq]
  let K (j : ℕ) (w : Ω) := if β j w ≠ ⊤ then
    ENNReal.ofReal (z j w ^ ω) * test j w else 0
  have hK (j : ℕ) : Measurable[genFiltration α 1 ξ ζ 0] (K j) := by
    let := genFiltration α 1 ξ ζ 0
    have hj := hrank j
    exact ((hj.2.pow_const ω).ennreal_ofReal.mul (htest j)).ite
      (measurableSet_eq_fun hj.1 measurable_const).compl measurable_const
  have hK' (j : ℕ) : AEMeasurable (K j) μ :=
    ((hK j).mono (genFiltration_le h 0) le_rfl).aemeasurable
  rw [lintegral_tsum hK']
  apply tsum_congr
  intro j
  change (∫⁻ w, (if 0 < cell α 1 (ξ w) (ζ w) [j] 0 then
    ENNReal.ofReal (cell α 1 (ξ w) (ζ w) [j] 0 ^ ω) else 0) *
      test j w ∂μ) = ∫⁻ w, K j w ∂μ
  apply lintegral_congr_ae
  filter_upwards [ae_driver_lifetime_pos h [j]] with w hw
  by_cases hb : β j w = ⊤
  · have hn : ¬ ∃ s, IsRankedNegJump (f w) j s :=
      mt N6.negJumpTime_ne_top_iff.mpr (not_not_intro hb)
    have hz : z j w = 0 := by simp [z, negJumpSize, hn]
    have hc : cell α 1 (ξ w) (ζ w) [j] 0 = 0 := by
      change cellProcess α (z j w) (ξ w [j]) (ζ w [j]) 0 = 0
      simp [hz, cellProcess]
    simp [hc, K, hb]
  · obtain ⟨s, hs⟩ := N6.negJumpTime_ne_top_iff.mp hb
    have hpos : 0 < z j w := by
      change 0 < negJumpSize (f w) j
      rw [N6.negJumpSize_of_rank hs]
      exact hs.1
    have hc : cell α 1 (ξ w) (ζ w) [j] 0 = z j w := by
      change cellProcess α (z j w) (ξ w [j]) (ζ w [j]) 0 = z j w
      have hh := N5.cellProcess_eventTime (α := α) ((h.isDriver [j]).cadlag w) hpos (s := 0)
        (show (↑(0 : ℝ≥0) : ℝ≥0∞) < ζ w [j] by simpa using hw)
      simpa [(h.isDriver [j]).zero w] using hh
    simp [hc, hpos, K, hb]

/-- The selected first segment is the physical first-switch segment given by the
Esscher mother and the daughter marks. -/
theorem lintegral_tiltedFirstSegment_eq_esscher {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} {η : Ω' → Path} {ζ' : Ω' → ℝ≥0∞}
    {r : ℝ} (hw : 0 < ω) (hroot : c.kappa ω = 0)
    (hneg : c.levy (Iio 0) ≠ 0) (hr : 0 < r)
    (hstrip : ∀ q ∈ Icc 0 r, c.Psi (q + ω) ≠ ⊤)
    (h : IsCellDriving c ξ ζ μ) (hP : IsTiltedLaw α 1 ξ ζ μ ω P) {hexp}
    (hη : IsDriver (N13.esscherCharacteristics c ω hw (hroot.symm ▸ EReal.zero_ne_top) hexp) η ζ' ν)
    {F : (ℝ≥0 × Path) × ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (((negJumpTime (cell α 1 (ξ p.1) (ζ p.1) []) (p.2 0)).toNNReal,
      preJumpPath (cell α 1 (ξ p.1) (ζ p.1) [])
        (negJumpTime (cell α 1 (ξ p.1) (ζ p.1) []) (p.2 0)).toNNReal),
      negJumpSize (cell α 1 (ξ p.1) (ζ p.1) []) (p.2 0)) ∂P) =
      ∫⁻ s in Ioi (0 : ℝ≥0), ENNReal.ofReal (Real.exp (s * (c.Psi ω).toReal)) *
        (∫⁻ v, ∫⁻ z, F ((N5.eventTime α 1 (η v) s,
          preJumpPath (cellProcess α 1 (η v) ⊤) (N5.eventTime α 1 (η v) s)),
          Real.exp (η v s + z)) ∂N13.daughterLevy c ω ∂ν) ∂lebNN := by
  classical
  rw [lintegral_tiltedFirstSegment h hP hF]
  let hξ := h.isDriver []
  obtain ⟨B, hB, hBe⟩ := N13.exists_measurable_eventTime_history α 1
  choose D hD hDe using fun t : ℝ≥0 => N13.exists_measurable_cellProcess_history (α := α)
    (x := 1) one_pos t
  let C (p : ℝ≥0 × Path) (t : ℝ≥0) := if t < B p then D t p else 0
  have hC : Measurable C := Measurable.of_eval fun t =>
    (hD t).ite (measurableSet_lt measurable_const hB) measurable_const
  have hCe (f : DLoc) (s : ℝ≥0) (l : ℝ≥0∞) (hs : (s : ℝ≥0∞) < l) :
      C (s, preJumpPath f.1 s) = preJumpPath (cellProcess α 1 f.1 l) (N5.eventTime α 1 f.1 s) := by
    funext t
    by_cases ht : t < N5.eventTime α 1 f.1 s
    · simp [C, hBe, preJumpPath, ht, hDe t f s l hs ht]
    · simp [C, hBe, preJumpPath, ht]
  let H (p : (ℝ≥0 × Path) × ℝ) :=
    F ((B p.1, C p.1), Real.exp (N13.historyLeftValue p.1 + p.2))
  have hH : Measurable H := hF.comp
    (((hB.prodMk hC).comp measurable_fst).prodMk
      (((N13.measurable_historyLeftValue.comp measurable_fst).add measurable_snd).exp))
  have hQ : ∀ᵐ w ∂μ, jumpPowerSum (cell α 1 (ξ w) (ζ w) []) ω ⊤ ≠ ⊤ := by
    have hm : Measurable (fun w => N5.driverJumpPowerSum ω (ξ w []) (ζ w []) ⊤) :=
      (N5.measurable_driverJumpPowerSum ω ⊤).comp
        (hξ.measurable_lifetime.prodMk (N4.measurable_driverPath hξ))
    have hmean := N5.lintegral_driverJumpPowerSum_top hξ ⟨hw.le, hroot⟩ hneg
    filter_upwards [ae_lt_top hm (by rw [hmean]; exact ENNReal.one_ne_top)] with w hv
    rw [cell, N5.jumpPowerSum_top_eq_driver (hξ.cadlag w) one_pos]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv.ne
  calc
    _ = N13.birthBiasedSegmentIntegral μ (fun w => ξ w []) (fun w => ζ w []) ω H := by
      unfold N13.birthBiasedSegmentIntegral
      apply lintegral_congr_ae
      filter_upwards [hQ] with w hw'
      let f := cellProcess α 1 (ξ w []) (ζ w [])
      have hsum := N13.tsum_daughters_eq_driver (hξ.cadlag w) one_pos hw.le hw'
        (fun s z => ENNReal.ofReal (z ^ ω) * F ((s, preJumpPath f s), z))
      refine Eq.trans ?_ (hsum.trans ?_)
      · apply tsum_congr
        intro j
        by_cases hj : negJumpTime (cell α 1 (ξ w) (ζ w) []) j ≠ ⊤
        · rw [ite_eq_left hj, ite_eq_left (show negJumpTime f j ≠ ⊤ from hj)]
          rfl
        · rw [ite_eq_right hj, ite_eq_right (show ¬ negJumpTime f j ≠ ⊤ from hj)]
      · apply tsum_congr
        intro s
        by_cases hs : (s.1 : ℝ≥0∞) < ζ w [] ∧ signedJump (ξ w []) s.1 < 0
        · simp only [hs, H, N13.historyLeftValue_eq (hξ.cadlag w) s.2.1, one_mul]
          rw [Real.exp_add, N2Shift.jumpMap, Real.exp_log (sub_pos.mpr (Real.exp_lt_one_iff.mpr hs.2))]
          have ht := hBe (N4.driverPath hξ w) s.1
          have hpre := hCe (N4.driverPath hξ w) s.1 (ζ w []) hs.1
          change B (s.1, preJumpPath (ξ w []) s.1) = _ at ht
          change C (s.1, preJumpPath (ξ w []) s.1) = _ at hpre
          simp only [ht, hpre, f, N4.driverPath]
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
      change B (s, preJumpPath (η v) s) = _ at ht
      change C (s, preJumpPath (η v) s) = _ at hpre
      simp only [H, ht, hpre, N13.historyLeftValue_eq (hη.cadlag v) hs, hleft, N4.driverPath]

end GrowthFragmentationMartingales.N21
