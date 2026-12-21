/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.DepthZeroCell
public import GrowthFragmentationMartingales.Proofs.T68R.OrdinarySplitSuccessor

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

open T68 K4InverseSampling

/-- The calibrated ordinary depth-zero coupling also works for an
arbitrary deterministic sequence of integer cutoffs whose relative
sizes converge to a regular positive level. The same representation
carries the full mesh and clock used for the first split marks. -/
theorem exists_subseq_ordinary_moving_depthZero_of_proposition6_6
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ + 3 / 2)) (hm : cm.IsShiftOf cL (θ + 1 / 2))
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞} (hy : IsDriver cL y ζ μ)
    {Ωp : Type} [MeasurableSpace Ωp] {μp : Measure Ωp} {yp : Ωp → Path} {ζp : Ωp → ℝ≥0∞}
    (hyp : IsDriver cp yp ζp μp)
    {Ωm : Type} [MeasurableSpace Ωm] {μm : Measure Ωm} {ym : Ωm → Path} {ζm : Ωm → ℝ≥0∞}
    (hym : IsDriver cm ym ζm μm)
    (p K : ℕ → ℕ) (hpos : ∀ n, 0 < p n) (hpInf : Tendsto p atTop atTop)
    {b : ℝ} (hb : 0 < b) (hK : Tendsto (fun n => (K n : ℝ) / p n) atTop (𝓝 b))
    (hreg : ∀ᵐ w ∂μ, RegularWatchCutoff b
      (fun t => cellProcess (-θ) 1 (y w) (ζ w) ((cq c θ).toNNReal * t)))
    (hstart : ∀ᵐ w ∂μ, b < cellProcess (-θ) 1 (y w) (ζ w) 0) :
    ∃ (P : Measure (unitInterval × Ω)), IsProbabilityMeasure P ∧ MeasurePreserving Prod.snd P μ ∧
      ∃ (k : ℕ → ℕ) (m : ℕ → unitInterval × Ω → BMap), StrictMono k ∧
        (∀ n, MeasurePreserving (m n) P (boltzmannLaw q (p (k n)))) ∧
        ∀ᵐ w ∂P,
          let a := (cq c θ).toNNReal
          let v := (2 * cq c θ / aq q γ).toNNReal
          let u n i := (layerAlgorithm.perimLargest (m n w) i : ℝ) / p (k n)
          let d n := (p (k n) : ℝ) ^ (θ - 1)
          let A n := Real.toNNReal ((p (k n) : ℝ) * d n)
          let g := fun t => cellProcess (1 - θ) 1 (y w.2) (ζ w.2) (v * t)
          (∀ n, Finite (m n w).Dart) ∧
          J1Tendsto (fun n => meshPath (A n) (u n))
            (fun t => cellProcess (-θ) 1 (y w.2) (ζ w.2) (a * t)) ∧
          (∀ T ∈ beforeAbsorption (lampertiTotal (-θ) (y w.2) (ζ w.2) / a),
            TendstoUniformlyOn (fun n => meshPath (A n) (fun j =>
              (layerWatchHeight (m n w) EdgePeelingAlgorithm.pickLargest j : ℝ≥0) / (d n).toNNReal))
              (calibratedHeight θ (y w.2) a v) atTop (Iic T)) ∧
          J1Tendsto (fun n t => retainedLabelPathAt θ (K (k n)) (p (k n)) (m n w) t [])
            (fun t : ℝ≥0 => if (t : ℝ≥0∞) < watchRetainedStop b b g then g t else 0) := by
  obtain ⟨P, hP, hpr, k, m, hk, hmeas, hlaw, hJ⟩ :=
    T68W.exists_subseq_ordinary_depthZero_of_proposition6_6 h66 hq hθ hL hp hm hy hyp hym
      p hpos hpInf hb hreg hstart
  let a := (cq c θ).toNNReal
  let v := (2 * cq c θ / aq q γ).toNNReal
  let d (n : ℕ) := (p (k n) : ℝ) ^ (θ - 1)
  let A (n : ℕ) := Real.toNNReal ((p (k n) : ℝ) * d n)
  have ⟨ha, hv, _⟩ := reciprocal_clock_factor hq hθ
  have hθI : θ ∈ Ioo (1 / 2 : ℝ) (3 / 2) := ⟨hq.2.2.2.1, hq.2.2.2.2.1⟩
  have ⟨hσ, _⟩ := P66.kappaThetaCell_data hθI hL
  have ⟨_, hLevy, _⟩ := P66.perimeterJumpMeasure_eq_characteristics hq hL hp hm
  have hneg := (P66.largest_lower_Psi_neg hθI.1 hL hm).1
  have hprofile := ae_finite_driver_absorption hq .largest hσ hL.1 hLevy
    (by linarith : 0 < θ + 1) hneg hy (by linarith : 0 < θ)
  have hdpos (n : ℕ) : 0 < d n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hpos (k n))) _
  have hApos (n : ℕ) : 0 < A n :=
    Real.toNNReal_pos.mpr (mul_pos (Nat.cast_pos.mpr (hpos (k n))) (hdpos n))
  have hpow (n : ℕ) : (p (k n) : ℝ) * d n = (p (k n) : ℝ) ^ θ := by
    have H := (Real.rpow_add (Nat.cast_pos.mpr (hpos (k n)) : (0 : ℝ) < p (k n)) 1 (θ - 1)).symm
    rw [Real.rpow_one, show (1 : ℝ) + (θ - 1) = θ by ring] at H
    exact H
  have hinf : Tendsto (fun n => (p (k n) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hpInf.comp hk.tendsto_atTop)
  have hA : Tendsto A atTop atTop := by
    simp only [A, hpow]
    exact Real.tendsto_toNNReal_atTop.comp ((tendsto_rpow_atTop (by linarith : 0 < θ)).comp hinf)
  have hdInf : Tendsto (fun n => (d n).toNNReal) atTop atTop :=
    Real.tendsto_toNNReal_atTop.comp ((tendsto_rpow_atTop (by linarith : 0 < θ - 1)).comp hinf)
  refine ⟨P, hP, hpr, k, m, hk, fun n => ⟨hmeas n, hlaw n⟩, ?_⟩
  filter_upwards [hJ, hpr.quasiMeasurePreserving.ae hreg, hpr.quasiMeasurePreserving.ae hstart,
    hpr.quasiMeasurePreserving.ae hprofile] with w ⟨hf, hmesh, hcal, _⟩ hr hs ⟨hz, hdecay, _⟩
  let : ∀ n, Finite (m n w).Dart := hf
  let F (t : ℝ≥0) := cellProcess (-θ) 1 (y w.2) (ζ w.2) (a * t)
  let G (t : ℝ≥0) := cellProcess (1 - θ) 1 (y w.2) (ζ w.2) (v * t)
  have hyw := hy.cadlag w.2
  have hF : IsCadlag F := by
    have h := SelfSimilarMarkovChains.isCadlag_lamperti hyw θ (Or.inl hdecay)
    have H := isCadlag_comp_monotone h (show Continuous (fun t : ℝ≥0 => a * t) by fun_prop)
      (fun s t hst => mul_le_mul_of_nonneg_left hst (zero_le : 0 ≤ a))
    simpa only [F, Function.comp_def, P66.lamperti_eq_cellProcess_top, ← hz] using H
  have hG : IsCadlag G := by
    have h := SelfSimilarMarkovChains.isCadlag_lamperti hyw (θ - 1) (Or.inl hdecay)
    have H := isCadlag_comp_monotone h (show Continuous (fun t : ℝ≥0 => v * t) by fun_prop)
      (fun s t hst => mul_le_mul_of_nonneg_left hst (zero_le : 0 ≤ v))
    simpa only [G, Function.comp_def, P66.lamperti_eq_cellProcess_top,
      show -(θ - 1) = 1 - θ by ring, ← hz] using H
  obtain ⟨hcont, hmono, hzero⟩ := calibratedHeight_regular (θ := θ) (ζ := ζ w.2) hyw ha hv
  have hEnd : SmallBeforeAbsorption (lampertiTotal (-θ) (y w.2) (ζ w.2) / a) F := by
    change SmallBeforeAbsorption (lampertiTotal (-θ) (y w.2) (ζ w.2) / a)
      (fun t => cellProcess (-θ) 1 (y w.2) (ζ w.2) (a * t))
    rw [hz]
    exact smallBeforeAbsorption_cellProcess_top (θ := θ) hyw hdecay ha
  have hLim := j1Tendsto_retainedLabelPathAt_root_of_coupled_largest_at_positive_cutoffs
    θ (fun n => hpos (k n)) (hpInf.comp hk.tendsto_atTop) (fun n => m n w) (fun n => K (k n))
    hA hApos hF hb hr (by simpa only [F, mul_zero] using hs)
    (hK.comp hk.tendsto_atTop) hdInf hmesh hcal hcont hzero hmono
    (calibratedHeight_endpoint (θ := θ) (ζ := ζ w.2) hyw ha hv) (fun _ => hEnd)
  have he := inverseClockPath_calibratedHeight (θ := θ) (ζ := ζ w.2) hyw ha hv
  rw [inverseClockPath_watchRetainedStop hmono hcont hzero hF (he.symm ▸ hG) hb, he] at hLim
  exact ⟨hf, hmesh, hcal, hLim⟩

theorem cutoffAddresses_zero_eq_nil (a : cutoffAddresses 0) : a.val = [] := by
  have H := a.property
  simpa [cutoffAddresses] using H

/-- The depth-zero ordinary binary law holds along every deterministic
diverging perimeter sequence and every sequence of integer cutoffs
with the same regular limiting fraction. -/
theorem tendstoInLaw_ordinary_binary_depthZero_at_moving_cutoffs
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ + 3 / 2)) (hm : cm.IsShiftOf cL (θ + 1 / 2))
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} {Y : Ω → Ulam → Path} {L : Ω → Ulam → ℝ≥0∞}
    (hy : IsDriver cL (fun w => Y w []) (fun w => L w []) μ)
    {Ωp : Type} [MeasurableSpace Ωp] {μp : Measure Ωp} {yp : Ωp → Path} {ζp : Ωp → ℝ≥0∞}
    (hyp : IsDriver cp yp ζp μp)
    {Ωm : Type} [MeasurableSpace Ωm] {μm : Measure Ωm} {ym : Ωm → Path} {ζm : Ωm → ℝ≥0∞}
    (hym : IsDriver cm ym ζm μm)
    (p K : ℕ → ℕ) (hpos : ∀ n, 0 < p n) (hpInf : Tendsto p atTop atTop)
    {b : ℝ} (hb : 0 < b) (hK : Tendsto (fun n => (K n : ℝ) / p n) atTop (𝓝 b))
    (hreg : ∀ᵐ w ∂μ, RegularWatchCutoff b
      (fun t => cellProcess (-θ) 1 (Y w []) (L w []) ((cq c θ).toNNReal * t)))
    (hstart : ∀ᵐ w ∂μ, b < cellProcess (-θ) 1 (Y w []) (L w []) 0)
    (hcell : ∀ᵐ w ∂μ, ∃ P : ℝ, 0 ≤ P ∧
      jumpPowerSum (cell (1 - θ) 1 (Y w) (L w) []) P ⊤ ≠ ⊤ ∧
      IsCadlag (cell (1 - θ) 1 (Y w) (L w) []) ∧
      (∀ j : ℕ, IsCadlag (Y w [j])) ∧ (∀ j : ℕ, Y w [j] 0 = 0) ∧
      (∀ j : ℕ, 0 < L w [j]) ∧ (∀ t, (retainedBirths (1 - θ) 1 b (Y w) (L w) t).Finite))
    (hZ : AEPath μ (fun w t (a : cutoffAddresses 0) =>
      scaledCellBinaryReadoutAt q c γ θ Y L b w t a.val)) :
    TendstoInLaw atTop (fun n => boltzmannLaw q (p n))
      (fun n m t (a : cutoffAddresses 0) => retainedLabelPathAt θ (K n) (p n) m t a.val)
      μ (fun w t (a : cutoffAddresses 0) => scaledCellBinaryReadoutAt q c γ θ Y L b w t a.val) := by
  apply tendstoInLaw_ordinary_binary_of_marked_readout_couplings 0 hZ
  intro ns hns
  obtain ⟨P, hP, hpr, ms, m, hms, hm, hJ⟩ :=
    exists_subseq_ordinary_moving_depthZero_of_proposition6_6 h66 hq hθ hL hp hm hy hyp hym
      (p ∘ ns) (K ∘ ns) (fun n => hpos (ns n)) (hpInf.comp hns.tendsto_atTop)
      hb (hK.comp hns.tendsto_atTop) hreg hstart
  let j (n : ℕ) := ns (ms n)
  let X (n : ℕ) (w : unitInterval × Ω) := finiteRetainedMarkedReadout (p (j n)) (K (j n)) (m n w)
  have hX (n : ℕ) : MeasurePreserving (X n) P
      ((boltzmannLaw q (p (j n))).map (finiteRetainedMarkedReadout (p (j n)) (K (j n)))) :=
    (Measurable.measurePreserving (measurable_finiteRetainedMarkedReadout _ _) _).comp (hm n)
  refine ⟨ms, hms, unitInterval × Ω, inferInstance, P, hP, X, Prod.snd, hX, hpr, ?_⟩
  have ⟨_, hv, _⟩ := reciprocal_clock_factor hq hθ
  let v := (2 * cq c θ / aq q γ).toNNReal
  filter_upwards [hJ, hpr.quasiMeasurePreserving.ae hcell] with w ⟨hfin, _, _, hroot⟩
    ⟨P₀, hp₀, hpow, hcad, hY, hY0, hL, hbirth⟩
  have hZroot := T68W.cellBinaryReadout_root_scaled_eq hv hb hp₀ hpow hcad hY hY0 hL hbirth
  have hc' (t : ℝ≥0) : (2 * cq c θ / aq q γ * (t : ℝ)).toNNReal = v * t := by
    simpa only [v, mul_comm, Real.toNNReal_coe] using
      (Real.toNNReal_mul (p := (t : ℝ)) (q := 2 * cq c θ / aq q γ) (NNReal.coe_nonneg t))
  let g (t : ℝ≥0) := cellProcess (1 - θ) 1 (Y w.2 []) (L w.2 []) ((2 * cq c θ / aq q γ).toNNReal * t)
  have heq : (fun t : ℝ≥0 => if (t : ℝ≥0∞) < watchRetainedStop b b g then g t else 0) =
      fun t => scaledCellBinaryReadoutAt q c γ θ Y L b w.2 t [] := by
    funext t
    rw [scaledCellBinaryReadoutAt, hc']
    symm
    exact congrFun hZroot t
  change J1Tendsto (fun n t => retainedLabelPathAt θ (K (j n)) (p (j n)) (m n w) t [])
    (fun t : ℝ≥0 => if (t : ℝ≥0∞) < watchRetainedStop b b g then g t else 0) at hroot
  rw [heq] at hroot
  obtain ⟨clock, hc, hlim⟩ := hroot
  refine ⟨clock, hc, fun T => ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hlim T) ε hε] with n hn t ht
  apply (dist_pi_lt_iff hε).2
  intro a
  let : Finite (m n w).Dart := hfin n
  change dist (scaledCellBinaryReadoutAt q c γ θ Y L b w.2 t a.val)
    (sampleMarkedBinary θ (p (j n)) 0 (X n w) (clock n t) a) < ε
  rw [show X n w = finiteRetainedMarkedReadout (p (j n)) (K (j n)) (m n w) from rfl,
    sampleMarkedBinary_eq_retainedLabelPathAt]
  simpa only [cutoffAddresses_zero_eq_nil] using hn t ht

end GrowthFragmentationMartingales.T68R
