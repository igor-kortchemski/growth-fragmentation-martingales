/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.OrdinaryCoupledParents
public import GrowthFragmentationMartingales.Proofs.T68R.OrdinaryCellTests

public section

open Set Filter MeasureTheory ProbabilityTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

open P63 T68 T68W K4InverseSampling N5 N6 N21

set_option maxHeartbeats 450000 in
/-- At every regular cutoff, a further calibrated subsequence
satisfies the finite-depth parent matching and both marginal tests. -/
theorem exists_countable_ordinary_moving_parent_matches
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ + 3 / 2)) (hm : cm.IsShiftOf cL (θ + 1 / 2))
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving cL ξ ζ μ)
    {Ωp : Type} [MeasurableSpace Ωp] {μp : Measure Ωp} {yp : Ωp → Path} {ζp : Ωp → ℝ≥0∞}
    (hyp : IsDriver cp yp ζp μp)
    {Ωm : Type} [MeasurableSpace Ωm] {μm : Measure Ωm} {ym : Ωm → Path} {ζm : Ωm → ℝ≥0∞}
    (hym : IsDriver cm ym ζm μm)
    (D : ℕ) {B : Set ℝ} (hB : B.Countable) :
    ∃ C : Set ℝ, C.Countable ∧ ∀ b ∈ Ioo (0 : ℝ) 1, b ∉ C →
      AEPath μ (fun w t (i : cutoffAddresses (D + 1)) => scaledCellBinaryReadoutAt q c γ θ ξ ζ b w t i.val) ∧
      OrdinaryMovingParentMatches (b := b) hq D μ ξ ζ (Ioo (0 : ℝ) 1 \ B) := by
  classical
  let α := 1 - θ
  let a := (cq c θ).toNNReal
  let v := (2 * cq c θ / aq q γ).toNNReal
  let F (w : Ω) (t : ℝ≥0) := cellProcess (-θ) 1 (ξ w []) (ζ w []) (a * t)
  let g (w : Ω) := cell α 1 (ξ w) (ζ w) []
  let G (w : Ω) (t : ℝ≥0) := g w (v * t)
  let Z (w : Ω) := lampertiTotal (-θ) (ξ w []) (ζ w []) / a
  let clock (w : Ω) := calibratedHeight θ (ξ w []) a v
  let M := μ.map (drivingArray hξ)
  let : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (μ.map (drivingArray hξ)))
  obtain ⟨e, he⟩ := exists_surjective_nat JumpCutIndex
  let D₀ := drivingArray hξ (Classical.choice (inferInstance : Nonempty Ω))
  have ⟨ha, hv, _⟩ := reciprocal_clock_factor hq hθ
  have hθI : θ ∈ Ioo (1 / 2 : ℝ) (3 / 2) := ⟨hq.2.2.2.1, hq.2.2.2.2.1⟩
  have ⟨hσ, _⟩ := P66.kappaThetaCell_data hθI hL
  have ⟨_, hLevy, _⟩ := P66.perimeterJumpMeasure_eq_characteristics hq hL hp hm
  let : NullSingletonClass cL.levy := noAtoms_kappaThetaCell_levy hθI hL
  have hprofile := ae_finite_driver_absorption hq .largest hσ hL.1 hLevy
    (by linarith : 0 < θ + 1) (P66.largest_lower_Psi_neg hθI.1 hL hm).1
    (hξ.isDriver []) (by linarith : 0 < θ)
  obtain ⟨c', hc', had, _⟩ := P52.exists_admissible_kappaTheta_cell ⟨hθI.1, hθI.2.le⟩
  have had' : cL.IsAdmissible (θ + 3 / 2) := (P66.kappaThetaCell_unique hθI.1 hL hc').symm ▸ had
  have hqRoot : cL.IsRoot (θ + 3 / 2) := ⟨had'.2.1.le, had'.2.2.2.1⟩
  have hpath := ae_ordinary_restart_candidate_conditions h66 hq hθ hL hξ
  let Y (A : DrivingArray) (u : Ulam) := canonicalPath (A u)
  let L' (A : DrivingArray) (u : Ulam) := (A u).2
  have hcanonical : IsCellDriving cL Y L' M := isCellDriving_canonical_array hξ
  have hfSmall (r : ℚ) : ∀ᵐ A ∂M, (0 : ℝ) < r →
      {u : Ulam | ∃ t, (r : ℝ) ≤ cellAt α 1 (Y A) (L' A) u t}.Finite := by
    by_cases hr : (0 : ℝ) < r
    · exact (ae_finite_labels_ever_above hcanonical (α := α) had' zero_le_one hr).mono fun _ h _ => h
    · exact ae_of_all _ fun _ h => (hr h).elim
  have hzero (u : Ulam) : ∀ᵐ A ∂M, (A u).1.1 0 = 0 := by
    have H : MeasurableSet {A : DrivingArray | (A u).1.1 0 = 0} :=
      measurableSet_eq_fun ((BGW.Skorokhod.DLoc.measurable_eval 0).comp (measurable_pi_apply u).fst) measurable_const
    exact (ae_map_iff (measurable_drivingArray hξ).aemeasurable H).mpr
      (ae_of_all _ fun w => (hξ.isDriver u).zero w)
  have hrawGood : ∀ᵐ A ∂M, (∀ u, IsCadlag (cell α 1 (fun v => (A v).1.1) (fun v => (A v).2) u)) ∧
      ∀ r > (0 : ℝ), {u : Ulam | ∃ t, r < cellAt α 1 (fun v => (A v).1.1) (fun v => (A v).2) u t}.Finite := by
    filter_upwards [ae_ordinary_restart_candidate_conditions h66 hq hθ hL hcanonical,
      ae_all_iff.mpr hfSmall, ae_all_iff.mpr hzero] with A hpath hfin hz
    have hY : Y A = fun u => (A u).1.1 := by
      funext u t
      change (A u).1.1 (0 + t) - (A u).1.1 0 = _
      rw [zero_add, hz u, sub_zero]
    rw [hY] at hpath hfin
    refine ⟨hpath.2.1, fun r hr => ?_⟩
    obtain ⟨e, he, he'⟩ := exists_rat_btwn hr
    exact (hfin e he).subset fun _ ⟨t, hlt⟩ => ⟨t, he'.le.trans hlt.le⟩
  obtain ⟨C₀, hC₀, hRaw⟩ := exists_countable_badCutoffs_rawUnitGood α M hrawGood
  have hFCad : ∀ᵐ w ∂μ, IsCadlag (F w) ∧ SmallBeforeAbsorption (Z w) (F w) := by
    filter_upwards [hprofile] with w ⟨hz, hdecay, _⟩
    have H := isCadlag_mul_time (SelfSimilarMarkovChains.isCadlag_lamperti ((hξ.isDriver []).cadlag w)
      θ (Or.inl hdecay)) a
    refine ⟨?_, ?_⟩
    · simpa only [F, P66.lamperti_eq_cellProcess_top, ← hz] using H
    · simp only [F, Z, hz]
      exact smallBeforeAbsorption_cellProcess_top ((hξ.isDriver []).cadlag w) hdecay ha
  obtain ⟨C₁, hC₁, hRegF⟩ := exists_countable_badWatchCutoffs (I := Unit) (f := fun w _ => F w)
    (fun _ _ => N6.measurable_cellProcess_eval measurable_const (N4.measurable_driverPath (hξ.isDriver []))
      (hξ.isDriver []).measurable_lifetime measurable_const _) (hFCad.mono fun _ h _ => h.1)
  obtain ⟨C₂, hC₂, hRegG⟩ := exists_countable_badWatchCutoffs (I := Unit) (f := fun w _ => g w)
    (fun _ t => (measurable_cell_age_eval hξ α 1 []).comp (measurable_id.prodMk (measurable_const (a := t))))
    (hpath.mono fun _ h _ => h.2.1 [])
  refine ⟨C₀ ∪ C₁ ∪ C₂, (hC₀.union hC₁).union hC₂, fun b hb hn => ?_⟩
  have hregF := (hRegF b (fun h => hn (Or.inl (Or.inr h)))).mono fun _ hw => hw ()
  have hregG := (hRegG b (fun h => hn (Or.inr h))).mono fun _ hw => hw ()
  have hgoodB := hRaw b hb.1 (fun h => hn (Or.inl (Or.inl h)))
  let b₀ := b.toNNReal
  have hb₀ : (b₀ : ℝ) = b := Real.coe_toNNReal _ hb.1.le
  have hbpos : 0 < b₀ := Real.toNNReal_pos.mpr hb.1
  have hscale (t : ℝ≥0) : (2 * cq c θ / aq q γ * (t : ℝ)).toNNReal = v * t := by
    simpa only [v, mul_comm, Real.toNNReal_coe] using
      (Real.toNNReal_mul (p := (t : ℝ)) (q := 2 * cq c θ / aq q γ) (NNReal.coe_nonneg t))
  have hZ' := aePath_cellBinaryReadout_of_rawUnitGood hξ θ v (D + 1) b hgoodB
  have hZ : AEPath μ (fun w t (i : cutoffAddresses (D + 1)) =>
      scaledCellBinaryReadoutAt q c γ θ ξ ζ b w t i.val) := by
    simpa only [scaledCellBinaryReadoutAt, hscale] using hZ'
  refine ⟨hZ, ?_⟩
  let P (w : Ω) := ordinaryCellParent θ v e zero_lt_one b (drivingArray hξ w [])
  have hparent : ∀ᵐ w ∂μ, OrdinaryCellMeshParent (P w) (F w) (G w) (Z w) (clock w) b := by
    filter_upwards [hFCad, hpath, hregG] with w hF hc hr
    exact ordinaryCellMeshParent_of_raw hξ e he θ ha hv hb.1 w (hc.2.1 []) hF.1 hr hF.2
  have hstart : ∀ᵐ w ∂μ, b < cellProcess (-θ) 1 (ξ w []) (ζ w []) 0 := by
    filter_upwards [hprofile] with w hw
    have H := N5.cellProcess_eventTime (α := -θ) (ζ := ζ w []) ((hξ.isDriver []).cadlag w) zero_lt_one (s := 0)
      (by rw [hw.1]; exact ENNReal.coe_lt_top)
    rw [N5.eventTime_zero, (hξ.isDriver []).zero, Real.exp_zero, one_mul] at H
    rw [H]
    exact hb.2
  unfold OrdinaryMovingParentMatches
  intro Q R L p K hpos hInf hK j hj
  obtain ⟨ρ, hρ, hπ, k, m, hk, hmap, hmesh⟩ :=
    exists_subseq_ordinary_moving_depthZero_of_proposition6_6 h66 hq hθ hL hp hm
      (hξ.isDriver []) hyp hym (p ∘ j) (K ∘ j) (fun n => hpos (j n))
      (hInf.comp hj.tendsto_atTop) hb.1 (hK.comp hj.tendsto_atTop) hregF hstart
  let : IsProbabilityMeasure ρ := hρ
  let δ (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  let U (n : ℕ) : ℝ := (n : ℝ) + 1
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hU (n : ℕ) : 0 < U n := by dsimp [U]; positivity
  obtain ⟨φ, hφ, hwin⟩ := exists_subseq_ordinary_retainedSplit_good_windows_at_perimeters hq hθ
    (p := fun n => p (j (k n))) (hInf.comp (hj.comp hk).tendsto_atTop)
    (fun n => K (j (k n))) hmap δ U δ hδ hU hδ id strictMono_id
  let ℓ (n : ℕ) := p (j (k (φ n)))
  let K' (n : ℕ) := K (j (k (φ n)))
  let m' (n : ℕ) := m (φ n)
  let V (n : ℕ) := Real.toNNReal ((ℓ n : ℝ) * (ℓ n : ℝ) ^ (θ - 1))
  have hℓ (n : ℕ) : 0 < ℓ n := hpos _
  have hℓInf : Tendsto ℓ atTop atTop := hInf.comp ((hj.comp hk).comp hφ).tendsto_atTop
  have hv' (n : ℕ) : 0 < V n := Real.toNNReal_pos.mpr (mul_pos (Nat.cast_pos.mpr (hℓ n))
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hℓ n)) _))
  have hV : Tendsto V atTop atTop := by
    have H (n : ℕ) : (ℓ n : ℝ) * (ℓ n : ℝ) ^ (θ - 1) = (ℓ n : ℝ) ^ θ := by
      have H := (Real.rpow_add (Nat.cast_pos.mpr (hℓ n) : (0 : ℝ) < ℓ n) 1 (θ - 1)).symm
      rw [Real.rpow_one, show (1 : ℝ) + (θ - 1) = θ by ring] at H
      exact H
    simp only [V, H]
    exact Real.tendsto_toNNReal_atTop.comp
      ((tendsto_rpow_atTop (by linarith : 0 < θ)).comp (tendsto_natCast_atTop_atTop.comp hℓInf))
  refine ⟨k ∘ φ, hk.comp hφ, unitInterval × Ω, inferInstance, ρ, hρ, ?_⟩
  apply nonempty_ordinaryParentMatch_of_calibrated_mesh hq hθ hb.1 D hℓ hℓInf
    (hK.comp ((hj.comp hk).comp hφ).tendsto_atTop) (fun n => hmap (φ n))
    (P := P ∘ Prod.snd) (F := F ∘ Prod.snd) (G := G ∘ Prod.snd) (ζ := Z ∘ Prod.snd)
    (clock := clock ∘ Prod.snd) hv' hV ?_ ?_ (hπ.quasiMeasurePreserving.ae hparent) ?_ ?_
  · filter_upwards [hmesh, hπ.quasiMeasurePreserving.ae hFCad, hπ.quasiMeasurePreserving.ae hregF]
      with w ⟨hf, hJ, hclock, hr⟩ hc hreg
    have hcc := (calibratedHeight_regular (θ := θ) (ζ := ζ w.2 [])
      ((hξ.isDriver []).cadlag w.2) ha hv).1
    refine ⟨fun n => hf (φ n), hc.1, hreg, hcc, hJ.subseq hφ, ?_, hr.subseq hφ⟩
    intro T hT
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact hφ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp (hclock T hT) ε hε)
  · exact hwin.mono fun _ hw k bit => hw k [] bit
  · let B' := B ∪ C₀
    have hsep := ae_ordinaryCellParent_admissible_disjoint hξ e hθ hbpos hv D hpath
      (hB.union hC₀) (fun r hr hn => hRaw r hr (fun hc => hn (Or.inr hc)))
    filter_upwards [hπ.quasiMeasurePreserving.ae hsep] with w hw ht
    rw [hb₀] at hw
    obtain ⟨had, hs⟩ := hw ht
    have ha' (i : Bool) : b / (P w.2).2.2.1 i ∈ Ioo (0 : ℝ) 1 \ B' := had i
    have hh (i : Bool) : unitRestartObservationLaw θ v D M (b / (P w.2).2.2.1 i) =
        R (b / (P w.2).2.2.1 i) := by
      simpa only [R, scaledCellBinaryReadoutAt, hscale] using
        unitRestartObservationLaw_eq_cell_jointLaw hξ θ v D _ (hRaw _ (ha' i).1.1
          (fun hc => (ha' i).2 (Or.inr hc)))
    refine ⟨fun i => ⟨(ha' i).1, fun hi => (ha' i).2 (Or.inl hi)⟩, ?_⟩
    simp only [Function.comp_apply, ← hh false, ← hh true]
    exact hs
  · intro f hf
    have hpow := N6.ae_cell_jumpPowerSum_ne_top hξ
      ⟨had'.2.1.le, had'.2.2.2.1⟩ had'.1 α 1
    have hl : ∀ᵐ w ∂μ, ∀ j : ℕ, 0 < ζ w [j] := by
      rw [ae_all_iff]
      intro j
      exact (ae_iff_measure_eq
        (measurableSet_lt measurable_const (hξ.isDriver [j]).measurable_lifetime).nullMeasurableSet).mpr
          (by simpa using (hξ.isDriver [j]).lifetime_gt 0)
    have hgood : ∀ᵐ w ∂μ, jumpPowerSum (g w) (θ + 3 / 2) ⊤ ≠ ⊤ ∧ IsCadlag (g w) ∧
        (∀ j : ℕ, 0 < ζ w [j]) ∧ (∀ t, (retainedBirths α 1 b (ξ w) (ζ w) t).Finite) ∧
        RegularWatchCutoff b (g w) := by
      filter_upwards [hpow, hl, hpath, hregG] with w hp hl hc hr
      exact ⟨hp [], hc.2.1 [], hl, hc.2.2 b hb.1, hr⟩
    have H := lintegral_ordinaryCellParent_jointLaw_on_coupling hξ D₀ e he hqRoot hqRoot.1 had'.1
      hbpos hv D hπ f hf (by simpa only [hb₀] using hgood) hrawGood (by simpa only [hb₀] using hZ')
    rw [hb₀] at H
    change (∫⁻ z : BinaryDepthObservation (D + 1), f z.1 ∂(L : Measure _)) = _
    simp only [L, scaledCellBinaryReadoutAt, hscale]
    rw [H]
    let B' := B ∪ C₀
    have hsep := ae_ordinaryCellParent_admissible_disjoint hξ e hθ hbpos hv D hpath
      (hB.union hC₀) (fun r hr hn => hRaw r hr (fun hc => hn (Or.inr hc)))
    apply lintegral_congr_ae
    filter_upwards [hπ.quasiMeasurePreserving.ae hsep] with w hw
    change (∫⁻ z : BinaryDepthObservation D × BinaryDepthObservation D,
        f (joinedRestartPath θ D (P w.2, z.1.1, z.2.1))
        ∂((unitRestartObservationLaw θ v D M (b / (P w.2).2.2.1 false) : Measure _).prod
          (unitRestartObservationLaw θ v D M (b / (P w.2).2.2.1 true) : Measure _))) =
      ∫⁻ z : BinaryDepthObservation D × BinaryDepthObservation D,
        f (joinedRestartPath θ D (P w.2, z.1.1, z.2.1))
        ∂((R (b / (P w.2).2.2.1 false) : Measure _).prod (R (b / (P w.2).2.2.1 true) : Measure _))
    cases h : (P w.2).1 with
    | false =>
      let J₀ := joinedRestartPath θ D (P w.2, ⟨0, IsCadlag.const⟩, ⟨0, IsCadlag.const⟩)
      have hconst (z : BinaryDepthObservation D × BinaryDepthObservation D) :
          joinedRestartPath θ D (P w.2, z.1.1, z.2.1) = J₀ := by
        apply CadlagPath.ext
        intro t
        funext i
        change joinedRestartReadout θ D _ t i = joinedRestartReadout θ D _ t i
        unfold joinedRestartReadout
        cases cutoffAddresses_succ_equiv D i with
        | none => rfl
        | some z => simp only [h, Bool.false_eq_true, ite_false]
      simp only [hconst, lintegral_const, measure_univ, mul_one]
    | true =>
      rw [hb₀] at hw
      have ha' (i : Bool) : b / (P w.2).2.2.1 i ∈ Ioo (0 : ℝ) 1 \ B' := (hw h).1 i
      have hh (i : Bool) : unitRestartObservationLaw θ v D M (b / (P w.2).2.2.1 i) =
          R (b / (P w.2).2.2.1 i) := by
        simpa only [R, scaledCellBinaryReadoutAt, hscale] using
          unitRestartObservationLaw_eq_cell_jointLaw hξ θ v D _ (hRaw _ (ha' i).1.1
            (fun hc => (ha' i).2 (Or.inr hc)))
      rw [hh false, hh true]

/-- The ordinary ranked population limit in Theorem 6.8 from the
largest-cycle convergence in Proposition 6.6. -/
theorem tendstoInLaw_ordinary_ranked_of_proposition6_6
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → Ulam → Path} {L : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving cL Y L μ) :
    TendstoInLaw atTop (boltzmannLaw q) (rankedBallPath θ) μ (rankedCellPath q c γ θ Y L) := by
  have hθ0 : 1 / 2 < θ := by linarith
  obtain ⟨hu, hl⟩ := P52.roots_of_kappaTheta hθ0 hL.2.2
  have hfinite {ω : ℝ} (hω : ω ∈ Ioo θ (2 * θ + 1)) :
      ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Icc ω (ω + r), cL.kappa x ≠ ⊤ := by
    refine ⟨(2 * θ + 1 - ω) / 2, by linarith [hω.2], ?_⟩
    intro x hx
    rw [hL.2.2 _ ⟨hω.1.trans_le hx.1, by linarith [hx.2, hω.2]⟩]
    exact EReal.coe_ne_top _
  obtain ⟨cp, hp⟩ := existsShift_proof cL _ hu.1 hu.2.2.1 (hfinite ⟨by linarith, by linarith⟩)
  obtain ⟨cm, hm⟩ := existsShift_proof cL _ hl.1 hl.2.2.1 (hfinite ⟨by linarith, by linarith⟩)
  obtain ⟨Ωp, mp, μp, yp, ζp, hyp⟩ := exists_driver cp
  obtain ⟨Ωm, mm, μm, ym, ζm, hym⟩ := exists_driver cm
  let : MeasurableSpace Ωp := mp
  let : MeasurableSpace Ωm := mm
  let ν := μ.map (drivingArray hξ)
  have hc := isCellDriving_canonical_array hξ
  let : IsProbabilityMeasure ν := (hc.isDriver []).isProbabilityMeasure
  let : Nonempty DrivingArray := nonempty_of_isProbabilityMeasure ν
  exact tendstoInLaw_ordinary_ranked_of_canonical_parent_matches h66 hq hθ hL hξ
    (fun D _ hB => exists_countable_ordinary_moving_parent_matches h66 hq hθ hL hp hm hc hyp hym D hB)

end GrowthFragmentationMartingales.T68R
