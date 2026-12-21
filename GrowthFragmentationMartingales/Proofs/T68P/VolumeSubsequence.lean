/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.VolumeRoot
public import GrowthFragmentationMartingales.Proofs.T68R.OrdinaryParentMatches

/-!
Extract common pointed restarts from the ordinary calibrated subsequence.
The excluded cutoffs are countable, including the unaccelerated freeze
clock used to identify the two terminal weights.
-/

public section

open Set Filter MeasureTheory ProbabilityTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68P

open P63 T68 T68R T68W K4InverseSampling N5 N6 N21

set_option maxHeartbeats 1300000 in
/-- Each diverging sequence admits a further calibrated subsequence
with exact pointed tests and the three projected weight lower bounds. -/
theorem exists_countable_volume_moving_matches
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ + 3 / 2)) (hm : cm.IsShiftOf cL (θ + 1 / 2))
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving cL ξ ζ μ)
    {Ar : Ω → Measure (ℕ → ℕ)} {Aμ : Measure (Ω × (ℕ → ℕ))} [IsProbabilityMeasure Aμ]
    (hAr : ∀ᵐ w ∂μ, IsAreaMeasure (1 - θ) 1 (ξ w) (ζ w) (θ + 1 / 2) (Ar w))
    (hAμ : IsAreaTiltedLaw 1 μ (θ + 1 / 2) Ar Aμ)
    {Ωp : Type} [MeasurableSpace Ωp] {μp : Measure Ωp} {yp : Ωp → Path} {ζp : Ωp → ℝ≥0∞}
    (hyp : IsDriver cp yp ζp μp)
    {Ωm : Type} [MeasurableSpace Ωm] {μm : Measure Ωm} {ym : Ωm → Path} {ζm : Ωm → ℝ≥0∞}
    (hym : IsDriver cm ym ζm μm)
    (D : ℕ) {B : Set ℝ} (hB : B.Countable) :
    let M := μ.map (drivingArray hξ)
    let N := Aμ.map (drivingArray hξ ∘ Prod.fst)
    letI : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (μ.map (drivingArray hξ)))
    letI : IsProbabilityMeasure N := Measure.isProbabilityMeasure_map_iff
      ((measurable_drivingArray hξ).comp measurable_fst).aemeasurable |>.mpr inferInstance
    ∃ C : Set ℝ, C.Countable ∧ ∀ b ∈ Ioo (0 : ℝ) 1, b ∉ C →
      (∀ᵐ A ∂M, RawUnitGood (1 - θ) b A) ∧
      ∀ p K : ℕ → ℕ, (∀ n, 0 < p n) → Tendsto p atTop atTop →
        Tendsto (fun n => (K n : ℝ) / p n) atTop (𝓝 b) →
        ∀ j : ℕ → ℕ, StrictMono j →
          ∃ k : ℕ → ℕ, StrictMono k ∧
            ∃ ρ : Measure (unitInterval × Ω),
              Nonempty (VolumeRestartMatch ρ hq D (p ∘ j ∘ k) (K ∘ j ∘ k) b
                (2 * cq c θ / aq q γ).toNNReal M N (Ioo (0 : ℝ) 1 \ B)) := by
  classical
  let α := 1 - θ
  let a := (cq c θ).toNNReal
  let v := (2 * cq c θ / aq q γ).toNNReal
  let F (w : Ω) (t : ℝ≥0) := cellProcess (-θ) 1 (ξ w []) (ζ w []) (a * t)
  let g (w : Ω) := cell α 1 (ξ w) (ζ w) []
  let G (w : Ω) (t : ℝ≥0) := g w (v * t)
  let Z (w : Ω) := lampertiTotal (-θ) (ξ w []) (ζ w []) / a
  let clock (w : Ω) := calibratedHeight θ (ξ w []) a v
  intro M N
  let : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (μ.map (drivingArray hξ)))
  let : IsProbabilityMeasure N := (Measure.isProbabilityMeasure_map_iff
    ((measurable_drivingArray hξ).comp measurable_fst).aemeasurable).mpr inferInstance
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
  obtain ⟨c', hc', had, hlow⟩ := P52.exists_admissible_kappaTheta_cell ⟨hθI.1, hθI.2.le⟩
  have had' : cL.IsAdmissible (θ + 3 / 2) := (P66.kappaThetaCell_unique hθI.1 hL hc').symm ▸ had
  have hlower : cL.IsLowerRoot (θ + 1 / 2) (θ + 3 / 2) :=
    (P66.kappaThetaCell_unique hθI.1 hL hc').symm ▸ hlow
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
  let F' (w : Ω) := cellProcess (-θ) 1 (ξ w []) (ζ w [])
  have hF'Cad : ∀ᵐ w ∂μ, IsCadlag (F' w) := by
    filter_upwards [hprofile] with w ⟨hz, hdecay, _⟩
    have h : F' w = SelfSimilarMarkovChains.lamperti θ (ξ w []) := by
      funext t
      simp only [F', P66.lamperti_eq_cellProcess_top, ← hz]
    exact h.symm ▸ SelfSimilarMarkovChains.isCadlag_lamperti ((hξ.isDriver []).cadlag w) θ (Or.inl hdecay)
  obtain ⟨C₃, hC₃, hRegF'⟩ := exists_countable_badWatchCutoffs (I := Unit) (f := fun w _ => F' w)
    (fun _ _ => N6.measurable_cellProcess_eval measurable_const (N4.measurable_driverPath (hξ.isDriver []))
      (hξ.isDriver []).measurable_lifetime measurable_const _) (hF'Cad.mono fun _ h _ => h)
  refine ⟨((C₀ ∪ C₁) ∪ C₂) ∪ C₃, ((hC₀.union hC₁).union hC₂).union hC₃, fun b hb hn => ?_⟩
  have hregF := (hRegF b (fun h => hn (Or.inl (Or.inl (Or.inr h))))).mono fun _ hw => hw ()
  have hregG := (hRegG b (fun h => hn (Or.inl (Or.inr h)))).mono fun _ hw => hw ()
  have hregF' := (hRegF' b (fun h => hn (Or.inr h))).mono fun _ hw => hw ()
  have hgoodB := hRaw b hb.1 (fun h => hn (Or.inl (Or.inl (Or.inl h))))
  refine ⟨hgoodB, ?_⟩
  let b₀ := b.toNNReal
  have hb₀ : (b₀ : ℝ) = b := Real.coe_toNNReal _ hb.1.le
  have hbpos : 0 < b₀ := Real.toNNReal_pos.mpr hb.1
  have hZ' := aePath_cellBinaryReadout_of_rawUnitGood hξ θ v (D + 1) b hgoodB
  have hpow := N6.ae_cell_jumpPowerSum_ne_top hξ
    ⟨hlower.1.le, hlower.2.2.1⟩ had'.1 α 1
  have hl : ∀ᵐ w ∂μ, ∀ j : ℕ, 0 < ζ w [j] := by
    rw [ae_all_iff]
    intro j
    exact (ae_iff_measure_eq
      (measurableSet_lt measurable_const (hξ.isDriver [j]).measurable_lifetime).nullMeasurableSet).mpr
        (by simpa using (hξ.isDriver [j]).lifetime_gt 0)
  have hlowerPass : ∀ᵐ w ∂μ, let τ := (lowerPassageHistory (Real.log b) (drivingArray hξ w []).1).1
      0 < τ ∧ τ < ζ w [] := by
    filter_upwards [hprofile] with w hw
    rw [hw.1]
    exact live_lowerPassage_of_tendsto_atBot hb (drivingArray hξ w []).1
      ((hξ.isDriver []).zero w) hw.2.1
  have hstart : ∀ᵐ w ∂μ, b < cellProcess (-θ) 1 (ξ w []) (ζ w []) 0 := by
    filter_upwards [hprofile] with w hw
    have H := N5.cellProcess_eventTime (α := -θ) (ζ := ζ w []) ((hξ.isDriver []).cadlag w) zero_lt_one (s := 0)
      (by rw [hw.1]; exact ENNReal.coe_lt_top)
    rw [N5.eventTime_zero, (hξ.isDriver []).zero, Real.exp_zero, one_mul] at H
    rw [H]
    exact hb.2
  intro p K hpos hInf hK j hj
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
  have hℓ (n : ℕ) : 0 < ℓ n := hpos _
  have hℓInf : Tendsto ℓ atTop atTop := hInf.comp ((hj.comp hk).comp hφ).tendsto_atTop
  have hscale (n : ℕ) : (ℓ n : ℝ) * (ℓ n : ℝ) ^ (θ - 1) = (ℓ n : ℝ) ^ θ := by
    have H := (Real.rpow_add (Nat.cast_pos.mpr (hℓ n) : (0 : ℝ) < ℓ n) 1 (θ - 1)).symm
    rw [Real.rpow_one, show (1 : ℝ) + (θ - 1) = θ by ring] at H
    exact H
  refine ⟨k ∘ φ, hk.comp hφ, ρ, ?_⟩
  change Nonempty (VolumeRestartMatch ρ hq D ℓ K' b v M N (Ioo (0 : ℝ) 1 \ B))
  have H := nonempty_volumeRestartMatch_of_calibrated_mesh hq hθ hξ D₀ hlower had' hAr hAμ
    hbpos D ha hv e he hℓ hℓInf (K := K') (by rw [hb₀]; exact hK.comp ((hj.comp hk).comp hφ).tendsto_atTop)
    (fun n => hmap (φ n)) hπ (S := Ioo (0 : ℝ) 1 \ B)
  rw [hb₀] at H
  apply H
  · filter_upwards [hmesh] with w ⟨_, hJ, hclock, hr⟩
    refine ⟨?_, ?_, hr.subseq hφ⟩
    · simpa only [ℓ, K', m', Function.comp_apply, ← hscale] using hJ.subseq hφ
    · intro T hT
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hh := hφ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp (hclock T hT) ε hε)
      simpa only [ℓ, K', m', Function.comp_apply, ← hscale] using hh
  · exact hwin.mono fun _ hw k bit => hw k [] bit
  · filter_upwards [hFCad, hregF, hregF', hstart] with w hw h₁ h₂ h₃
    exact ⟨hw.1, hw.2, h₁, h₂, h₃⟩
  · filter_upwards [hlowerPass, hregG, hpow, hl, hpath] with w ht hr hp hl hp'
    exact ⟨ht, hr, hp [], hp'.2.1 [], hl, hp'.2.2 b hb.1⟩
  · exact hrawGood
  · exact hgoodB
  · exact hZ'
  · let B' := B ∪ C₀
    have hsep := ae_ordinaryCellParent_admissible_disjoint hξ e hθ hbpos hv D hpath
      (hB.union hC₀) (fun r hr hn => hRaw r hr (fun hc => hn (Or.inr hc)))
    rw [hb₀] at hsep
    filter_upwards [hsep] with w hw ht
    obtain ⟨had, hs⟩ := hw ht
    exact ⟨fun i => ⟨(had i).1, fun hi => (had i).2 (Or.inl hi)⟩, hs⟩

end GrowthFragmentationMartingales.T68P
