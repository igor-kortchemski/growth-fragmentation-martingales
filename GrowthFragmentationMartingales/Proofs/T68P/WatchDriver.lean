/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.WatchLimit
public import GrowthFragmentationMartingales.Proofs.T68R.InfiniteTransfer
public import GrowthFragmentationMartingales.Proofs.S42.SystemScaling
public import GrowthFragmentationMartingales.Proofs.Proposition6_6

/-!
Identify the full lower-root jump density of the peeling-time driver and
exhaust the watch by deterministic continuity times.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace GrowthFragmentationMartingales.T68P

open C67 T68I

private theorem jumpPowerSum_mul_time_top (f : Path) (p : ℝ) {a : ℝ≥0} (ha : 0 < a) :
    jumpPowerSum (fun t => f (a * t)) p ⊤ = jumpPowerSum f p ⊤ := by
  classical
  unfold jumpPowerSum
  let e := Equiv.mulLeft₀ a ha.ne'
  conv_rhs => rw [← e.tsum_eq]
  apply tsum_congr
  intro t
  have he : e t = a * t := rfl
  have h := N28.negJump_scale f (m := 1) zero_lt_one ha t
  simp only [one_mul] at h
  simp only [he, h, le_top, true_and, mul_pos_iff_of_pos_left ha]

private theorem aePath_pointed_diskWatch {q : ℕ → NNReal} {θ : ℝ} (n : ℕ) :
    AEPath (pointedBoltzmannLaw q n) (fun m => stoppedDiskPerimeter θ n m.map) := by
  obtain ⟨A, hA, _, _⟩ := (diskLargestPolicy false).exists_algorithm_replay_all
  refine ⟨fun t => ?_, Eventually.of_forall fun m => ?_⟩
  · obtain ⟨G, hG, he⟩ := exists_measurable_stoppedDiskWatch A hA θ n t
    have hm : Measurable PMap.map := fun _ _ => trivial
    have hG' := (hG.mono (A.filtration.le _) le_rfl).comp hm
    refine ((CadlagPath.measurable_eval t).comp hG').aemeasurable.congr ?_
    filter_upwards [T68.ae_pointedBoltzmann_finiteDart q n] with m hf
    let _ := hf
    rw [Function.comp_apply, Function.comp_apply, he]
    have hc : IsCadlag (stoppedDiskPerimeter θ n m.map) :=
      K4Clocks.isCadlag_natFloorPath _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (fun i => (((diskLargestActive false m.map i).map List.length).getD 0 / 2 : ℕ) / (n : ℝ))
    simp only [CadlagPath.coe_ofFun (isCadlag_stop hc t), stop, min_self]
  · exact K4Clocks.isCadlag_natFloorPath _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (fun i => (((diskLargestActive false m.map i).map List.length).getD 0 / 2 : ℕ) / (n : ℝ))

/-- The probability tilt determined by the full lower-root jump weight gives
the limit of the largest-only pointed disk watch on the half-line. -/
theorem tendstoInLaw_pointed_diskWatch_of_ordinary
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {X : Ω → Path}
    (hOrd : TendstoInLaw atTop (fun n => boltzmannLaw q (n + 1))
      (fun n => stoppedDiskPerimeter θ (n + 1)) ν X)
    (hmean : (∫⁻ w, jumpPowerSum (X w) (θ + 1 / 2) ⊤ ∂ν) = 1) :
    TendstoInLaw atTop (pointedBoltzmannLaw q)
      (fun n m => stoppedDiskPerimeter θ n m.map)
      (ν.withDensity (fun w => jumpPowerSum (X w) (θ + 1 / 2) ⊤)) X := by
  let W (w : Ω) := jumpPowerSum (X w) (θ + 1 / 2) ⊤
  let νW := ν.withDensity W
  let _ : IsProbabilityMeasure νW := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hmean⟩
  let Y (n : ℕ) (m : PMap) := stoppedDiskPerimeter θ (n + 1) m.map
  let μ (n : ℕ) := pointedBoltzmannLaw q (n + 1)
  let (n : ℕ) : IsProbabilityMeasure (pointedBoltzmannLaw q (n + 1)) :=
    (weightClassNondegenerate_proof q c γ θ hq (n + 1) (Nat.succ_pos n)).2.2.2.2
  have hY (n : ℕ) : AEPath (μ n) (Y n) := aePath_pointed_diskWatch (n + 1)
  have hX : AEPath νW X :=
    ⟨fun t => (hOrd.aePath_limit.1 t).mono_ac (withDensity_absolutelyContinuous _ _),
      (withDensity_absolutelyContinuous ν W).ae_le hOrd.aePath_limit.2⟩
  choose T hT hcont using fun k : ℕ => T68R.exists_aeContinuousAt_ge hOrd.aePath_limit (k : ℝ≥0)
  have hcut (k : ℕ) : TendstoInLaw atTop μ (fun n m => stop (T k) (Y n m)) νW
      (fun w => stop (T k) (X w)) := by
    obtain ⟨Q, P, hQ, hP, hL⟩ := tendsto_pointed_stoppedDiskWatchLaw hq hOrd hmean (hcont k)
    apply (tendstoInLawJoint_iff_integral (fun n => aePath_stop (hY n) (T k))
      (fun _ => aemeasurable_const) (aePath_stop hX (T k)) aemeasurable_const).mpr
    intro ψ
    let φ := ψ.compContinuous
      (⟨fun f => (f, ()), continuous_id.prodMk continuous_const⟩ : C(CadlagPath ℝ, CadlagPath ℝ × Unit))
    have H := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hL φ
    rw [hP, integral_map (aePath_stop hX (T k)).aemeasurable_ofFun
      φ.continuous.aestronglyMeasurable] at H
    refine H.congr fun n => ?_
    rw [hQ, integral_map (aePath_stop (hY n) (T k)).aemeasurable_ofFun
      φ.continuous.aestronglyMeasurable]
    rfl
  apply T68R.tendstoInLaw_of_succ_of_aePath (aePath_pointed_diskWatch 0)
  refine tendstoInLawJoint_of_approx (m := atTop) hY (fun _ => aemeasurable_const) hX
    aemeasurable_const hcut ?_ ?_ ?_ ?_
  · intro R η hη
    obtain ⟨j, hj⟩ := exists_nat_ge R
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop j] with k hk
    have hRT := hj.trans ((Nat.cast_le.mpr hk).trans (hT k))
    have he (n : ℕ) : {w | ∃ t ≤ R, η < dist (stop (T k) (Y n w) t) (Y n w t)} = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun w ⟨t, ht, h⟩ => by
        simp only [stop, min_eq_left (ht.trans hRT), dist_self, hη.not_gt] at h
    have hz : limsup (fun _ : ℕ => (0 : ℝ≥0∞)) atTop = 0 := limsup_const_bot
    change 0 = limsup (fun n => μ n {w | ∃ t ≤ R,
      η < dist (stop (T k) (Y n w) t) (Y n w t)}) atTop
    simp only [he, measure_empty, hz]
  · intro η hη
    simp [hη.not_gt]
  · intro R η hη
    obtain ⟨j, hj⟩ := exists_nat_ge R
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop j] with k hk
    have hRT := hj.trans ((Nat.cast_le.mpr hk).trans (hT k))
    have he : {w | ∃ t ≤ R, η < dist (stop (T k) (X w) t) (X w t)} = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun w ⟨t, ht, h⟩ => by
        simp only [stop, min_eq_left (ht.trans hRT), dist_self, hη.not_gt] at h
    rw [he, measure_empty]
  · intro η hη
    simp [hη.not_gt]

/-- The full jump weight of the largest-watch limit driver has mean one. -/
theorem lintegral_largestWatch_jumpPower_eq_one
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver cL ξ ζ ν) :
    let X (w : Ω) (t : ℝ≥0) := cellProcess (-θ) 1 (ξ w) (ζ w) (Real.toNNReal (cq c θ * t))
    (∫⁻ w, jumpPowerSum (X w) (θ + 1 / 2) ⊤ ∂ν) = 1 := by
  intro X
  have hhalf := hq.2.2.2.1
  obtain ⟨c', hc', had, hlo⟩ := P52.exists_admissible_kappaTheta_cell ⟨hhalf, hq.2.2.2.2.1.le⟩
  have he := P66.kappaThetaCell_unique hhalf hL hc'
  have ha : cL.IsAdmissible (θ + 3 / 2) := he.symm ▸ had
  have hl : cL.IsLowerRoot (θ + 1 / 2) (θ + 3 / 2) := he.symm ▸ hlo
  have hspeed : 0 < Real.toNNReal (cq c θ) := Real.toNNReal_pos.mpr (P66.cq_pos hq)
  have hX (w : Ω) : X w = fun t => cellProcess (-θ) 1 (ξ w) (ζ w) (Real.toNNReal (cq c θ) * t) := by
    funext t
    dsimp [X]
    rw [Real.toNNReal_mul (P66.cq_pos hq).le, Real.toNNReal_coe]
  simp_rw [hX, jumpPowerSum_mul_time_top _ _ hspeed]
  rw [N5.lintegral_cell_jumpPowerSum_top hξ ⟨hl.1.le, hl.2.2.1⟩ ha.1 zero_lt_one,
    Real.one_rpow, ENNReal.ofReal_one]

/-- The stopped disk exploration supplies the ordinary watch input via Proposition 6.6. -/
theorem tendstoInLaw_pointed_diskWatch_driver
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ + 3 / 2)) (hm : cm.IsShiftOf cL (θ + 1 / 2))
    {Ω Ωp Ωm : Type} [MeasurableSpace Ω] [MeasurableSpace Ωp] [MeasurableSpace Ωm]
    [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} {μp : Measure Ωp} {μm : Measure Ωm}
    {ξ : Ω → Path} {ηp : Ωp → Path} {ηm : Ωm → Path}
    {ζ : Ω → ℝ≥0∞} {ζp : Ωp → ℝ≥0∞} {ζm : Ωm → ℝ≥0∞}
    (hξ : IsDriver cL ξ ζ μ) (hηp : IsDriver cp ηp ζp μp) (hηm : IsDriver cm ηm ζm μm) :
    let X (w : Ω) (t : ℝ≥0) := cellProcess (-θ) 1 (ξ w) (ζ w) (Real.toNNReal (cq c θ * t))
    TendstoInLaw atTop (pointedBoltzmannLaw q) (fun n m => stoppedDiskPerimeter θ n m.map)
      (μ.withDensity (fun w => jumpPowerSum (X w) (θ + 1 / 2) ⊤)) X := by
  intro X
  let _ := hξ.isProbabilityMeasure
  have h := tendstoInLaw_stoppedDiskPerimeter proposition6_6_proof hq hL hp hm hξ hηp hηm
  exact tendstoInLaw_pointed_diskWatch_of_ordinary hq
    (h.comp_tendsto (tendsto_add_atTop_nat 1)) (lintegral_largestWatch_jumpPower_eq_one hq hL hξ)

end GrowthFragmentationMartingales.T68P
