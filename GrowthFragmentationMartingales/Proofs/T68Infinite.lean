/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68I.Prefix
public import GrowthFragmentationMartingales.Proofs.T68I.Weighted
public import GrowthFragmentationMartingales.Proofs.T68R.GenerationPaths
public import GrowthFragmentationMartingales.Proofs.Proposition6_6

/-!
For the infinite clause of Theorem 6.8 (`thm:GF`), first stop at an ordinary
almost-sure continuity time. Obtain joint convergence of the stopped path and
the calibrated likelihood. Transfer the stopped laws by their exact prefix
densities and use both mean-one identities to remove truncation. Exhaust the
half-line by continuity cutoffs and apply convergence by approximation.
-/

public section

open Set Filter Topology MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal BoundedContinuousFunction

namespace GrowthFragmentationMartingales.T68I

open T68R

private theorem integral_of_map_eq {E Ω W : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace Ω] [MeasurableSpace W] {μ : Measure Ω} {ν : Measure W}
    {f : Ω → E} {g : W → E} {D : W → ℝ≥0} (hm : AEMeasurable D ν)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g ν)
    (he : μ.map f = (ν.withDensity (fun w => (D w : ℝ≥0∞))).map g) (φ : E →ᵇ ℝ) :
    (∫ w, φ (f w) ∂μ) = ∫ w, (D w : ℝ) * φ (g w) ∂ν := by
  have hg' := hg.mono_ac (withDensity_absolutelyContinuous ν (fun w => (D w : ℝ≥0∞)))
  rw [← integral_map hf φ.continuous.aestronglyMeasurable, he,
    integral_map hg' φ.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul₀ hm]
  rfl

private theorem tendstoInLaw_stopped_infinite_of_ordinary
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} (hξ : IsCellDriving cL ξ ζ μ)
    (hOrd : TendstoInLaw atTop (boltzmannLaw q) (rankedBallPath θ) μ (rankedCellPath q c γ θ ξ ζ))
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsTiltedLaw (1 - θ) 1 ξ ζ μ (θ + 3 / 2) P)
    {U : ℕ → Measure BMap} (hU : ∀ ℓ, 1 ≤ ℓ → IsInfiniteBoltzmann q ℓ (U ℓ))
    (hX : AEPath P (fun z => rankedCellPath q c γ θ ξ ζ z.1))
    {T : ℝ≥0} (hT : ∀ᵐ w ∂μ, ContinuousAt (rankedCellPath q c γ θ ξ ζ w) T) :
    TendstoInLaw atTop (fun n => U (n + 1)) (fun n m => stop T (rankedBallPath θ (n + 1) m))
      P (fun z => stop T (rankedCellPath q c γ θ ξ ζ z.1)) := by
  let p := θ + 3 / 2
  have hp : 1 ≤ p := by dsimp [p]; linarith
  let _ : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let μn (n : ℕ) := boltzmannLaw q (n + 1)
  let (n : ℕ) : IsProbabilityMeasure (μn n) :=
    P64.isProbabilityMeasure_boltzmannLaw hq (Nat.succ_pos n)
  let X := rankedCellPath q c γ θ ξ ζ
  let Y (n : ℕ) := rankedBallPath θ (n + 1)
  let r (n : ℕ) := ⌊((n + 1 : ℕ) : ℝ) ^ (θ - 1) * T⌋₊
  let V (w : Ω) := rankedPower p (X w T)
  let L (n : ℕ) (m : BMap) := rankedPower p (Y n m T)
  choose D hm hD using fun n => exists_heightDensity (q := q) (γ := γ) (n + 1) (r n)
  have hc := continuous_rankedPower p (zero_le_one.trans hp)
  have hOrd' : TendstoInLaw atTop μn Y μ X :=
    hOrd.comp_tendsto (tendsto_add_atTop_nat 1)
  have hJoint : TendstoInLawJoint atTop μn (fun n m => stop T (Y n m)) L μ
      (fun w => stop T (X w)) V := by
    refine TendstoInLawJoint.map hOrd'
      (Ψ := fun z => (stop T z.1, rankedPower p (z.1 T))) ?_ ?_ ?_
    · exact (measurable_pi_iff.mpr fun t =>
        (CadlagPath.measurable_eval (min t T)).comp measurable_fst).prodMk
          (hc.measurable.comp ((CadlagPath.measurable_eval T).comp measurable_fst))
    · exact fun f _ hf => isCadlag_stop hf T
    · filter_upwards [hT] with w hw u d _ hu _
      exact ⟨j1Tendsto_stop hw hu, (hc.tendsto _).comp (j1Tendsto_eval hw hu)⟩
  have hcal (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n => μn n {m | ε < dist (L n m) (D n m)}) atTop (𝓝 0) := by
    have H := (tendsto_measure_heightLikelihood_power_error_zero hq hε).comp
      (tendsto_add_atTop_nat 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H
      (fun _ => bot_le) fun n => ?_
    apply measure_mono_ae
    filter_upwards [hD n] with m he
    intro hx
    refine ⟨r n, ?_⟩
    have hd := congrArg ENNReal.toReal he
    rw [ENNReal.coe_toReal] at hd
    change ε < dist (rankedPower p (Y n m T)) (D n m) at hx
    rw [NNReal.dist_eq, abs_sub_comm, hd, rankedPower_coe_eq_tsum hp] at hx
    exact hx
  have hJoint' := hJoint.slutsky_j1Near hJoint.aePath (fun n => (hm n).aemeasurable)
    (fun R η hη => by
      simp only [J1Near.refl _ hη.le, not_true_eq_false, ofPred_false, measure_empty]
      exact tendsto_const_nhds) hcal
  have hmean (n : ℕ) : (∫⁻ w, (D n w : ℝ≥0∞) ∂μn n) = 1 :=
    (lintegral_congr_ae (hD n)).trans
      (lintegral_heightLikelihood_eq_one hq (Nat.succ_pos n) (r n) (hU _ (Nat.succ_pos n)))
  have hY (n : ℕ) := aePath_stop (aePath_rankedBall_infinite hq (Nat.succ_pos n)
    (hU _ (Nat.succ_pos n))) T
  have hZ := aePath_stop hX T
  apply (tendstoInLawJoint_iff_integral hY (fun _ => aemeasurable_const) hZ aemeasurable_const).mpr
  intro ψ
  let φ : CadlagPath (EllDec p) →ᵇ ℝ :=
    ψ.compContinuous ⟨fun f => (f, ()), continuous_id.prodMk continuous_const⟩
  have H := tendsto_weighted_integral hJoint' hmean
    (lintegral_rankedCellPower_eq_one hq hθ hL hξ T) φ
  have hlim := integral_of_map_eq hJoint'.aemeasurable_mark_limit hZ.aemeasurable_ofFun
    hJoint'.aePath_limit.aemeasurable_ofFun (map_stop_upperTilt hq hθ hL hξ hP hOrd.aePath_limit hX T) φ
  rw [← hlim] at H
  refine H.congr fun n => ?_
  exact (integral_of_map_eq (hm n).aemeasurable (hY n).aemeasurable_ofFun
    (hJoint'.aePath n).aemeasurable_ofFun
    (map_stop_infiniteBoltzmann hq (Nat.succ_pos n) (hU _ (Nat.succ_pos n)) T (hD n)) φ).symm

/-- The infinite ranked convergence in Theorem 6.8 follows from its ordinary
ranked convergence by the absolute continuity of finite prefixes. -/
theorem tendstoInLaw_infinite_of_ordinary
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} (hξ : IsCellDriving cL ξ ζ μ)
    (hOrd : TendstoInLaw atTop (boltzmannLaw q) (rankedBallPath θ) μ (rankedCellPath q c γ θ ξ ζ))
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsTiltedLaw (1 - θ) 1 ξ ζ μ (θ + 3 / 2) P)
    (U : ℕ → Measure BMap) (hU : ∀ ℓ, 1 ≤ ℓ → IsInfiniteBoltzmann q ℓ (U ℓ)) :
    TendstoInLaw atTop U (rankedBallPath θ) P (fun z => rankedCellPath q c γ θ ξ ζ z.1) := by
  let _ : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  have hhalf : 1 / 2 < θ := by linarith
  obtain ⟨c', hc', had, _⟩ :=
    P52.exists_admissible_kappaTheta_cell ⟨hhalf, hq.2.2.2.2.1.le⟩
  have ha : cL.IsAdmissible (θ + 3 / 2) := (P66.kappaThetaCell_unique hhalf hL hc').symm ▸ had
  let _ : IsProbabilityMeasure P :=
    N21.isProbabilityMeasure_of_isTiltedLaw hξ zero_lt_one ⟨ha.2.1.le, ha.2.2.2.1⟩ ha.1 hP
  have hX := aePath_upperTilted_rankedCell_of_proposition6_6 proposition6_6_proof hq hθ hL hξ hP
  choose T hT hcont using fun k : ℕ => exists_aeContinuousAt_ge hOrd.aePath_limit (k : ℝ≥0)
  refine tendstoInLaw_infinite_rankedBall_of_cutoffs hq hU hX
    (Lcut := fun k ℓ m => stop (T k) (rankedBallPath θ ℓ m))
    (Xcut := fun k z => stop (T k) (rankedCellPath q c γ θ ξ ζ z.1)) ?_ ?_ ?_
  · exact fun k => tendstoInLaw_stopped_infinite_of_ordinary hq hθ hL hξ hOrd hP hU hX (hcont k)
  · intro R η hη
    have hR : ∀ᶠ k : ℕ in atTop, R ≤ T k := by
      obtain ⟨k, hk⟩ := exists_nat_ge R
      filter_upwards [eventually_ge_atTop k] with j hj
      exact hk.trans ((Nat.cast_le.mpr hj).trans (hT j))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hR] with k hk
    have he (n : ℕ) : {w | ∃ t ≤ R, η < dist (stop (T k) (rankedBallPath θ (n + 1) w) t)
        (rankedBallPath θ (n + 1) w t)} = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun w ⟨t, ht, h⟩ => by
        simp only [stop, min_eq_left (ht.trans hk), dist_self, hη.not_gt] at h
    have hz : limsup (fun _ : ℕ => (0 : ℝ≥0∞)) atTop = 0 := limsup_const_bot
    simp only [he, measure_empty, hz]
  · intro R η hη
    obtain ⟨k, hk⟩ := exists_nat_ge R
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k] with j hj
    have he : {w : Ω × (ℕ → ℕ) | ∃ t ≤ R, η < dist (stop (T j) (rankedCellPath q c γ θ ξ ζ w.1) t)
        (rankedCellPath q c γ θ ξ ζ w.1 t)} = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun w ⟨t, ht, h⟩ => by
        have hle := ht.trans (hk.trans ((Nat.cast_le.mpr hj).trans (hT j)))
        simp only [stop, min_eq_left hle, dist_self, hη.not_gt] at h
    rw [he, measure_empty]

end GrowthFragmentationMartingales.T68I
