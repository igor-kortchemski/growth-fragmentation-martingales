/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.Approximation
public import GrowthFragmentationMartingales.Proofs.T68R.HeightHistory
public import GrowthFragmentationMartingales.Proofs.T68R.LostPower
public import GrowthFragmentationMartingales.Proofs.T68.PointedCylinder
public import GrowthFragmentationMartingales.Proofs.T68.RankedConvergence
public import GrowthFragmentationMartingales.Proofs.Area.RealTime
public import GrowthFragmentationMartingales.Proofs.L32.PopulationMeasurable

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

open T68

/-- The rescaled ranked cell population in Theorem 6.8. -/
@[expose] noncomputable def rankedCellPath {Ω : Type*} (q : ℕ → NNReal) (c γ θ : ℝ)
    (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞) (w : Ω) (t : ℝ≥0) :
    EllDec (θ + 3 / 2) :=
  rankFamily (θ + 3 / 2) fun u : Ulam =>
    cellAt (1 - θ) 1 (ξ w) (ζ w) u (Real.toNNReal ((2 * cq c θ / aq q γ) * t))

/-- Fixed-time measurability of the ranked readout follows from
coordinate measurability and summability under the observation law.
The observation law may be tilted and the driver may be read through
a measurable projection. -/
theorem aemeasurable_rankedCellPath {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {μ : Measure Ω} {ν : Measure W} {cL : Characteristics}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving cL ξ ζ μ) {f : W → Ω} (hf : Measurable f)
    (q : ℕ → NNReal) (c γ θ : ℝ) (hp : 1 ≤ θ + 3 / 2)
    (hfinite : ∀ᵐ w ∂ν, ∀ t, popSum (1 - θ) 1 (ξ (f w)) (ζ (f w)) (θ + 3 / 2) t < ⊤)
    (t : ℝ≥0) : AEMeasurable (fun w => rankedCellPath q c γ θ ξ ζ (f w) t) ν := by
  let s := Real.toNNReal ((2 * cq c θ / aq q γ) * t)
  let p := θ + 3 / 2
  let x (w : W) (u : Ulam) := cellAt (1 - θ) 1 (ξ (f w)) (ζ (f w)) u s
  have hx (w : W) (u : Ulam) : 0 ≤ x w u := N26.cellAt_nonneg zero_le_one _ _ _ _
  let Y (F : Finset Ulam) (w : W) := rankFamily p fun u : F => x w u
  change AEMeasurable (fun w => rankFamily p (x w)) ν
  refine aemeasurable_of_tendsto_metrizable_ae (atTop : Filter (Finset Ulam)) (f := Y) ?_ ?_
  · intro F
    have H := (continuous_rankFamily_posPart (J := F) hp).measurable.comp
      (Measurable.of_eval fun u : F => (N6.measurable_cellAt hξ (1 - θ) 1 u s).comp hf)
    have he : (fun w => rankFamily p fun j : F => max 0 (x w j)) = Y F := by
      funext w
      exact congrArg (rankFamily p) (funext fun j => max_eq_right (hx w j))
    rw [← he]
    exact H.aemeasurable
  · filter_upwards [hfinite] with w hw
    let a (u : Ulam) : NNReal := ⟨x w u ^ p, Real.rpow_nonneg (hx w u) _⟩
    have ha (u : Ulam) : (a u : ℝ≥0∞) = ENNReal.ofReal (x w u ^ p) := by
      exact ENNReal.coe_nnreal_eq (a u)
    have H : Summable (fun u => x w u ^ p) := by
      apply (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := a)).mp
      have he : (∑' u, (a u : ℝ≥0∞)) = popSum (1 - θ) 1 (ξ (f w)) (ζ (f w)) p s := by
        unfold popSum
        apply tsum_congr
        intro u
        change (a u : ℝ≥0∞) = if 0 < x w u then ENNReal.ofReal (x w u ^ p) else 0
        rw [ha]
        by_cases h : 0 < x w u
        · rw [ite_eq_left h]
        · rw [ite_eq_right h, le_antisymm (le_of_not_gt h) (hx w u),
            Real.zero_rpow (zero_lt_one.trans_le hp).ne', ENNReal.ofReal_zero]
      exact he ▸ (hw s).ne
    have Hsum : Tendsto (fun F : Finset Ulam => ∑ u ∈ F, x w u ^ p)
        atTop (𝓝 (∑' u, x w u ^ p)) := H.hasSum
    have hlim : Tendsto (fun F : Finset Ulam => (∑' u, x w u ^ p) - ∑ u ∈ F, x w u ^ p)
        atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := ∑' u, x w u ^ p)).sub Hsum
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hlim.eventually_lt_const (Real.rpow_pos_of_pos hε p)] with F hF
    exact (Real.rpow_lt_rpow_iff dist_nonneg hε.le (zero_lt_one.trans_le hp)).mp
      ((dist_rankFamily_restrict_rpow_le hp F (x w) (hx w) H).trans_lt hF)

/-- The ranked path with the halt-hole discard at an integer cutoff. -/
@[expose] noncomputable def cutHolePathAt (θ : ℝ) (cutoff ℓ : ℕ) (m : BMap) (t : ℝ≥0) :
    EllDec (θ + 3 / 2) :=
  cutHoleRank θ ℓ cutoff m ⌊(ℓ : ℝ) ^ (θ - 1) * t⌋₊

/-- The ranked path with the halt-hole discard at cutoff `ℓ / (k + 1)`. -/
@[expose] noncomputable def cutHolePath (θ : ℝ) (k ℓ : ℕ) :=
  cutHolePathAt θ (ℓ / (k + 1)) ℓ

theorem tendstoInLaw_of_succ_of_aePath {Ω W E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace W] [MetricSpace E] [MeasurableSpace E]
    {μ : ℕ → Measure Ω} {Y : ℕ → Ω → ℝ≥0 → E} {ν : Measure W} {Z : W → ℝ≥0 → E}
    (h0 : AEPath (μ 0) (Y 0))
    (h : TendstoInLaw atTop (fun n => μ (n + 1)) (fun n => Y (n + 1)) ν Z) :
    TendstoInLaw atTop μ Y ν Z := by
  have H (n : ℕ) : AEPath (μ n) (Y n) := by
    cases n with
    | zero => exact h0
    | succ n => exact h.aePath n
  exact ⟨fun n => ⟨(H n).1, aemeasurable_const⟩, h.2.1, fun n => (H n).2,
    h.2.2.2.1, fun f hf hb hc => (tendsto_add_atTop_iff_nat 1).mp (h.2.2.2.2 f hf hb hc)⟩

theorem tendstoInLaw_ranked_of_metric_cutoffs
    {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W] {p : ℝ}
    {μ : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {Y : ℕ → Ω → ℝ≥0 → EllDec p} {Z : W → ℝ≥0 → EllDec p}
    {Ycut : ℕ → ℕ → Ω → ℝ≥0 → EllDec p} {Zcut : ℕ → W → ℝ≥0 → EllDec p}
    (hY : ∀ n, AEPath (μ n) (Y n)) (hZ : AEPath ν Z)
    (hcut : ∀ k, TendstoInLaw atTop μ (Ycut k) ν (Zcut k))
    (hmap : ∀ (T : ℝ≥0) (η : ℝ), 0 < η →
      Tendsto (fun k => limsup (fun n => μ n {w | ∃ t ≤ T,
        η < dist (Ycut k n w t) (Y n w t)}) atTop) atTop (𝓝 0))
    (hcell : ∀ (T : ℝ≥0) (η : ℝ), 0 < η →
      Tendsto (fun k => ν {w | ∃ t ≤ T, η < dist (Zcut k w t) (Z w t)}) atTop (𝓝 0)) :
    TendstoInLaw atTop μ Y ν Z := by
  refine tendstoInLawJoint_of_approx (m := atTop) hY (fun _ => aemeasurable_const)
    hZ aemeasurable_const hcut hmap ?_ hcell ?_
  · intro η hη
    have hz : limsup (fun _ : ℕ => (0 : ℝ≥0∞)) atTop = 0 := limsup_const_bot
    simp [hη.not_gt, hz]
  · intro η hη
    simp [hη.not_gt]

private theorem cutHole_metric_event_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (m : Ω → BMap) (hf : ∀ᵐ w ∂μ, Finite (m w).Dart)
    {θ : ℝ} (hp : 1 ≤ θ + 3 / 2) (cutoff ℓ : ℕ) (T : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    μ {w | ∃ t ≤ T, η < dist (cutHolePathAt θ cutoff ℓ (m w) t) (rankedBallPath θ ℓ (m w) t)} ≤
      μ {w | ∃ r, η ^ (θ + 3 / 2) ≤ cutoffLostPower θ ℓ cutoff (m w) r} := by
  refine measure_mono_ae ?_
  filter_upwards [hf] with w hw
  rintro ⟨t, _, ht⟩
  let : Finite (m w).Dart := hw
  let r := ⌊(ℓ : ℝ) ^ (θ - 1) * t⌋₊
  have H := dist_cutHoleRank_rpow_le_cutoffLostPower hp ℓ cutoff (m w) r
  change η < dist (cutHoleRank θ ℓ cutoff (m w) r)
    (rankFamily (θ + 3 / 2) fun D : dualBallCycles (m w).toRootedMap r =>
      (D.val.ncard : ℝ) / 2 / ℓ) at ht
  rw [dist_comm] at H
  exact ⟨r, (Real.rpow_lt_rpow hη.le ht (zero_lt_one.trans_le hp)).le.trans H⟩

/-- The ordinary error estimate applies to any sequence of integer cutoffs
bounded by a vanishing fraction of the root perimeter. -/
theorem tendsto_ordinary_cutHole_metric_error_of_sequence
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hpath : ∀ ℓ cutoff, ∀ᵐ m ∂boltzmannLaw q ℓ,
      ∀ k, FirstHalt (cutoffLayerAlgorithm cutoff) m k →
        ∀ d ∈ ((cutoffLayerAlgorithm cutoff).explore m k).sides,
          ExploredPath ((cutoffLayerAlgorithm cutoff).explore m k)
            (faceHeight m.toRootedMap (m.leftFace d)) d)
    {K : ℕ → ℕ → ℕ} {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hK : ∀ k ℓ, (K k ℓ : ℝ) ≤ b k * ℓ) (T : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun k => limsup (fun n => boltzmannLaw q (n + 1) {m | ∃ t ≤ T,
      η < dist (cutHolePathAt θ (K k (n + 1)) (n + 1) m t) (rankedBallPath θ (n + 1) m t)}) atTop)
      atTop (𝓝 0) := by
  have hp : 1 ≤ θ + 3 / 2 := by linarith [hq.2.2.2.1]
  let ε := η ^ (θ + 3 / 2)
  have he : 0 < ε := Real.rpow_pos_of_pos hη _
  obtain ⟨C, hC, htail⟩ := exists_cutoffLostPower_tail_le hq
  have hlim : Tendsto (fun k => ENNReal.ofReal (C * b k / ε)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, zero_div, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hb.const_mul C).div_const ε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) fun k => limsup_le_of_le isCobounded_le_of_bot (Eventually.of_forall fun n => ?_)
  have H := cutHole_metric_event_le (boltzmannLaw q (n + 1)) id
    (P64.ae_finiteDart_boltzmannLaw q (n + 1)) hp (K k (n + 1)) (n + 1) T hη
  refine H.trans ((htail (Nat.succ_pos n) (K k (n + 1)) he (hpath _ _)).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  calc
    _ ≤ C * (b k * ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) / ε := by
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hK k (n + 1)) hC.le) hn.le) he.le
    _ = _ := by rw [← mul_assoc, mul_div_cancel_right₀ _ hn.ne']

/-- The pointed error estimate also applies along any vanishing
sequence of cutoff fractions. -/
theorem tendsto_pointed_cutHole_metric_error_of_sequence
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hpath : ∀ ℓ cutoff, ∀ᵐ m ∂boltzmannLaw q ℓ,
      ∀ k, FirstHalt (cutoffLayerAlgorithm cutoff) m k →
        ∀ d ∈ ((cutoffLayerAlgorithm cutoff).explore m k).sides,
          ExploredPath ((cutoffLayerAlgorithm cutoff).explore m k)
            (faceHeight m.toRootedMap (m.leftFace d)) d)
    {K : ℕ → ℕ → ℕ} {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hK : ∀ k ℓ, (K k ℓ : ℝ) ≤ b k * ℓ) (T : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun k => limsup (fun n => pointedBoltzmannLaw q (n + 1) {w | ∃ t ≤ T,
      η < dist (cutHolePathAt θ (K k (n + 1)) (n + 1) w.map t) (rankedBallPath θ (n + 1) w.map t)}) atTop)
      atTop (𝓝 0) := by
  have hp : 1 ≤ θ + 3 / 2 := by linarith [hq.2.2.2.1]
  apply tendsto_order.mpr
  refine ⟨fun _ h => (not_lt_of_ge bot_le h).elim, fun e he => ?_⟩
  obtain ⟨a, ha, hae⟩ : ∃ a : ℝ, 0 < a ∧ ENNReal.ofReal a < e := by
    obtain ⟨v, hv, hve⟩ := exists_between he
    have hvt : v ≠ ⊤ := ne_top_of_lt hve
    exact ⟨v.toReal, ENNReal.toReal_pos hv.ne' hvt, by rwa [ENNReal.ofReal_toReal hvt]⟩
  obtain ⟨δ, hδ, ht⟩ := eventually_pointedBoltzmann_cutoffLostPower_small hq hpath
    (Real.rpow_pos_of_pos hη _) ha
  filter_upwards [hb.eventually_lt_const hδ] with k hk
  refine (limsup_le_of_le isCobounded_le_of_bot ?_).trans_lt hae
  filter_upwards [ht] with n hn
  have H := cutHole_metric_event_le (pointedBoltzmannLaw q (n + 1)) PMap.map
    (ae_pointedBoltzmann_finiteDart q (n + 1)) hp (K k (n + 1)) (n + 1) T hη
  have hbound : (K k (n + 1) : ℝ) ≤ δ * ((n + 1 : ℕ) : ℝ) :=
    (hK k (n + 1)).trans (mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg _))
  exact H.trans (hn (K k (n + 1)) (by simpa only [Nat.cast_add, Nat.cast_one] using hbound)).le

/-- The error from the halt-hole discard tends to zero under the
ordinary Boltzmann laws, uniformly over bounded time intervals. -/
theorem tendsto_ordinary_cutHole_metric_error
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hpath : ∀ ℓ cutoff, ∀ᵐ m ∂boltzmannLaw q ℓ,
      ∀ k, FirstHalt (cutoffLayerAlgorithm cutoff) m k →
        ∀ d ∈ ((cutoffLayerAlgorithm cutoff).explore m k).sides,
          ExploredPath ((cutoffLayerAlgorithm cutoff).explore m k)
            (faceHeight m.toRootedMap (m.leftFace d)) d)
    (T : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun k => limsup (fun n => boltzmannLaw q (n + 1) {m | ∃ t ≤ T,
      η < dist (cutHolePath θ k (n + 1) m t) (rankedBallPath θ (n + 1) m t)}) atTop)
      atTop (𝓝 0) := by
  apply tendsto_ordinary_cutHole_metric_error_of_sequence hq hpath (K := fun k ℓ => ℓ / (k + 1)) (b := fun k => 1 / ((k : ℝ) + 1))
    tendsto_one_div_add_atTop_nhds_zero_nat ?_ T hη
  intro k ℓ
  calc
    _ ≤ (ℓ : ℝ) / ((k + 1 : ℕ) : ℝ) := Nat.cast_div_le
    _ = _ := by simp only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, one_mul, mul_comm]

/-- The same metric error estimate for pointed maps. -/
theorem tendsto_pointed_cutHole_metric_error
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hpath : ∀ ℓ cutoff, ∀ᵐ m ∂boltzmannLaw q ℓ,
      ∀ k, FirstHalt (cutoffLayerAlgorithm cutoff) m k →
        ∀ d ∈ ((cutoffLayerAlgorithm cutoff).explore m k).sides,
          ExploredPath ((cutoffLayerAlgorithm cutoff).explore m k)
            (faceHeight m.toRootedMap (m.leftFace d)) d)
    (T : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun k => limsup (fun n => pointedBoltzmannLaw q (n + 1) {w | ∃ t ≤ T,
      η < dist (cutHolePath θ k (n + 1) w.map t) (rankedBallPath θ (n + 1) w.map t)}) atTop)
      atTop (𝓝 0) := by
  apply tendsto_pointed_cutHole_metric_error_of_sequence hq hpath (K := fun k ℓ => ℓ / (k + 1)) (b := fun k => 1 / ((k : ℝ) + 1))
    tendsto_one_div_add_atTop_nhds_zero_nat ?_ T hη
  intro k ℓ
  calc
    _ ≤ (ℓ : ℝ) / ((k + 1 : ℕ) : ℝ) := Nat.cast_div_le
    _ = _ := by simp only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, one_mul, mul_comm]

theorem rankFamily_const_zero {J : Type*} {p : ℝ} (hp : 1 ≤ p) :
    (rankFamily p fun _ : J => (0 : ℝ)) = 0 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  obtain ⟨hc, _⟩ := rankFamily_spec_and_sum hp (fun _ : J => (0 : ℝ))
    (fun _ => le_rfl) (by simp only [Real.zero_rpow hp0]; exact summable_zero)
  apply DFunLike.ext
  intro i
  refine le_antisymm (ranked_le_of_counts (z := 0) (fun a ha => ?_) i) ((rankFamily _ _).2.2 i)
  change {i | a < (rankFamily p fun _ : J => (0 : ℝ)) i}.encard ≤ {i : ℕ | a < (0 : ℝ)}.encard
  rw [hc a ha]
  simp [ha.not_gt]

private theorem aePath_rankedBall_zero (θ : ℝ) (hp : 1 ≤ θ + 3 / 2) (μ : Measure BMap) :
    AEPath μ (rankedBallPath θ 0) := by
  have H (m : BMap) (t : ℝ≥0) : rankedBallPath θ 0 m t = 0 := by
    unfold rankedBallPath
    simp only [Nat.cast_zero, div_zero, rankFamily_const_zero hp]
  refine ⟨fun t => ?_, Eventually.of_forall (isCadlag_rankedBallPath θ 0)⟩
  simpa only [H] using (aemeasurable_const (b := (0 : EllDec (θ + 3 / 2))) :
    AEMeasurable (fun _ : BMap => (0 : EllDec (θ + 3 / 2))) μ)

/-- The ordinary clause of the ranked approximation, given convergence
of the halt-hole cutoff paths and approximation on the cell side. -/
theorem tendstoInLaw_ordinary_rankedBall_of_cutoffs
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {Xcut : ℕ → Ω → ℝ≥0 → EllDec (θ + 3 / 2)}
    (hpath : ∀ ℓ cutoff, ∀ᵐ m ∂boltzmannLaw q ℓ,
      ∀ k, FirstHalt (cutoffLayerAlgorithm cutoff) m k →
        ∀ d ∈ ((cutoffLayerAlgorithm cutoff).explore m k).sides,
          ExploredPath ((cutoffLayerAlgorithm cutoff).explore m k)
            (faceHeight m.toRootedMap (m.leftFace d)) d)
    (hX : AEPath μ (rankedCellPath q c γ θ ξ ζ))
    (hcut : ∀ k, TendstoInLaw atTop (fun n => boltzmannLaw q (n + 1))
      (fun n => cutHolePath θ k (n + 1)) μ (Xcut k))
    (hcell : ∀ (T : ℝ≥0) (η : ℝ), 0 < η →
      Tendsto (fun k => μ {w | ∃ t ≤ T,
        η < dist (Xcut k w t) (rankedCellPath q c γ θ ξ ζ w t)}) atTop (𝓝 0)) :
    TendstoInLaw atTop (boltzmannLaw q) (rankedBallPath θ) μ (rankedCellPath q c γ θ ξ ζ) := by
  let (n : ℕ) : IsProbabilityMeasure (boltzmannLaw q (n + 1)) :=
    P64.isProbabilityMeasure_boltzmannLaw hq (Nat.succ_pos n)
  exact tendstoInLaw_of_succ_of_aePath (aePath_rankedBall_ordinary q θ 0)
    (tendstoInLaw_ranked_of_metric_cutoffs (fun n => aePath_rankedBall_ordinary q θ (n + 1))
      hX hcut (fun T _ hη => tendsto_ordinary_cutHole_metric_error hq hpath T hη) hcell)

/-- The pointed clause of the ranked approximation. Ordinary geometric
control transfers to the pointed law through its map marginal. -/
theorem tendstoInLaw_pointed_rankedBall_of_cutoffs
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure (Ω × (ℕ → ℕ))} [IsProbabilityMeasure P]
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {Xcut : ℕ → (Ω × (ℕ → ℕ)) → ℝ≥0 → EllDec (θ + 3 / 2)}
    (hpath : ∀ ℓ cutoff, ∀ᵐ m ∂boltzmannLaw q ℓ,
      ∀ k, FirstHalt (cutoffLayerAlgorithm cutoff) m k →
        ∀ d ∈ ((cutoffLayerAlgorithm cutoff).explore m k).sides,
          ExploredPath ((cutoffLayerAlgorithm cutoff).explore m k)
            (faceHeight m.toRootedMap (m.leftFace d)) d)
    (hX : AEPath P (fun w => rankedCellPath q c γ θ ξ ζ w.1))
    (hcut : ∀ k, TendstoInLaw atTop (fun n => pointedBoltzmannLaw q (n + 1))
      (fun n w => cutHolePath θ k (n + 1) w.map) P (Xcut k))
    (hcell : ∀ (T : ℝ≥0) (η : ℝ), 0 < η →
      Tendsto (fun k => P {w | ∃ t ≤ T,
        η < dist (Xcut k w t) (rankedCellPath q c γ θ ξ ζ w.1 t)}) atTop (𝓝 0)) :
    TendstoInLaw atTop (pointedBoltzmannLaw q) (fun ℓ w => rankedBallPath θ ℓ w.map)
      P (fun w => rankedCellPath q c γ θ ξ ζ w.1) := by
  let (n : ℕ) : IsProbabilityMeasure (pointedBoltzmannLaw q (n + 1)) :=
    N12.pointedBoltzmannLaw_prob q (Nat.succ_pos n) (P63.partWpt_pos hq (Nat.succ_pos n))
      (lt_top_iff_ne_top.mpr (P63.partWpt_ne_top hq (Nat.succ_pos n)))
  exact tendstoInLaw_of_succ_of_aePath (aePath_rankedBall_pointed q θ 0)
    (tendstoInLaw_ranked_of_metric_cutoffs (fun n => aePath_rankedBall_pointed q θ (n + 1))
      hX hcut (fun T _ hη => tendsto_pointed_cutHole_metric_error hq hpath T hη) hcell)

/-- The infinite clause of the ranked approximation, with cutoff
convergence and the two uniform errors explicit. -/
theorem tendstoInLaw_infinite_rankedBall_of_cutoffs
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure (Ω × (ℕ → ℕ))} [IsProbabilityMeasure P]
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {U : ℕ → Measure BMap} (hU : ∀ k, 1 ≤ k → IsInfiniteBoltzmann q k (U k))
    {Lcut : ℕ → ℕ → BMap → ℝ≥0 → EllDec (θ + 3 / 2)}
    {Xcut : ℕ → (Ω × (ℕ → ℕ)) → ℝ≥0 → EllDec (θ + 3 / 2)}
    (hX : AEPath P (fun w => rankedCellPath q c γ θ ξ ζ w.1))
    (hcut : ∀ k, TendstoInLaw atTop (fun n => U (n + 1))
      (fun n => Lcut k (n + 1)) P (Xcut k))
    (hmap : ∀ (T : ℝ≥0) (η : ℝ), 0 < η →
      Tendsto (fun k => limsup (fun n => U (n + 1) {w | ∃ t ≤ T,
        η < dist (Lcut k (n + 1) w t) (rankedBallPath θ (n + 1) w t)}) atTop) atTop (𝓝 0))
    (hcell : ∀ (T : ℝ≥0) (η : ℝ), 0 < η →
      Tendsto (fun k => P {w | ∃ t ≤ T,
        η < dist (Xcut k w t) (rankedCellPath q c γ θ ξ ζ w.1 t)}) atTop (𝓝 0)) :
    TendstoInLaw atTop U (rankedBallPath θ) P (fun w => rankedCellPath q c γ θ ξ ζ w.1) := by
  let (n : ℕ) : IsProbabilityMeasure (U (n + 1)) := (hU (n + 1) (Nat.succ_pos n)).1
  have hp : 1 ≤ θ + 3 / 2 := by linarith [hq.2.2.2.1]
  exact tendstoInLaw_of_succ_of_aePath (aePath_rankedBall_zero θ hp (U 0))
    (tendstoInLaw_ranked_of_metric_cutoffs
      (fun n => aePath_rankedBall_infinite hq (Nat.succ_pos n) (hU (n + 1) (Nat.succ_pos n)))
      hX hcut hmap hcell)

end GrowthFragmentationMartingales.T68R
