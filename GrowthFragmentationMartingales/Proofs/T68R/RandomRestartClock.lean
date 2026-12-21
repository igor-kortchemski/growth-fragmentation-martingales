/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.OrdinaryRestartSeed
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedFullMesh

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

open T68 K4InverseSampling

/-- A vanishing exceptional probability for each deterministic restart
perimeter also vanishes at history-dependent perimeters diverging almost
surely, provided the seed is independent of the history. -/
theorem tendsto_measure_random_restart_bad
    {W V : Type*} [MeasurableSpace W] [MeasurableSpace V]
    {μ : Measure W} {σ : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure σ]
    (p : ℕ → W → ℕ) (hp : ∀ n, Measurable (p n))
    (hdiv : ∀ᵐ w ∂μ, Tendsto (fun n => p n w) atTop atTop)
    (B : ℕ → Set V) (hB : Tendsto (fun k => σ (B k)) atTop (𝓝 0)) :
    Tendsto (fun n => μ.prod σ {z | z.2 ∈ B (p n z.1)}) atTop (𝓝 0) := by
  let C (k : ℕ) := toMeasurable σ (B k)
  have hC (k : ℕ) : MeasurableSet (C k) := measurableSet_toMeasurable _ _
  have hmeas (n : ℕ) : MeasurableSet {z : W × V | z.2 ∈ C (p n z.1)} := by
    have he : {z : W × V | z.2 ∈ C (p n z.1)} =
        ⋃ k : ℕ, (p n ⁻¹' {k}) ×ˢ C k := by ext z; simp
    rw [he]
    exact MeasurableSet.iUnion fun k => ((hp n) (measurableSet_singleton _)).prod (hC k)
  have hσ : ∀ᵐ w ∂μ, Tendsto (fun n => σ (C (p n w))) atTop (𝓝 0) := by
    filter_upwards [hdiv] with w hw
    simpa only [C, measure_toMeasurable, Function.comp_def] using hB.comp hw
  have hm (n : ℕ) : Measurable (fun w => σ (C (p n w))) :=
    (measurable_of_countable (fun k => σ (C k))).comp (hp n)
  have hlim : Tendsto (fun n => ∫⁻ w, σ (C (p n w)) ∂μ) atTop (𝓝 0) := by
    simpa only [lintegral_zero] using
      tendsto_lintegral_of_dominated_convergence (fun _ : W => (1 : ℝ≥0∞)) hm
        (fun n => ae_of_all _ fun w => prob_le_one) (by simp) hσ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) fun n => ?_
  calc
    _ ≤ μ.prod σ {z | z.2 ∈ C (p n z.1)} := measure_mono fun z hz => subset_toMeasurable _ _ hz
    _ = _ := Measure.prod_apply (hmeas n)

/-- Uniformly small bad sets for a countable family of restart
observations are eventually avoided on a single subsequence. -/
theorem exists_subseq_random_restart_notMem
    {I W V : Type*} [Countable I] [MeasurableSpace W] [MeasurableSpace V]
    {μ : Measure W} {σ : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure σ]
    (p : I → ℕ → W → ℕ) (hp : ∀ i n, Measurable (p i n))
    (hdiv : ∀ i, ∀ᵐ w ∂μ, Tendsto (fun n => p i n w) atTop atTop)
    (B : I → ℕ → Set V) (hB : ∀ i, Tendsto (fun k => σ (B i k)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ z ∂μ.prod σ,
      ∀ i, ∀ᶠ n in atTop, z.2 ∉ B i (p i (φ n) z.1) :=
  exists_subseq_ae_eventually_notMem (fun i n => {z : W × V | z.2 ∈ B i (p i n z.1)}) fun i =>
    tendsto_measure_random_restart_bad (p i) (hp i) (hdiv i) (B i) (hB i)

/-- Compact live-band estimates calibrated at the perimeters selected
by a random history. One subsequence serves every restart in the
countable family. -/
theorem exists_subseq_ordinary_random_reciprocalApprox
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {I W V : Type*} [Countable I] [MeasurableSpace W] [MeasurableSpace V]
    {μ : Measure W} {σ : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure σ]
    (p : I → ℕ → W → ℕ) (hp : ∀ i n, Measurable (p i n))
    (hdiv : ∀ i, ∀ᵐ w ∂μ, Tendsto (fun n => p i n w) atTop atTop)
    (m : I → ℕ → V → BMap) (hm : ∀ i k, AEMeasurable (m i k) σ)
    (hlaw : ∀ i k, 0 < k → σ.map (m i k) = boltzmannLaw q k)
    (d : ℕ → ℝ) (hd : Tendsto d atTop atTop) (τ : I → W × V → ℝ≥0∞)
    (hLive : ∀ᵐ z ∂μ.prod σ, ∀ i T, T ∈ beforeAbsorption (τ i z) →
      ∃ f > (0 : ℝ), ∃ b : ℝ, ∀ᶠ n in atTop,
        ∀ j ≤ ⌊(p i n z.1 : ℝ) * d (p i n z.1) * T⌋₊,
          f ≤ (layerAlgorithm.perimLargest (m i (p i n z.1) z.2) j : ℝ) / p i n z.1 ∧
          (layerAlgorithm.perimLargest (m i (p i n z.1) z.2) j : ℝ) / p i n z.1 ≤ b) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ z ∂μ.prod σ, ∀ i T, T ∈ beforeAbsorption (τ i z) →
      TendstoUniformlyOn (fun n (t : ℝ≥0) =>
        ordinaryClockError q γ (p i (φ n) z.1) (d (p i (φ n) z.1)) t
          (m i (p i (φ n) z.1) z.2)) (fun _ => 0) atTop (Iic T) := by
  let C := I × ℕ × ℕ × ℚ × ℕ
  let floor (j : C) : ℝ := 1 / ((j.2.1 : ℝ) + 1)
  let cap (j : C) : ℝ := (j.2.2.1 : ℝ) + 1
  let horizon (j : C) : ℝ := max 0 j.2.2.2.1
  let tol (j : C) : ℝ := 1 / ((j.2.2.2.2 : ℝ) + 1)
  let B (j : C) (k : ℕ) := {u : BMap |
    (∀ l ≤ ⌊(k : ℝ) * d k * horizon j⌋₊,
      floor j ≤ (layerAlgorithm.perimLargest u l : ℝ) / k ∧
        (layerAlgorithm.perimLargest u l : ℝ) / k ≤ cap j) ∧
    ∃ t ∈ Icc (0 : ℝ) (horizon j), tol j ≤ |ordinaryClockError q γ k (d k) t u|}
  let E (j : C) (k : ℕ) := (m j.1 k) ⁻¹' B j k
  have hE (j : C) : Tendsto (fun k => σ (E j k)) atTop (𝓝 0) := by
    have H := tendsto_ordinary_reciprocalClock_on_band_of_scale hq hθ
      (show 0 < floor j by dsimp [floor]; positivity) (show 0 < cap j by dsimp [cap]; positivity)
      (show 0 ≤ horizon j from le_max_left _ _) d hd
      (show 0 < tol j by dsimp [tol]; positivity)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H (Eventually.of_forall fun _ => bot_le)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    exact measure_preimage_le_of_map (hm j.1 k) (hlaw j.1 k hk) _
  obtain ⟨φ, hφ, hφ'⟩ :=
    exists_subseq_random_restart_notMem (fun j : C => p j.1)
      (fun j n => hp j.1 n) (fun j => hdiv j.1) E hE
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hφ', hLive] with z hz hzLive i T hT
  obtain ⟨v, hTv, hvτ⟩ := exists_between (show (T : ℝ≥0∞) < τ i z from hT)
  have hvTop : v ≠ ⊤ := ne_of_lt (hvτ.trans_le le_top)
  have hv : T < v.toNNReal := ENNReal.coe_lt_coe.mp
    (by simpa only [ENNReal.coe_toNNReal hvTop] using hTv)
  obtain ⟨Q, hTQ, hQv⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hv)
  have hQ : 0 ≤ (Q : ℝ) := T.2.trans hTQ.le
  let R := Real.toNNReal Q
  have hR : R ∈ beforeAbsorption (τ i z) := by
    have H : R ≤ v.toNNReal := NNReal.coe_le_coe.mp
      (by simpa only [R, Real.coe_toNNReal _ hQ] using hQv.le)
    exact (ENNReal.coe_le_coe.mpr H).trans_lt (by rwa [ENNReal.coe_toNNReal hvTop])
  obtain ⟨f, hf, b, hBand⟩ := hzLive i R hR
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hf
  obtain ⟨k, hk⟩ := exists_nat_ge b
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨l, hl⟩ := exists_nat_one_div_lt hε
  let a : C := (i, j, k, Q, l)
  have ha : horizon a = R := by
    change max 0 (Q : ℝ) = ((Real.toNNReal (Q : ℝ) : ℝ≥0) : ℝ)
    rw [max_eq_right hQ, Real.coe_toNNReal _ hQ]
  filter_upwards [hz a, hφ.tendsto_atTop.eventually hBand] with n hn hb t ht
  rw [Real.dist_eq, zero_sub, abs_neg]
  refine ((lt_of_not_ge ?_) : _ < tol a).trans hl
  intro hbad
  apply hn
  refine ⟨fun l hl => ?_, t, ⟨t.2, ?_⟩, hbad⟩
  · rw [ha] at hl
    have H := hb l hl
    exact ⟨hj.le.trans H.1, H.2.trans (hk.trans (by dsimp [cap, a]; linarith))⟩
  · exact (NNReal.coe_le_coe.mpr ht).trans (hTQ.le.trans (le_max_right _ _))

/-- The restarted map paths and the calibrated layer clocks converge
on the same subsequence, uniformly on compact live intervals. The
selected half-perimeters may depend on the entire previous history. -/
theorem exists_subseq_ordinary_random_fullMesh
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {I W V : Type*} [Countable I] [MeasurableSpace W] [MeasurableSpace V]
    {μ : Measure W} {σ : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure σ]
    (p : I → ℕ → W → ℕ) (hp : ∀ i n, Measurable (p i n))
    (hdiv : ∀ i, ∀ᵐ w ∂μ, Tendsto (fun n => p i n w) atTop atTop)
    (hperim : ∀ i n w, 0 < p i n w)
    (m : I → ℕ → V → BMap) (hm : ∀ i k, AEMeasurable (m i k) σ)
    (hlaw : ∀ i k, 0 < k → σ.map (m i k) = boltzmannLaw q k)
    (d : ℕ → ℝ) (hd : Tendsto d atTop atTop)
    (hpos : ∀ i n w, 0 < d (p i n w))
    (y : I → W × V → Path) (ζ : I → W × V → ℝ≥0∞) :
    let a i n w := Real.toNNReal ((p i n w : ℝ) * d (p i n w))
    let u i n (z : W × V) j :=
      (layerAlgorithm.perimLargest (m i (p i n z.1) z.2) j : ℝ) / p i n z.1
    let qtime := (cq c θ).toNNReal
    let speed := (2 * cq c θ / aq q γ).toNNReal
    let τ i z := lampertiTotal (-θ) (y i z) (ζ i z) / (qtime : ℝ≥0∞)
    let X i z t := cellProcess (-θ) 1 (y i z) (ζ i z) (qtime * t)
    (∀ᵐ z ∂μ.prod σ, ∀ i, IsCadlag (y i z) ∧ IsCadlag (cellProcess (-θ) 1 (y i z) (ζ i z)) ∧
      J1Tendsto (fun n => meshPath (a i n z.1) (u i n z)) (X i z)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ z ∂μ.prod σ, ∀ i,
      J1Tendsto (fun n => meshPath (a i (φ n) z.1) (u i (φ n) z)) (X i z) ∧
      ∀ T ∈ beforeAbsorption (τ i z), TendstoUniformlyOn
        (fun n => meshPath (a i (φ n) z.1) (fun j =>
          (layerWatchHeight (m i (p i (φ n) z.1) z.2) EdgePeelingAlgorithm.pickLargest j : ℝ≥0) /
            (d (p i (φ n) z.1)).toNNReal))
        (calibratedHeight θ (y i z) qtime speed) atTop (Iic T) := by
  intro a u qtime speed τ X hpath
  have ⟨hqtime, hspeed, hfactor⟩ := reciprocal_clock_factor hq hθ
  have hLive : ∀ᵐ z ∂μ.prod σ, ∀ i T, T ∈ beforeAbsorption (τ i z) →
      ∃ f > (0 : ℝ), ∃ b : ℝ, ∀ᶠ n in atTop,
        ∀ j ≤ ⌊(p i n z.1 : ℝ) * d (p i n z.1) * T⌋₊,
          f ≤ u i n z j ∧ u i n z j ≤ b := by
    filter_upwards [hpath] with z hz i T hT
    obtain ⟨hy, hcell, hJ⟩ := hz i
    have hX : IsCadlag (X i z) :=
      isCadlag_comp_monotone hcell (continuous_const.mul continuous_id)
        (fun _ _ hst => mul_le_mul_of_nonneg_left hst (zero_le : 0 ≤ qtime))
    obtain ⟨f, hf, _, hlow⟩ := eventually_live_lower_bound hy hqtime hT hJ
    obtain ⟨b, hupp⟩ := eventually_mesh_upper_bound hX hJ T
    refine ⟨f, hf, b, ?_⟩
    filter_upwards [hlow, hupp] with n hl hu j hj
    have ha' : 0 < (p i n z.1 : ℝ) * d (p i n z.1) :=
      mul_pos (Nat.cast_pos.mpr (hperim i n z.1)) (hpos i n z.1)
    have ha : 0 < a i n z.1 := Real.toNNReal_pos.mpr ha'
    have hidx : (j : ℝ≥0) / a i n z.1 ≤ T := by
      apply (div_le_iff₀ ha).mpr
      apply NNReal.coe_le_coe.mp
      rw [NNReal.coe_mul,
        show (a i n z.1 : ℝ) = (p i n z.1 : ℝ) * d (p i n z.1) from Real.coe_toNNReal _ ha'.le,
        mul_comm (T : ℝ)]
      exact (Nat.cast_le.mpr hj).trans (Nat.floor_le (mul_nonneg ha'.le T.2))
    have h1 := hl _ hidx
    have h2 := hu _ hidx
    rw [meshPath_index ha] at h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨φ, hφ, hclock⟩ :=
    exists_subseq_ordinary_random_reciprocalApprox hq hθ p hp hdiv m hm hlaw d hd τ hLive
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hpath, hclock] with z hz hcz i
  obtain ⟨hy, hcell, hJ⟩ := hz i
  have hsub := hJ.subseq hφ
  refine ⟨hsub, fun T hT => ?_⟩
  obtain ⟨ε, hε, hl, hln⟩ := eventually_live_lower_bound hy hqtime hT hsub
  refine tendstoUniformlyOn_accumulatedHeight hy hcell hqtime hspeed hT
    (fun n => meshPath (a i (φ n) z.1) (u i (φ n) z))
    (fun n => K4Clocks.isCadlag_natFloorPath (a i (φ n) z.1 : ℝ)
      (a i (φ n) z.1).2 (u i (φ n) z)) hsub hε hl hln _ ?_
  have HH := Metric.tendstoUniformlyOn_iff.mp (hcz i T hT)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε' hε'
  filter_upwards [HH ε' hε'] with n hn t ht
  let k := p i (φ n) z.1
  let v := m i k z.2
  have he := watchReciprocalError_eq_mesh q γ k (hpos i (φ n) z.1)
    (layerAlgorithm.perimLargest v) (layerWatchHeight v EdgePeelingAlgorithm.pickLargest) t
  change ordinaryClockError q γ k (d k) t v = _ at he
  rw [hfactor]
  exact he ▸ hn t ht

/-- The probability-one peeling approximation of a full restart seed
is valid at random diverging perimeters. It remains valid for every
coordinate of an independent family of such seeds. -/
theorem ae_seeded_ordinary_restart_family
    {I W V : Type*} [Countable I] [MeasurableSpace W] [MeasurableSpace V]
    {μ : Measure W} {σ : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure σ]
    (p : I → ℕ → W → ℕ)
    (hdiv : ∀ i, ∀ᵐ w ∂μ, Tendsto (fun n => p i n w) atTop atTop)
    (m : ℕ → V → BMap) (a : ℕ → ℝ≥0) (X : V → Path)
    (hraw : ∀ᵐ v ∂σ, ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
      J1Tendsto (fun n => meshPath (a (k n))
        (fun j => (layerAlgorithm.perimLargest (m (k n) v) j : ℝ) / k n)) (X v)) :
    ∀ᵐ z ∂μ.prod (Measure.infinitePi fun _ : I => σ), ∀ i,
      J1Tendsto (fun n => meshPath (a (p i n z.1))
        (fun j => (layerAlgorithm.perimLargest (m (p i n z.1) (z.2 i)) j : ℝ) / p i n z.1)) (X (z.2 i)) := by
  let ρ : Measure (I → V) := Measure.infinitePi fun _ : I => σ
  have h₁ : MeasurePreserving (Prod.fst : W × (I → V) → W) (μ.prod ρ) μ :=
    measurePreserving_fst
  apply ae_all_iff.mpr
  intro i
  have h₂ : MeasurePreserving (fun z : W × (I → V) => z.2 i) (μ.prod ρ) σ :=
    (measurePreserving_eval_infinitePi (fun _ : I => σ) i).comp measurePreserving_snd
  filter_upwards [h₁.quasiMeasurePreserving.ae (hdiv i), h₂.quasiMeasurePreserving.ae hraw] with z hz hr
  exact hr (fun n => p i n z.1) hz

end GrowthFragmentationMartingales.T68R
