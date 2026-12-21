/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.TaggedFullMesh
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

public section

open Filter MeasureTheory Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open PlanarMapsGrowthFragmentations.K4InverseSampling
open scoped ENNReal NNReal Topology Classical GrowthFragmentationMartingales.InfBoltzmann

namespace GrowthFragmentationMartingales.T68W

open T68

/-- A fresh seed sampled at a perimeter chosen by an independent history
inherits every vanishing bad-event bound for the deterministic kernels. -/
theorem tendsto_measure_random_restart_bad
    {W V A : Type*} [MeasurableSpace W] [MeasurableSpace V] [MeasurableSpace A]
    {μ : Measure W} [IsFiniteMeasure μ] {σ : Measure V} [IsProbabilityMeasure σ]
    (p : ℕ → W → ℕ) (hp : ∀ n, Measurable (p n))
    (hdiv : ∀ᵐ w ∂μ, Tendsto (fun n => p n w) atTop atTop)
    (M : ℕ → V → A) (law : ℕ → Measure A)
    (hM : ∀ l > 0, MeasurePreserving (M l) σ (law l))
    (B : ℕ → Set A) (hB : Tendsto (fun l => law l (B l)) atTop (𝓝 0)) :
    Tendsto (fun n => (μ.prod σ) {w : W × V | M (p n w.1) w.2 ∈ B (p n w.1)}) atTop (𝓝 0) := by
  let S (l : ℕ) := toMeasurable σ (M l ⁻¹' B l)
  have hS (l : ℕ) : MeasurableSet (S l) := measurableSet_toMeasurable _ _
  have f (n : ℕ) : MeasurableSet {w : W × V | w.2 ∈ S (p n w.1)} := by
    have H (l : ℕ) : MeasurableSet ((p n ⁻¹' {l}).prod (S l)) :=
      ((hp n) (measurableSet_singleton l)).prod (hS l)
    convert MeasurableSet.iUnion H using 1
    ext w
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, h, hs⟩ => h.symm ▸ hs⟩
  have hL : Tendsto (fun n => ∫⁻ w, σ (S (p n w)) ∂μ) atTop (𝓝 0) := by
    have H := tendsto_lintegral_of_dominated_convergence (μ := μ)
      (F := fun n w => σ (S (p n w))) (f := fun _ => 0) (fun _ => 1)
      (fun n => (measurable_of_countable (fun l => σ (S l))).comp (hp n))
      (fun _ => Eventually.of_forall fun _ => prob_le_one)
      (by simp) ?_
    · simpa only [lintegral_zero] using H
    · filter_upwards [hdiv] with w hw
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hB.comp hw)
        (Eventually.of_forall fun _ => bot_le) ?_
      filter_upwards [hw.eventually_gt_atTop 0] with n hn
      simp only [S, measure_toMeasurable]
      exact measure_preimage_le_of_map (hM _ hn).measurable.aemeasurable (hM _ hn).map_eq _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL
    (fun _ => bot_le) (fun n => ?_)
  refine (measure_mono (fun w hw => subset_toMeasurable σ _ hw :
    {w : W × V | M (p n w.1) w.2 ∈ B (p n w.1)} ⊆ {w | w.2 ∈ S (p n w.1)})).trans_eq ?_
  exact Measure.prod_apply (f n)

private theorem exists_small_reciprocal_nat {d : ℝ} (hd : 0 < d) :
    ∃ j : ℕ, 1 / ((j : ℝ)+1) ≤ d := by
  obtain ⟨j,hj⟩ := exists_nat_ge (1/d)
  exact ⟨j,(div_le_iff₀ (by positivity)).mpr (by
    have H := (div_le_iff₀ hd).mp hj
    nlinarith)⟩

/-- A fresh seed at a history-selected perimeter admits one subsequence on
which reciprocal-clock errors vanish on all compact live intervals. -/
theorem exists_subseq_random_restart_reciprocalApprox
    {W V A : Type*} [MeasurableSpace W] [MeasurableSpace V] [MeasurableSpace A]
    {μ : Measure W} [IsFiniteMeasure μ] {σ : Measure V} [IsProbabilityMeasure σ]
    (law : ℕ → Measure A) (M : ℕ → V → A)
    (hM : ∀ l > 0, MeasurePreserving (M l) σ (law l))
    (p : ℕ → W → ℕ) (hp : ∀ n, Measurable (p n))
    (hdiv : ∀ᵐ w ∂μ, Tendsto (fun n => p n w) atTop atTop)
    (d : ℕ → ℝ) (τ : W × V → ℝ≥0∞)
    (P : A → ℕ → ℕ) (Err : ℕ → ℝ → ℝ → A → ℝ)
    (hErr : ∀ {f b T ε : ℝ}, 0 < f → 0 < b → 0 ≤ T → 0 < ε →
      Tendsto (fun ℓ => law ℓ {u |
        (∀ i ≤ ⌊(ℓ : ℝ)*d ℓ*T⌋₊, f ≤ (P u i : ℝ) / ℓ ∧ (P u i : ℝ) / ℓ ≤ b) ∧
        ∃ t ∈ Icc (0:ℝ) T, ε ≤ |Err ℓ (d ℓ) t u|}) atTop (𝓝 0))
    (hLive : ∀ᵐ w ∂(μ.prod σ), ∀ T ∈ beforeAbsorption (τ w), ∃ f > (0 : ℝ), ∃ b : ℝ,
      ∀ᶠ n in atTop, ∀ i ≤ ⌊(p n w.1 : ℝ)*d (p n w.1)*T⌋₊,
        f ≤ (P (M (p n w.1) w.2) i : ℝ) / p n w.1 ∧
          (P (M (p n w.1) w.2) i : ℝ) / p n w.1 ≤ b) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ w ∂(μ.prod σ), ∀ T ∈ beforeAbsorption (τ w),
      TendstoUniformlyOn (fun n (t : ℝ≥0) =>
        Err (p (φ n) w.1) (d (p (φ n) w.1)) t (M (p (φ n) w.1) w.2))
        (fun _ => 0) atTop (Iic T) := by
  let I := ℕ × ℕ × ℚ × ℕ
  let floor (z : I) := 1 / ((z.1 : ℝ)+1)
  let cap (z : I) := (z.2.1 : ℝ)+1
  let horizon (z : I) := max 0 (z.2.2.1 : ℝ)
  let tol (z : I) := 1 / ((z.2.2.2 : ℝ)+1)
  let B (z : I) (ℓ : ℕ) := {u |
    (∀ i ≤ ⌊(ℓ : ℝ)*d ℓ*horizon z⌋₊, floor z ≤ (P u i : ℝ) / ℓ ∧
      (P u i : ℝ) / ℓ ≤ cap z) ∧
    ∃ t ∈ Icc (0:ℝ) (horizon z), tol z ≤ |Err ℓ (d ℓ) t u|}
  let E (z : I) (n : ℕ) := {w : W × V | M (p n w.1) w.2 ∈ B z (p n w.1)}
  have hE (z : I) : Tendsto (fun n => (μ.prod σ) (E z n)) atTop (𝓝 0) := by
    have H := hErr
      (show 0 < floor z by dsimp [floor]; positivity) (show 0 < cap z by dsimp [cap]; positivity)
      (show 0 ≤ horizon z from le_max_left _ _) (show 0 < tol z by dsimp [tol]; positivity)
    exact tendsto_measure_random_restart_bad p hp hdiv M law hM (B z) H
  obtain ⟨φ,hφ,hφ'⟩ := exists_subseq_ae_eventually_notMem E hE
  refine ⟨φ,hφ,?_⟩
  filter_upwards [hφ',hLive] with w hw hwLive T hT
  obtain ⟨v,hTv,hvτ⟩ := exists_between (show (T : ℝ≥0∞) < τ w from hT)
  have hvTop : v ≠ ⊤ := ne_of_lt (hvτ.trans_le le_top)
  have hv : T < v.toNNReal :=
    ENNReal.coe_lt_coe.mp (by simpa only [ENNReal.coe_toNNReal hvTop] using hTv)
  obtain ⟨Q,hTQ,hQv⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hv)
  have hQ : 0 ≤ (Q : ℝ) := T.2.trans hTQ.le
  let R := Real.toNNReal Q
  have hR : R ∈ beforeAbsorption (τ w) := by
    have H : R ≤ v.toNNReal := NNReal.coe_le_coe.mp (by simpa only [R,Real.coe_toNNReal _ hQ] using hQv.le)
    change (R : ℝ≥0∞) < τ w
    exact (ENNReal.coe_le_coe.mpr H).trans_lt (by rwa [ENNReal.coe_toNNReal hvTop])
  obtain ⟨f,hf,b,hBand⟩ := hwLive R hR
  obtain ⟨j,hj⟩ := exists_small_reciprocal_nat hf
  obtain ⟨l,hl⟩ := exists_nat_ge b
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨v',hv'⟩ := exists_small_reciprocal_nat hε
  let z : I := (j,l,Q,v')
  have hz : horizon z = R := by
    change max 0 (Q : ℝ) = ((Real.toNNReal (Q : ℝ) : ℝ≥0) : ℝ)
    rw [max_eq_right hQ,Real.coe_toNNReal _ hQ]
  filter_upwards [hw z,hφ.tendsto_atTop.eventually hBand] with n hn hb t ht
  rw [Real.dist_eq,zero_sub,abs_neg]
  refine ((lt_of_not_ge ?_) : _ < tol z).trans_le hv'
  intro hbad
  apply hn
  refine ⟨fun i hi => ?_,t,⟨t.2,?_⟩,hbad⟩
  · rw [hz] at hi
    have H := hb i hi
    exact ⟨hj.trans H.1,H.2.trans (hl.trans (by dsimp [cap,z]; linarith))⟩
  · exact (NNReal.coe_le_coe.mpr ht).trans (hTQ.le.trans (le_max_right _ _))

/-- Calibrate the full peeling mesh at history-selected restart perimeters.
The fresh seed keeps the peeling limit on the same product space. -/
theorem exists_subseq_random_restart_fullMesh
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {W V A : Type*} [MeasurableSpace W] [MeasurableSpace V] [MeasurableSpace A]
    {μ : Measure W} [IsFiniteMeasure μ] {σ : Measure V} [IsProbabilityMeasure σ]
    (law : ℕ → Measure A) (M : ℕ → V → A)
    (hM : ∀ l > 0, MeasurePreserving (M l) σ (law l))
    (p : ℕ → W → ℕ) (hp : ∀ n, Measurable (p n))
    (hdiv : ∀ᵐ w ∂μ, Tendsto (fun n => p n w) atTop atTop)
    (d : ℕ → ℝ) (hdpos : ∀ l > 0, 0 < d l)
    (P H : A → ℕ → ℕ)
    (hErr : ∀ {f b T ε : ℝ}, 0 < f → 0 < b → 0 ≤ T → 0 < ε →
      Tendsto (fun ℓ => law ℓ {u |
        (∀ i ≤ ⌊(ℓ : ℝ)*d ℓ*T⌋₊, f ≤ (P u i : ℝ) / ℓ ∧ (P u i : ℝ) / ℓ ≤ b) ∧
        ∃ t ∈ Icc (0:ℝ) T, ε ≤ |watchReciprocalError q γ ℓ (d ℓ) t (P u) (H u)|}) atTop (𝓝 0))
    (y : W × V → Path) (ζ : W × V → ℝ≥0∞) :
    let a n (w : W × V) := Real.toNNReal ((p n w.1 : ℝ) * d (p n w.1))
    let u n (w : W × V) i := (P (M (p n w.1) w.2) i : ℝ) / p n w.1

    let qtime := (cq c θ).toNNReal
    let speed := (2 * cq c θ / aq q γ).toNNReal
    let τ w := lampertiTotal (-θ) (y w) (ζ w) / (qtime : ℝ≥0∞)
    let X w t := cellProcess (-θ) 1 (y w) (ζ w) (qtime*t)
    (∀ᵐ w ∂(μ.prod σ), IsCadlag (y w) ∧ IsCadlag (cellProcess (-θ) 1 (y w) (ζ w)) ∧
      J1Tendsto (fun n => meshPath (a n w) (u n w)) (X w)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ w ∂(μ.prod σ),
      J1Tendsto (fun n => meshPath (a (φ n) w) (u (φ n) w)) (X w) ∧
      ∀ T ∈ beforeAbsorption (τ w), TendstoUniformlyOn
        (fun n => meshPath (a (φ n) w) (fun j =>
          (H (M (p (φ n) w.1) w.2) j : ℝ≥0) / (d (p (φ n) w.1)).toNNReal))
        (calibratedHeight θ (y w) qtime speed) atTop (Iic T) := by
  dsimp only
  intro hpath
  let a n (w : W × V) := Real.toNNReal ((p n w.1 : ℝ) * d (p n w.1))
  let u n (w : W × V) i := (P (M (p n w.1) w.2) i : ℝ) / p n w.1
  let qtime := (cq c θ).toNNReal
  let speed := (2 * cq c θ / aq q γ).toNNReal
  let τ w := lampertiTotal (-θ) (y w) (ζ w) / (qtime : ℝ≥0∞)
  obtain ⟨hqtime,hspeed,hfactor⟩ := reciprocal_clock_factor hq hθ
  have hpw := (Measure.quasiMeasurePreserving_fst (ν := σ)).ae hdiv
  have hlive : ∀ᵐ w ∂(μ.prod σ), ∀ T ∈ beforeAbsorption (τ w), ∃ f > (0 : ℝ), ∃ b : ℝ,
      ∀ᶠ n in atTop, ∀ i ≤ ⌊(p n w.1 : ℝ)*d (p n w.1)*T⌋₊,
        f ≤ u n w i ∧ u n w i ≤ b := by
    filter_upwards [hpath, hpw] with w ⟨hy,hcell,hJ⟩ hper T hT
    have hX := isCadlag_comp_monotone hcell (continuous_const.mul continuous_id)
      (fun s t hst => mul_le_mul_of_nonneg_left hst (zero_le : 0 ≤ qtime))
    obtain ⟨f,hf,_,hl⟩ := eventually_live_lower_bound hy hqtime hT hJ
    obtain ⟨b,hu⟩ := eventually_mesh_upper_bound hX hJ T
    refine ⟨f,hf,b,?_⟩
    filter_upwards [hl,hu,hper.eventually_gt_atTop 0] with n hnlo hnhi hn i hi
    have ha' : 0 < (p n w.1 : ℝ) * d (p n w.1) := mul_pos (by exact_mod_cast hn) (hdpos _ hn)
    have ha : 0 < a n w := Real.toNNReal_pos.mpr ha'
    have hidx : (i : ℝ≥0) / a n w ≤ T := by
      apply (div_le_iff₀ ha).mpr
      apply NNReal.coe_le_coe.mp
      rw [NNReal.coe_mul,show (a n w : ℝ) = (p n w.1 : ℝ) * d (p n w.1) from Real.coe_toNNReal _ ha'.le,
        mul_comm (T : ℝ)]
      exact (by exact_mod_cast hi : (i : ℝ) ≤ (⌊(p n w.1 : ℝ)*d (p n w.1)*T⌋₊ : ℕ)).trans
        (Nat.floor_le (mul_nonneg ha'.le T.2))
    have h1 := hnlo _ hidx
    have h2 := hnhi _ hidx
    rw [meshPath_index ha] at h1 h2
    exact ⟨h1,h2⟩
  obtain ⟨φ,hφ,hclock⟩ := exists_subseq_random_restart_reciprocalApprox law M hM p hp hdiv d τ P
    (fun ℓ d t u => watchReciprocalError q γ ℓ d t (P u) (H u)) (fun hf hb hT hε => hErr hf hb hT hε) hlive
  refine ⟨φ,hφ,?_⟩
  filter_upwards [hpath,hclock,hpw] with w ⟨hy,hcell,hJ⟩ hc hper
  have hsub := hJ.subseq hφ
  refine ⟨hsub,fun T hT => ?_⟩
  obtain ⟨ε,hε,hl,hln⟩ := eventually_live_lower_bound hy hqtime hT hsub
  refine tendstoUniformlyOn_accumulatedHeight hy hcell hqtime hspeed hT
    (fun n => meshPath (a (φ n) w) (u (φ n) w))
    (fun n => K4Clocks.isCadlag_natFloorPath (a (φ n) w : ℝ) (a (φ n) w).2 (u (φ n) w))
    hsub hε hl hln _ ?_
  have HH := Metric.tendstoUniformlyOn_iff.mp (hc T hT)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [HH ε hε,(hper.comp hφ.tendsto_atTop).eventually_gt_atTop 0] with n hn hpos t ht
  have he := watchReciprocalError_eq_mesh q γ (p (φ n) w.1) (hdpos (p (φ n) w.1) hpos)
    (P (M (p (φ n) w.1) w.2)) (H (M (p (φ n) w.1) w.2)) t
  have HH := hn t ht
  dsimp only at he
  rw [he] at HH
  rw [hfactor]
  exact HH

/-- The infinite full-mesh clock converges jointly with the peeling
path along a subsequence of history-selected restart perimeters. -/
theorem exists_subseq_infinite_random_restart_fullMesh
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    (U : ℕ → Measure BMap) (hU : ∀ l ≥ 1, IsInfiniteBoltzmann q l (U l))
    {W V : Type*} [MeasurableSpace W] [MeasurableSpace V]
    {μ : Measure W} [IsFiniteMeasure μ] {σ : Measure V} [IsProbabilityMeasure σ]
    (M : ℕ → V → BMap)
    (hM : ∀ l > 0, MeasurePreserving (M l) σ (U l))
    (p : ℕ → W → ℕ) (hp : ∀ n, Measurable (p n))
    (hdiv : ∀ᵐ w ∂μ, Tendsto (fun n => p n w) atTop atTop)
    (y : W × V → Path) (ζ : W × V → ℝ≥0∞) :
    let d (l : ℕ) := (l : ℝ) ^ (θ-1)
    let P : BMap → ℕ → ℕ := (fun u => layerAlgorithm.perimInf u)
    let H : BMap → ℕ → ℕ := (fun u => layerWatchHeight u (EdgePeelingAlgorithm.pickInfinite u.toRootedMap))
    let a n (w : W × V) := Real.toNNReal ((p n w.1 : ℝ) * d (p n w.1))
    let u n (w : W × V) i := (P (M (p n w.1) w.2) i : ℝ) / p n w.1

    let qtime := (cq c θ).toNNReal
    let speed := (2 * cq c θ / aq q γ).toNNReal
    let τ w := lampertiTotal (-θ) (y w) (ζ w) / (qtime : ℝ≥0∞)
    let X w t := cellProcess (-θ) 1 (y w) (ζ w) (qtime*t)
    (∀ᵐ w ∂(μ.prod σ), IsCadlag (y w) ∧ IsCadlag (cellProcess (-θ) 1 (y w) (ζ w)) ∧
      J1Tendsto (fun n => meshPath (a n w) (u n w)) (X w)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ w ∂(μ.prod σ),
      J1Tendsto (fun n => meshPath (a (φ n) w) (u (φ n) w)) (X w) ∧
      ∀ T ∈ beforeAbsorption (τ w), TendstoUniformlyOn
        (fun n => meshPath (a (φ n) w) (fun j =>
          (H (M (p (φ n) w.1) w.2) j : ℝ≥0) / (d (p (φ n) w.1)).toNNReal))
        (calibratedHeight θ (y w) qtime speed) atTop (Iic T) := by
  dsimp only
  let d (l : ℕ) := (l : ℝ) ^ (θ-1)
  have hd : Tendsto d atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < θ-1)).comp tendsto_natCast_atTop_atTop
  have hdpos (l : ℕ) (hl : 0 < l) : 0 < d l := Real.rpow_pos_of_pos (by exact_mod_cast hl) _
  apply exists_subseq_random_restart_fullMesh hq hθ U M hM p hp hdiv d hdpos
    (fun u => layerAlgorithm.perimInf u)
    (fun u => layerWatchHeight u (EdgePeelingAlgorithm.pickInfinite u.toRootedMap)) _ y ζ
  intro f b T ε hf hb hT hε
  exact tendsto_infinite_reciprocalClock_on_band hq hθ U hU hf hb hT d hd hε

/-- The pointed full-mesh clock converges jointly with the peeling
path along a subsequence of history-selected restart perimeters. -/
theorem exists_subseq_pointed_random_restart_fullMesh
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {W V : Type*} [MeasurableSpace W] [MeasurableSpace V]
    {μ : Measure W} [IsFiniteMeasure μ] {σ : Measure V} [IsProbabilityMeasure σ]
    (M : ℕ → V → PMap)
    (hM : ∀ l > 0, MeasurePreserving (M l) σ ((pointedBoltzmannLaw q) l))
    (p : ℕ → W → ℕ) (hp : ∀ n, Measurable (p n))
    (hdiv : ∀ᵐ w ∂μ, Tendsto (fun n => p n w) atTop atTop)
    (y : W × V → Path) (ζ : W × V → ℝ≥0∞) :
    let d (l : ℕ) := (l : ℝ) ^ (θ-1)
    let P : PMap → ℕ → ℕ := (fun u => layerAlgorithm.perimPointed u)
    let H : PMap → ℕ → ℕ := (fun u => layerWatchHeight u.map (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt))
    let a n (w : W × V) := Real.toNNReal ((p n w.1 : ℝ) * d (p n w.1))
    let u n (w : W × V) i := (P (M (p n w.1) w.2) i : ℝ) / p n w.1

    let qtime := (cq c θ).toNNReal
    let speed := (2 * cq c θ / aq q γ).toNNReal
    let τ w := lampertiTotal (-θ) (y w) (ζ w) / (qtime : ℝ≥0∞)
    let X w t := cellProcess (-θ) 1 (y w) (ζ w) (qtime*t)
    (∀ᵐ w ∂(μ.prod σ), IsCadlag (y w) ∧ IsCadlag (cellProcess (-θ) 1 (y w) (ζ w)) ∧
      J1Tendsto (fun n => meshPath (a n w) (u n w)) (X w)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ w ∂(μ.prod σ),
      J1Tendsto (fun n => meshPath (a (φ n) w) (u (φ n) w)) (X w) ∧
      ∀ T ∈ beforeAbsorption (τ w), TendstoUniformlyOn
        (fun n => meshPath (a (φ n) w) (fun j =>
          (H (M (p (φ n) w.1) w.2) j : ℝ≥0) / (d (p (φ n) w.1)).toNNReal))
        (calibratedHeight θ (y w) qtime speed) atTop (Iic T) := by
  dsimp only
  let d (l : ℕ) := (l : ℝ) ^ (θ-1)
  have hd : Tendsto d atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < θ-1)).comp tendsto_natCast_atTop_atTop
  have hdpos (l : ℕ) (hl : 0 < l) : 0 < d l := Real.rpow_pos_of_pos (by exact_mod_cast hl) _
  apply exists_subseq_random_restart_fullMesh hq hθ (pointedBoltzmannLaw q) M hM p hp hdiv d hdpos
    (fun u => layerAlgorithm.perimPointed u)
    (fun u => layerWatchHeight u.map (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt)) _ y ζ
  intro f b T ε hf hb hT hε
  exact tendsto_pointed_reciprocalClock_on_band hq hθ hf hb hT d hd hε

end GrowthFragmentationMartingales.T68W
