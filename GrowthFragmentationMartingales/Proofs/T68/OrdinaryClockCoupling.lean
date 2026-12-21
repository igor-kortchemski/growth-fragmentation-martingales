/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.OrdinaryReciprocalClock
public import GrowthFragmentationMartingales.Proofs.T68.ClockSubsequence
public import GrowthFragmentationMartingales.Proofs.T68.ClockCoupling

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open K4InverseSampling
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68

private theorem exists_small_reciprocal_nat {d : ℝ} (hd : 0 < d) :
    ∃ j : ℕ, 1 / ((j : ℝ)+1) ≤ d := by
  obtain ⟨j,hj⟩ := exists_nat_ge (1/d)
  exact ⟨j,(div_le_iff₀ (by positivity)).mpr (by
    have H := (div_le_iff₀ hd).mp hj
    nlinarith)⟩

/-- The probability estimate on deterministic bands gives a single
subsequence with almost-sure uniform reciprocal-clock approximation on
every compact live interval of an ordinary map coupling. -/
theorem exists_subseq_ordinary_reciprocalApprox
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (m : ℕ → Ω → BMap) (hm : ∀ n, AEMeasurable (m n) μ)
    (p : ℕ → ℕ) (hp : Tendsto p atTop atTop)
    (hlaw : ∀ n, μ.map (m n) = boltzmannLaw q (p n))
    (d : ℕ → ℝ) (hd : Tendsto d atTop atTop) (τ : Ω → ℝ≥0∞)
    (hLive : ∀ᵐ w ∂μ, ∀ T ∈ beforeAbsorption (τ w), ∃ f > (0 : ℝ), ∃ b : ℝ,
      ∀ᶠ n in atTop, ∀ i ≤ ⌊(p n : ℝ)*d (p n)*T⌋₊,
        f ≤ (layerAlgorithm.perimLargest (m n w) i : ℝ) / p n ∧
          (layerAlgorithm.perimLargest (m n w) i : ℝ) / p n ≤ b) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ w ∂μ, ∀ T ∈ beforeAbsorption (τ w),
      TendstoUniformlyOn (fun n (t : ℝ≥0) =>
        ordinaryClockError q γ (p (φ n)) (d (p (φ n))) t (m (φ n) w))
        (fun _ => 0) atTop (Iic T) := by
  let I := ℕ × ℕ × ℚ × ℕ
  let floor (z : I) := 1 / ((z.1 : ℝ)+1)
  let cap (z : I) := (z.2.1 : ℝ)+1
  let horizon (z : I) := max 0 (z.2.2.1 : ℝ)
  let tol (z : I) := 1 / ((z.2.2.2 : ℝ)+1)
  let B (z : I) (ℓ : ℕ) := {u |
    (∀ i ≤ ⌊(ℓ : ℝ)*d ℓ*horizon z⌋₊, floor z ≤ (layerAlgorithm.perimLargest u i : ℝ) / ℓ ∧
      (layerAlgorithm.perimLargest u i : ℝ) / ℓ ≤ cap z) ∧
    ∃ t ∈ Icc (0:ℝ) (horizon z), tol z ≤ |ordinaryClockError q γ ℓ (d ℓ) t u|}
  let E (z : I) (n : ℕ) := (m n) ⁻¹' B z (p n)
  have hE (z : I) : Tendsto (fun n => μ (E z n)) atTop (𝓝 0) := by
    have H := tendsto_ordinary_reciprocalClock_on_band_of_scale hq hθ
      (show 0 < floor z by dsimp [floor]; positivity) (show 0 < cap z by dsimp [cap]; positivity)
      (show 0 ≤ horizon z from le_max_left _ _) d hd (show 0 < tol z by dsimp [tol]; positivity)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (H.comp hp)
      (fun _ => bot_le) (fun n => measure_preimage_le_of_map (hm n) (hlaw n) _)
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

/-- A coupled sequence converging in Skorokhod topology has a common
eventual upper bound on the sizes throughout any compact time interval. -/
theorem eventually_mesh_upper_bound {X : ℕ → Path} {x : Path} (hx : IsCadlag x)
    (hj : J1Tendsto X x) (T : ℝ≥0) : ∃ b : ℝ, ∀ᶠ n in atTop, ∀ t ≤ T, X n t ≤ b := by
  obtain ⟨b,hb⟩ := (isBounded_iff_bddBelow_bddAbove.mp
    (isBounded_image_of_isCadlag_of_isCompact hx (isCompact_Icc (a := 0) (b := T+1)))).2
  obtain ⟨σ,hσ,hU⟩ := hj
  have inv := K4Clocks.tendstoUniformly_orderIso_symm hσ
  rw [Metric.tendstoUniformly_iff] at inv
  refine ⟨b+1,?_⟩
  filter_upwards [inv 1 zero_lt_one,Metric.tendstoUniformlyOn_iff.mp (hU (T+1)) 1 zero_lt_one]
    with n hi hU'
  intro t ht
  let s := (σ n).symm t
  have he : dist s t < 1 := by simpa [s,dist_comm] using hi t
  rw [NNReal.dist_eq,abs_lt] at he
  have hs : s ≤ T+1 := NNReal.coe_le_coe.mp (by
    push_cast
    linarith [he.2,NNReal.coe_le_coe.mpr ht])
  have H := hU' s hs
  change dist (x s) (X n (σ n s)) < 1 at H
  rw [show σ n s = t from (σ n).apply_symm_apply t,Real.dist_eq,abs_lt] at H
  exact le_of_lt (by linarith [hb (mem_image_of_mem x ⟨zero_le,hs⟩),H.1])

/-- Positive lower and finite upper bounds on live portions of the
coupling supply the band estimates for the underlying discrete indices. -/
theorem ordinary_live_band_of_scaling
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (m : ℕ → Ω → BMap) (p : ℕ → ℕ) (d : ℕ → ℝ)
    (hp : ∀ n, 0 < p n) (hd : ∀ n, 0 < d (p n))
    {θ : ℝ} {qtime : ℝ≥0} (hqtime : 0 < qtime)
    (y : Ω → Path) (ζ : Ω → ℝ≥0∞) :
    let τ w := lampertiTotal (-θ) (y w) (ζ w) / (qtime : ℝ≥0∞)
    let X w t := cellProcess (-θ) 1 (y w) (ζ w) (qtime*t)
    let a n := Real.toNNReal ((p n : ℝ) * d (p n))
    let u n w i := (layerAlgorithm.perimLargest (m n w) i : ℝ) / p n
    (∀ᵐ w ∂μ, IsCadlag (y w) ∧ IsCadlag (X w) ∧
      J1Tendsto (fun n => meshPath (a n) (u n w)) (X w)) →
    ∀ᵐ w ∂μ, ∀ T ∈ beforeAbsorption (τ w), ∃ f > (0 : ℝ), ∃ b : ℝ,
      ∀ᶠ n in atTop, ∀ i ≤ ⌊(p n : ℝ)*d (p n)*T⌋₊,
        f ≤ u n w i ∧ u n w i ≤ b := by
  dsimp only
  intro hpath
  filter_upwards [hpath] with w ⟨hy,hX,hJ⟩ T hT
  obtain ⟨f,hf,_,hl⟩ := eventually_live_lower_bound hy hqtime hT hJ
  obtain ⟨b,hu⟩ := eventually_mesh_upper_bound hX hJ T
  refine ⟨f,hf,b,?_⟩
  filter_upwards [hl,hu] with n hnlo hnhi i hi
  let a := Real.toNNReal ((p n : ℝ) * d (p n))
  have ha' : 0 < (p n : ℝ) * d (p n) := mul_pos (by exact_mod_cast hp n) (hd n)
  have ha : 0 < a := Real.toNNReal_pos.mpr ha'
  have hidx : (i : ℝ≥0) / a ≤ T := by
    apply (div_le_iff₀ ha).mpr
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_mul,show (a : ℝ) = (p n : ℝ) * d (p n) from Real.coe_toNNReal _ ha'.le,
      mul_comm (T : ℝ)]
    exact (by exact_mod_cast hi : (i : ℝ) ≤ (⌊(p n : ℝ)*d (p n)*T⌋₊ : ℕ)).trans
      (Nat.floor_le (mul_nonneg ha'.le T.2))
  have h1 := hnlo _ hidx
  have h2 := hnhi _ hidx
  rw [meshPath_index ha] at h1 h2
  exact ⟨h1,h2⟩

end GrowthFragmentationMartingales.T68
