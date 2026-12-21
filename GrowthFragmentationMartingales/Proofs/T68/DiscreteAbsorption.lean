/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.ClockCoupling
public import GrowthFragmentationMartingales.Proofs.T68.DiscreteTail
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open K4InverseSampling
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68

/-- An eventual discrete tail bound beyond a post-absorption grid time,
together with convergence on bounded intervals, gives the fixed entrance
threshold required for inverse sampling. -/
theorem smallAfterEntrance_of_mesh_tail {a : ℕ → ℝ≥0} {u : ℕ → ℕ → ℝ} {x : Path}
    {τ : ℝ≥0∞} (ha : ∀ᶠ n in atTop, 0 < a n)
    (hj : J1Tendsto (fun n => meshPath (a n) (u n)) x)
    (hsmall : SmallBeforeAbsorption τ x)
    (hlive : ∀ T ∈ beforeAbsorption τ, ∃ d > 0,
      ∀ᶠ n in atTop, ∀ t ≤ T, d ≤ meshPath (a n) (u n) t)
    (htail : ∀ δ > (0 : ℝ), ∃ R : ℝ≥0, τ < (R : ℝ≥0∞) ∧
      ∀ᶠ n in atTop, ∀ j ≥ ⌊a n * R⌋₊, |u n j| ≤ δ) :
    SmallAfterEntrance u := by
  intro δ hδ
  obtain ⟨S,hS,_,hs⟩ := hsmall (δ/2) (half_pos hδ)
  obtain ⟨z,hSz,hzτ⟩ := exists_between (show (S : ℝ≥0∞) < τ from hS)
  have hzTop : z ≠ ⊤ := ne_of_lt (hzτ.trans_le le_top)
  let T := z.toNNReal
  have hST : S < T := ENNReal.coe_lt_coe.mp (by simpa only [T, ENNReal.coe_toNNReal hzTop] using hSz)
  have hT : T ∈ beforeAbsorption τ := by
    change (T : ℝ≥0∞) < τ
    simpa only [T, ENNReal.coe_toNNReal hzTop] using hzτ
  obtain ⟨d,hd,hlo⟩ := hlive T hT
  obtain ⟨R,hR,ht⟩ := htail δ hδ
  obtain ⟨σ,hσ,hU⟩ := hj
  have hinv := K4Clocks.tendstoUniformly_orderIso_symm hσ
  rw [Metric.tendstoUniformly_iff] at hinv
  let e := min ((T : ℝ)-S) 1
  have he : 0 < e := lt_min (sub_pos.mpr (NNReal.coe_lt_coe.mpr hST)) zero_lt_one
  have hclose := hinv e he
  have hv := Metric.tendstoUniformlyOn_iff.mp (hU (R+1)) (δ/2) (half_pos hδ)
  refine ⟨d/2,half_pos hd,?_⟩
  filter_upwards [ha,hlo,ht,hclose,hv] with n han hnlow hnt hni hnv
  intro i j hij hi
  by_cases hj : ⌊a n * R⌋₊ ≤ j
  · exact hnt j hj
  · let t : ℝ≥0 := (j : ℝ≥0) / a n
    have hit : T < (i : ℝ≥0) / a n := by
      by_contra! h
      have H := hnlow _ h
      rw [meshPath_index han] at H
      linarith
    have hTt : T < t :=
      hit.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hij) han.le)
    have htR : t ≤ R := by
      apply (div_le_iff₀ han).mpr
      rw [mul_comm]
      exact (Nat.cast_le.mpr (le_of_not_ge hj)).trans (Nat.floor_le (show 0 ≤ a n * R by positivity))
    let s := (σ n).symm t
    have hd' : dist s t < e := by simpa [s,dist_comm] using hni t
    rw [NNReal.dist_eq, abs_lt] at hd'
    have hSs : S ≤ s := NNReal.coe_le_coe.mp (by
      have H := min_le_left ((T : ℝ)-S) (1 : ℝ)
      linarith [hd'.1,NNReal.coe_lt_coe.mpr hTt])
    have hsR : s ≤ R+1 := NNReal.coe_le_coe.mp (by
      have H := min_le_right ((T : ℝ)-S) (1 : ℝ)
      push_cast
      linarith [hd'.2,NNReal.coe_le_coe.mpr htR])
    have H := hnv s hsR
    change dist (x s) (meshPath (a n) (u n) (σ n s)) < δ/2 at H
    rw [show σ n s = t from (σ n).apply_symm_apply t,meshPath_index han,Real.dist_eq] at H
    calc
      |u n j| = |(x s - u n j) - x s| := by rw [sub_sub_cancel_left,abs_neg]
      _ ≤ |x s - u n j| + |x s| := abs_sub _ _
      _ ≤ δ := by linarith [hs s hSs]

/-- If a selected evaluation converges to zero in measure, a subsequence
enters the geometrically shrinking thresholds almost surely. -/
theorem exists_subseq_eventually_le_geometric {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} (h : TendstoInMeasure μ f atTop (fun _ => 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ w ∂μ,
      ∀ᶠ n in atTop, |f (φ n) w| ≤ (2⁻¹ : ℝ)^n := by
  let φ := ExistsSeqTendstoAe.seqTendstoAeSeq h
  let E (n : ℕ) := {w | (2⁻¹ : ℝ≥0∞)^n ≤ edist (f (φ n) w) 0}
  have hb (n : ℕ) : μ (E n) ≤ (2⁻¹ : ℝ≥0∞)^n :=
    ExistsSeqTendstoAe.seqTendstoAeSeq_spec h n (φ n) le_rfl
  have hsum : (∑' n, μ (E n)) ≠ ⊤ := by
    refine ne_of_lt ((ENNReal.tsum_le_tsum hb).trans_lt ?_)
    rw [ENNReal.tsum_geometric]
    norm_num
  refine ⟨φ,ExistsSeqTendstoAe.seqTendstoAeSeq_strictMono h,?_⟩
  filter_upwards [ae_eventually_notMem hsum] with w hw
  filter_upwards [hw] with n hn
  change ¬ (2⁻¹ : ℝ≥0∞)^n ≤ edist (f (φ n) w) 0 at hn
  rw [edist_dist,Real.dist_eq,sub_zero,← ENNReal.ofReal_ofNat,← ENNReal.ofReal_inv_of_pos
    (by norm_num : (0 : ℝ) < 2),← ENNReal.ofReal_pow (by positivity)] at hn
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (lt_of_not_ge hn) |>.le

/-- On a coupled ordinary sequence, the all-time excursion estimate upgrades
post-absorption evaluation convergence to an almost-sure discrete tail
along a subsequence. -/
theorem exists_subseq_largest_mesh_tail {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (m : ℕ → Ω → BMap) (hm : ∀ n, Measurable (m n))
    (p : ℕ → ℕ) (hp : ∀ n, 0 < p n) (hpInf : Tendsto p atTop atTop)
    (hlaw : ∀ n, μ.map (m n) = boltzmannLaw q (p n))
    (a : ℕ → ℝ≥0) (R : Ω → ℝ≥0)
    (heval : TendstoInMeasure μ (fun n w =>
      (A.perimLargest (m n w) ⌊a n * R w⌋₊ : ℝ) / p n) atTop (fun _ => 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ w ∂μ, ∀ δ > (0 : ℝ),
      ∀ᶠ n in atTop, ∀ j ≥ ⌊a (φ n) * R w⌋₊,
        (A.perimLargest (m (φ n) w) j : ℝ) / p (φ n) ≤ δ := by
  obtain ⟨φ,hφ,hent⟩ := exists_subseq_eventually_le_geometric heval
  have hpow : Summable (fun n : ℕ => (((2 : ℝ)⁻¹)^n) ^ (θ+3/2)) := by
    have H (n : ℕ) : (((2 : ℝ)⁻¹)^n) ^ (θ+3/2) = (((2 : ℝ)⁻¹) ^ (θ+3/2))^n := by
      rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (2 : ℝ)⁻¹), mul_comm (n : ℝ),
        Real.rpow_mul_natCast (by positivity : 0 ≤ (2 : ℝ)⁻¹)]
    simp_rw [H]
    apply summable_geometric_of_lt_one (by positivity)
    apply Real.rpow_lt_one (by positivity) (by norm_num)
    linarith [hq.2.2.2.1]
  have hstay := ae_boltzmann_largest_small_excursions hq A hA (fun n => m (φ n))
    (fun n => hm (φ n)) (fun n => p (φ n)) (fun n => hp (φ n)) (hpInf.comp hφ.tendsto_atTop)
    (fun n => hlaw (φ n)) (fun n => (2⁻¹ : ℝ)^n) (fun _ => by positivity) hpow
  refine ⟨φ,hφ,?_⟩
  filter_upwards [hent,hstay] with w hw hs δ hδ
  filter_upwards [hw,hs δ hδ] with n hn hs' j hj
  apply hs' _ j hj
  exact (div_le_iff₀ (by exact_mod_cast hp (φ n))).mp ((le_abs_self _).trans hn)

/-- A fixed time strictly after the lifetime of the limit path may be
evaluated on the approximating paths even when the lifetime is random. -/
theorem tendsto_eval_zero_of_postAbsorption {X : ℕ → Path} {x : Path} {τ : ℝ≥0∞}
    {R : ℝ≥0} (hR : τ < (R : ℝ≥0∞)) (hx : ∀ t : ℝ≥0, τ ≤ (t : ℝ≥0∞) → x t = 0)
    (hj : J1Tendsto X x) : Tendsto (fun n => X n R) atTop (𝓝 0) := by
  obtain ⟨z,hτz,hzR⟩ := exists_between hR
  have hzTop : z ≠ ⊤ := ne_of_lt (hzR.trans_le le_top)
  let S := z.toNNReal
  have hSR : S < R := ENNReal.coe_lt_coe.mp
    (by simpa only [S,ENNReal.coe_toNNReal hzTop] using hzR)
  have hτS : τ < (S : ℝ≥0∞) := by simpa only [S,ENNReal.coe_toNNReal hzTop] using hτz
  obtain ⟨σ,hσ,hU⟩ := hj
  have hinv := K4Clocks.tendstoUniformly_orderIso_symm hσ
  rw [Metric.tendstoUniformly_iff] at hinv
  let e := min ((R : ℝ)-S) 1
  have he : 0 < e := lt_min (sub_pos.mpr (NNReal.coe_lt_coe.mpr hSR)) zero_lt_one
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hinv e he,Metric.tendstoUniformlyOn_iff.mp (hU (R+1)) ε hε] with n hn hnu
  let s := (σ n).symm R
  have hd : dist s R < e := by simpa [s,dist_comm] using hn R
  rw [NNReal.dist_eq,abs_lt] at hd
  have hSs : S ≤ s := NNReal.coe_le_coe.mp (by
    have H := min_le_left ((R : ℝ)-S) (1 : ℝ)
    linarith [hd.1])
  have hsR : s ≤ R+1 := NNReal.coe_le_coe.mp (by
    have H := min_le_right ((R : ℝ)-S) (1 : ℝ)
    push_cast
    linarith [hd.2])
  have H := hnu s hsR
  change dist (x s) (X n (σ n s)) < ε at H
  rwa [hx s (hτS.le.trans (ENNReal.coe_le_coe.mpr hSs)), show σ n s = R from (σ n).apply_symm_apply R,
    dist_comm] at H

/-- On an ordinary map coupling, positive lower bounds on live intervals
and peeling-time convergence give the discrete absorption condition after
subsequence extraction. Measurability is required only of the selected
post-absorption evaluations. -/
theorem exists_subseq_largest_smallAfterEntrance {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (m : ℕ → Ω → BMap) (hm : ∀ n, Measurable (m n))
    (p : ℕ → ℕ) (hp : ∀ n, 0 < p n) (hpInf : Tendsto p atTop atTop)
    (hlaw : ∀ n, μ.map (m n) = boltzmannLaw q (p n))
    (a : ℕ → ℝ≥0) (ha : ∀ᶠ n in atTop, 0 < a n)
    (R : Ω → ℝ≥0) (τ : Ω → ℝ≥0∞) (x : Ω → Path) :
    let u n w j := (A.perimLargest (m n w) j : ℝ) / p n
    (∀ n, AEMeasurable (fun w => meshPath (a n) (u n w) (R w)) μ) →
    (∀ᵐ w ∂μ, τ w < (R w : ℝ≥0∞) ∧ (∀ t : ℝ≥0, τ w ≤ (t : ℝ≥0∞) → x w t = 0) ∧
      J1Tendsto (fun n => meshPath (a n) (u n w)) (x w) ∧ SmallBeforeAbsorption (τ w) (x w) ∧
      ∀ T ∈ beforeAbsorption (τ w), ∃ d > 0,
        ∀ᶠ n in atTop, ∀ t ≤ T, d ≤ meshPath (a n) (u n w) t) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ w ∂μ, SmallAfterEntrance (fun n => u (φ n) w) := by
  dsimp only
  intro hmeas hpath
  let u n w j := (A.perimLargest (m n w) j : ℝ) / p n
  have hEval : TendstoInMeasure μ (fun n w => meshPath (a n) (u n w) (R w)) atTop (fun _ => 0) := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => (hmeas n).aestronglyMeasurable) ?_
    filter_upwards [hpath] with w ⟨hR,hx,hJ,_,_⟩
    exact tendsto_eval_zero_of_postAbsorption hR hx hJ
  obtain ⟨φ,hφ,ht⟩ := exists_subseq_largest_mesh_tail hq A hA m hm p hp hpInf hlaw a R hEval
  refine ⟨φ,hφ,?_⟩
  filter_upwards [ht,hpath] with w htail ⟨hR,_,hJ,hsmall,hlive⟩
  refine smallAfterEntrance_of_mesh_tail (hφ.tendsto_atTop.eventually ha)
    (hJ.subseq hφ) hsmall ?_ (fun δ hδ => ⟨R w,hR,?_⟩)
  · intro T hT
    obtain ⟨d,hd,H⟩ := hlive T hT
    exact ⟨d,hd,hφ.tendsto_atTop.eventually H⟩
  · filter_upwards [htail δ hδ] with n hn j hj
    change |u (φ n) w j| ≤ δ
    rw [abs_of_nonneg (by dsimp only [u]; positivity)]
    exact hn j hj

end GrowthFragmentationMartingales.T68
