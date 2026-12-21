/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.DiscreteAbsorption
public import GrowthFragmentationMartingales.Proofs.T68.PointedCylinderTail

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open K4InverseSampling
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68

/-- The pointed watch's one-power excursion bound controls the entire
tail on a coupling, for summably small entrance thresholds. -/
theorem ae_pointed_small_excursions {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (m : ℕ → Ω → PMap) (hm : ∀ n, Measurable (m n))
    (p : ℕ → ℕ) (hp : ∀ n, 0 < p n)
    (hlaw : ∀ n, μ.map (m n) = pointedBoltzmannLaw q (p n))
    (ε : ℕ → ℝ) (hs : Summable ε) :
    ∀ᵐ w ∂μ, ∀ δ > 0, ∀ᶠ n in atTop, ∀ i j : ℕ, i ≤ j →
      (A.perimPointed (m n w) i : ℝ) ≤ ε n * p n →
        (A.perimPointed (m n w) j : ℝ) / p n ≤ δ := by
  have hbase (d : ℝ) (hd : 0 < d) :
      ∀ᵐ w ∂μ, ∀ᶠ n in atTop, ∀ i j : ℕ, i ≤ j →
        (A.perimPointed (m n w) i : ℝ) ≤ ε n * p n →
        (A.perimPointed (m n w) j : ℝ) < d * p n := by
    let B (n : ℕ) : Set PMap := {u | ∃ i j, i ≤ j ∧
      (A.perimPointed u i : ℝ) ≤ ε n*p n ∧ d*p n ≤ (A.perimPointed u j : ℝ)}
    let E (n : ℕ) := (m n) ⁻¹' B n
    have H (n : ℕ) : μ (E n) ≤ ENNReal.ofReal (ε n / d) := by
      rw [← Measure.map_apply (hm n) (show MeasurableSet (B n) from trivial),hlaw n]
      have hp' : (0 : ℝ) < p n := by exact_mod_cast hp n
      have h := measure_pointed_lowThenHigh_le hq A hA (hp n)
        (z := ε n*p n) (mul_pos hd hp')
      simpa only [B,mul_div_mul_right _ _ hp'.ne'] using h
    have hsum : (∑' n, μ (E n)) ≠ ⊤ :=
      ne_of_lt ((ENNReal.tsum_le_tsum H).trans_lt
        (lt_top_iff_ne_top.mpr (hs.div_const d).tsum_ofReal_ne_top))
    filter_upwards [ae_eventually_notMem hsum] with w hw
    filter_upwards [hw] with n hn i j hij hi
    exact lt_of_not_ge (fun h => hn ⟨i,j,hij,hi,h⟩)
  have hrat (k : ℕ) := hbase (1 / ((k : ℝ)+1)) (by positivity)
  filter_upwards [ae_all_iff.mpr hrat] with w hw δ hδ
  obtain ⟨k,hk⟩ := exists_nat_ge (1/δ)
  have he : 1 / ((k : ℝ)+1) ≤ δ := by
    apply (div_le_iff₀ (by positivity)).mpr
    have H := (div_le_iff₀ hδ).mp hk
    nlinarith
  filter_upwards [hw k] with n hn i j hij hi
  have hp' : (0 : ℝ) < p n := by exact_mod_cast hp n
  exact ((div_lt_iff₀ hp').mpr (hn i j hij hi)).le.trans he

/-- On an pointed map coupling, positive lower bounds on live intervals
and peeling-time convergence give the discrete absorption condition after
subsequence extraction. Measurability is required only of the selected
post-absorption evaluations. -/
theorem exists_subseq_pointed_smallAfterEntrance {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (m : ℕ → Ω → PMap) (hm : ∀ n, Measurable (m n))
    (p : ℕ → ℕ) (hp : ∀ n, 0 < p n) 
    (hlaw : ∀ n, μ.map (m n) = pointedBoltzmannLaw q (p n))
    (a : ℕ → ℝ≥0) (ha : ∀ᶠ n in atTop, 0 < a n)
    (R : Ω → ℝ≥0) (τ : Ω → ℝ≥0∞) (x : Ω → Path) :
    let u n w j := (A.perimPointed (m n w) j : ℝ) / p n
    (∀ n, AEMeasurable (fun w => meshPath (a n) (u n w) (R w)) μ) →
    (∀ᵐ w ∂μ, τ w < (R w : ℝ≥0∞) ∧ (∀ t : ℝ≥0, τ w ≤ (t : ℝ≥0∞) → x w t = 0) ∧
      J1Tendsto (fun n => meshPath (a n) (u n w)) (x w) ∧ SmallBeforeAbsorption (τ w) (x w) ∧
      ∀ T ∈ beforeAbsorption (τ w), ∃ d > 0,
        ∀ᶠ n in atTop, ∀ t ≤ T, d ≤ meshPath (a n) (u n w) t) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ w ∂μ, SmallAfterEntrance (fun n => u (φ n) w) := by
  dsimp only
  intro hmeas hpath
  let u n w j := (A.perimPointed (m n w) j : ℝ) / p n
  have hEval : TendstoInMeasure μ (fun n w => meshPath (a n) (u n w) (R w)) atTop (fun _ => 0) := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => (hmeas n).aestronglyMeasurable) ?_
    filter_upwards [hpath] with w ⟨hR,hx,hJ,_,_⟩
    exact tendsto_eval_zero_of_postAbsorption hR hx hJ
  obtain ⟨φ,hφ,hent⟩ := exists_subseq_eventually_le_geometric hEval
  have htail := ae_pointed_small_excursions hq A hA
    (fun n => m (φ n)) (fun n => hm (φ n)) (fun n => p (φ n)) (fun n => hp (φ n))
    (fun n => hlaw (φ n)) (fun n => ((2 : ℝ)⁻¹)^n)
    (summable_geometric_of_lt_one (by positivity) (by norm_num))
  have ht : ∀ᵐ w ∂μ, ∀ δ > (0 : ℝ),
      ∀ᶠ n in atTop, ∀ j ≥ ⌊a (φ n)*R w⌋₊,
        (A.perimPointed (m (φ n) w) j : ℝ) / p (φ n) ≤ δ := by
    filter_upwards [hent,htail] with w hw hs δ hδ
    filter_upwards [hw,hs δ hδ] with n hn hs' j hj
    apply hs' _ j hj
    exact (div_le_iff₀ (by exact_mod_cast hp (φ n))).mp ((le_abs_self _).trans hn)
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
