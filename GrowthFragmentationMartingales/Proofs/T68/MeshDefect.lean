/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.LayerWatchMesh
public import GrowthFragmentationMartingales.Proofs.T68.PointedMeshTurn
public import GrowthFragmentationMartingales.Proofs.T68.InfiniteMeshTurn
public import GrowthFragmentationMartingales.Proofs.T68.AccumulatedClock

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68

theorem layerTurnDuration_le_twice_distHalfPerim_add_one {m : BMap} (hm : HasFiniteApproximants m)
    (pick : List (List m.Dart) → Option (List m.Dart)) (hpick : ∀ l c, pick l = some c → c ∈ l)
    (r : ℕ) :
    let k := layerWatchStart m pick r
    layerTurnDuration m pick r k ≤ 2 * layerAlgorithm.distHalfPerim m pick k + 1 := by
  let k := layerWatchStart m pick r
  let A := layerAlgorithm
  change layerTurnDuration m pick r k ≤ 2 * A.distHalfPerim m pick k + 1
  rcases hs : A.distSeq m pick k with ⟨n,_ | c⟩
  · change layerAlgorithm.distSeq m pick k = (n,none) at hs
    have hn : watchedRemaining m pick r (k+0) = 0 := by simp [watchedRemaining,hs]
    rw [layerTurnDuration_eq hn (by simp)]
    exact Nat.zero_le _
  · have H := (layerWatchStart_spec hm pick
      hpick r).1 c (congrArg Prod.snd hs)
    obtain ⟨t,ht,hz,hpos,_⟩ := exists_turn_completion_le_length hm
      pick hpick (congrArg Prod.snd hs) H
    rw [layerTurnDuration_eq hz hpos]
    have hP : A.distHalfPerim m pick k = c.length / 2 := by
      unfold EdgePeelingAlgorithm.distHalfPerim
      rw [hs]
      rfl
    omega

/-- The probability bound for an average of bounded errors also holds
for outer measures, using measurable envelopes of the per-turn failures. -/
theorem measure_average_turn_error_outer {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) (error : ℕ → Ω → ℝ≥0∞)
    {M δ ρ ε : ℝ≥0∞}
    (hM : ∀ᵐ w ∂μ, ∀ i < N, error i w ≤ M)
    (hρ : ∀ i < N, μ {w | δ < error i w} ≤ ρ)
    (hε : ε ≠ 0) (hε' : ε ≠ ⊤) :
    μ {w | ε ≤ (∑ i ∈ Finset.range N, error i w) / (N : ℝ≥0∞)} ≤ (δ + M * ρ) / ε := by
  let G (i : ℕ) := toMeasurable μ {w | δ < error i w}
  let upper (i : ℕ) (w : Ω) : ℝ≥0∞ := if w ∈ G i then M else min M δ
  have hm (i : ℕ) : Measurable (upper i) :=
    Measurable.ite (measurableSet_toMeasurable _ _) measurable_const measurable_const
  have hb (i : ℕ) (w : Ω) : upper i w ≤ M := by
    by_cases hw : w ∈ G i <;> simp [upper,hw]
  have hbad (i : ℕ) (hi : i < N) : μ {w | δ < upper i w} ≤ ρ := by
    refine (measure_mono (t := G i) ?_).trans ?_
    · intro w hw
      by_contra hn
      exact (not_lt_of_ge (min_le_right M δ)) (by simpa only [mem_ofPred_eq,upper,ite_eq_right hn] using hw)
    · rw [measure_toMeasurable]
      exact hρ i hi
  refine (measure_mono_ae ?_).trans
    (measure_average_turn_error hN upper hm (fun i _ w => hb i w) hbad hε hε')
  filter_upwards [hM] with w hw he
  refine he.trans (ENNReal.div_le_div_right (Finset.sum_le_sum (fun i hi => ?_)) _)
  have hM' := hw i (Finset.mem_range.mp hi)
  by_cases hg : w ∈ G i
  · simpa only [upper,ite_eq_left hg] using hM'
  · have hd : error i w ≤ δ :=
      le_of_not_gt (fun he' => hg (subset_toMeasurable μ _ he'))
    simpa only [upper,ite_eq_right hg] using le_min hM' hd

/-- Errors whose tails are uniformly small at every positive threshold
have vanishing average along any deterministic layer budget. -/
theorem tendsto_average_turn_error_outer {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) (hprob : ∀ᶠ p in atTop, IsProbabilityMeasure (μ p))
    (N : ℕ → ℕ) (error : ℕ → ℕ → Ω → ℝ≥0∞) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hbounded : ∀ᶠ p in atTop, ∀ᵐ w ∂μ p, ∀ i < N p, error p i w ≤ M)
    (hsmall : ∀ δ ρ : ℝ≥0∞, 0 < δ → 0 < ρ →
      ∀ᶠ p in atTop, ∀ i < N p, μ p {w | δ < error p i w} ≤ ρ)
    {ε : ℝ≥0∞} (hε : 0 < ε) (hε' : ε ≠ ⊤) :
    Tendsto (fun p => μ p {w | ∃ n ≤ N p,
      ε ≤ (∑ i ∈ Finset.range n, error p i w) / (N p : ℝ≥0∞)}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro τ hτ
  by_cases ht : τ = ⊤
  · exact Eventually.of_forall (fun p => ht ▸ le_top)
  let δ := ε * τ / 2
  let ρ := δ / (M + 1)
  have hδ : 0 < δ := ENNReal.div_pos (ENNReal.mul_pos hε.ne' hτ.ne').ne' (by norm_num)
  have hρ : 0 < ρ := ENNReal.div_pos hδ.ne' (ENNReal.add_ne_top.mpr ⟨hM,ENNReal.one_ne_top⟩)
  filter_upwards [hprob,hbounded,hsmall δ ρ hδ hρ] with p hp hb hs
  let : IsProbabilityMeasure (μ p) := hp
  by_cases hN : N p = 0
  · have he : {w | ∃ n ≤ N p, ε ≤ (∑ i ∈ Finset.range n, error p i w) / (N p : ℝ≥0∞)} = ∅ := by
      ext w
      simp [hN,hε.not_ge]
    simp [he]
  refine (measure_mono ?_).trans
    ((measure_average_turn_error_outer (Nat.pos_of_ne_zero hN) (error p) hb hs hε.ne' hε').trans ?_)
  · rintro w ⟨n,hn,he⟩
    exact he.trans (ENNReal.div_le_div_right (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hn) (fun _ _ _ => bot_le)) _)
  · have hMρ : M * ρ ≤ δ := calc
      _ ≤ (M+1) * ρ := mul_le_mul_left (le_add_of_nonneg_right bot_le) _
      _ = δ := ENNReal.mul_div_cancel (by simp) (ENNReal.add_ne_top.mpr ⟨hM,ENNReal.one_ne_top⟩)
    calc
      _ ≤ (δ + δ) / ε := ENNReal.div_le_div_right (add_le_add_right hMρ _) _
      _ = τ := by
        dsimp only [δ]
        rw [← two_mul, mul_comm 2, ENNReal.div_mul_cancel (by norm_num)
          (by norm_num), mul_comm ε, ENNReal.mul_div_cancel_right hε.ne' hε']

/-- The bounded defect includes both the normalized turn-length error
and a unit charge for leaving the relative perimeter window. -/
@[expose] noncomputable def watchMeshDefect (q : ℕ → NNReal) (γ a η : ℝ) (ℓ r : ℕ)
    (u : BMap) (pick : List (List u.Dart) → Option (List u.Dart)) : ℝ≥0∞ :=
  let k := layerWatchStart u pick r
  let p := layerAlgorithm.distHalfPerim u pick k
  let n := layerTurnDuration u pick r k
  if a * ℓ ≤ p then
    max (edist ((n : ℝ) / p) (2 / aq q γ))
      (if ∃ i ≤ n, η < |(layerAlgorithm.distHalfPerim u pick (k+i) : ℝ) / p - 1| then 1 else 0)
  else 0

private theorem watchMeshDefect_le {q : ℕ → NNReal} {γ a η : ℝ} {ℓ r : ℕ}
    (u : BMap) (hu : HasFiniteApproximants u)
    (pick : List (List u.Dart) → Option (List u.Dart)) (hpick : ∀ l c, pick l = some c → c ∈ l) :
    watchMeshDefect q γ a η ℓ r u pick ≤ ENNReal.ofReal (3 + |2 / aq q γ|) := by
  let k := layerWatchStart u pick r
  let p := layerAlgorithm.distHalfPerim u pick k
  let n := layerTurnDuration u pick r k
  have hn : n ≤ 2*p+1 := layerTurnDuration_le_twice_distHalfPerim_add_one hu pick hpick r
  have hd : (n : ℝ) / p ≤ 3 := by
    by_cases hp : p = 0
    · simp [hp]
    · apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hp)).mpr
      exact_mod_cast (show n ≤ 3*p by omega)
  dsimp only [watchMeshDefect]
  split
  · apply max_le
    · rw [edist_dist,Real.dist_eq]
      apply ENNReal.ofReal_le_ofReal
      change |(n : ℝ) / p - 2 / aq q γ| ≤ _
      have hnon : 0 ≤ (n : ℝ) / p := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      exact (abs_sub _ _).trans (add_le_add_left ((abs_of_nonneg hnon).trans_le hd) _)
    · split
      · rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith [abs_nonneg (2 / aq q γ)])
      · exact bot_le
  · exact bot_le

private theorem watchMeshDefect_event_subset {q : ℕ → NNReal} {γ a η : ℝ} {ℓ r K : ℕ}
    {δ : ℝ≥0∞} (hδ : 0 < δ) (hK : (K : ℝ) ≤ a*ℓ) (u : BMap)
    (pick : List (List u.Dart) → Option (List u.Dart)) :
    let k := layerWatchStart u pick r
    let p := layerAlgorithm.distHalfPerim u pick k
    let n := layerTurnDuration u pick r k
    δ < watchMeshDefect q γ a η ℓ r u pick →
      K ≤ p ∧ (δ ≤ edist ((n : ℝ) / p) (2 / aq q γ) ∨
        ∃ i ≤ n, η < |(layerAlgorithm.distHalfPerim u pick (k+i) : ℝ) / p - 1|) := by
  dsimp only
  dsimp only [watchMeshDefect]
  split
  · rename_i h
    intro he
    refine ⟨by exact_mod_cast hK.trans h, ?_⟩
    rw [lt_max_iff] at he
    rcases he with hlen | hw
    · exact Or.inl hlen.le
    · right
      split at hw
      · assumption
      · exact (not_lt_of_ge hδ.le hw).elim
  · exact (fun h => (not_lt_of_ge hδ.le h).elim)

/-- Uniform accumulation bound for the actual pointed turns above a
macroscopic perimeter floor. -/
theorem tendsto_average_pointed_mesh_defect
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {a η : ℝ} (ha : 0 < a) (hη : 0 < η) (N : ℕ → ℕ)
    {ε : ℝ≥0∞} (hε : 0 < ε) (hε' : ε ≠ ⊤) :
    Tendsto (fun ℓ => pointedBoltzmannLaw q ℓ {u | ∃ n ≤ N ℓ,
      ε ≤ (∑ i ∈ Finset.range n, watchMeshDefect q γ a η ℓ i u.map
        (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt)) / (N ℓ : ℝ≥0∞)}) atTop (𝓝 0) := by
  apply tendsto_average_turn_error_outer _ _ _ _ (M := ENNReal.ofReal (3 + |2 / aq q γ|))
    ENNReal.ofReal_ne_top _ _ hε hε'
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with ℓ hℓ
    exact N12.pointedBoltzmannLaw_prob q hℓ (partWpt_pos hq hℓ) (partWpt_ne_top hq hℓ).lt_top
  · exact Eventually.of_forall fun ℓ => by
      filter_upwards [ae_pointedBoltzmann_finiteDart q ℓ] with u hu
      let : Finite u.map.Dart := hu
      exact fun _ _ => watchMeshDefect_le u.map (finite_hasFiniteApproximants u.map) _
        (fun _ _ => List.mem_of_find?_eq_some)
  · intro δ ρ hδ hρ
    obtain ⟨K,_,H⟩ := exists_measure_pointed_mesh_turn_error_le hq hθ hδ hρ hη
    have hlarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((K : ℝ) / a)
    filter_upwards [hlarge,eventually_gt_atTop (0 : ℕ)] with ℓ hℓ hpos i _
    have hK : (K : ℝ) ≤ a*ℓ := by rw [mul_comm a]; exact (div_le_iff₀ ha).mp hℓ
    refine (measure_mono ?_).trans (H hpos i)
    exact fun u hu => watchMeshDefect_event_subset hδ hK u.map _ hu

/-- Uniform accumulation bound for the actual infinite turns above a
macroscopic perimeter floor. -/
theorem tendsto_average_infinite_mesh_defect
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    (U : ℕ → Measure BMap) (hU : ∀ p ≥ 1, IsInfiniteBoltzmann q p (U p))
    {a η : ℝ} (ha : 0 < a) (hη : 0 < η) (N : ℕ → ℕ)
    {ε : ℝ≥0∞} (hε : 0 < ε) (hε' : ε ≠ ⊤) :
    Tendsto (fun ℓ => U ℓ {u | ∃ n ≤ N ℓ,
      ε ≤ (∑ i ∈ Finset.range n, watchMeshDefect q γ a η ℓ i u
        (EdgePeelingAlgorithm.pickInfinite u.toRootedMap)) / (N ℓ : ℝ≥0∞)}) atTop (𝓝 0) := by
  apply tendsto_average_turn_error_outer _ _ _ _ (M := ENNReal.ofReal (3 + |2 / aq q γ|))
    ENNReal.ofReal_ne_top _ _ hε hε'
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with ℓ hℓ
    exact (hU ℓ hℓ).1
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with ℓ hℓ
    filter_upwards [ae_infiniteLayerSupport hq hℓ (hU ℓ hℓ)] with u hu
    exact fun _ _ => watchMeshDefect_le u hu.1 _ (fun _ _ => List.mem_of_find?_eq_some)
  · intro δ ρ hδ hρ
    obtain ⟨K,_,H⟩ := exists_measure_infinite_mesh_turn_error_le hq hθ U hU hδ hρ hη
    have hlarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((K : ℝ) / a)
    filter_upwards [hlarge,eventually_gt_atTop (0 : ℕ)] with ℓ hℓ hpos i _
    have hK : (K : ℝ) ≤ a*ℓ := by rw [mul_comm a]; exact (div_le_iff₀ ha).mp hℓ
    refine (measure_mono ?_).trans (H hpos i)
    exact fun u hu => watchMeshDefect_event_subset hδ hK u _ hu

end GrowthFragmentationMartingales.T68
