/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.LayerWatchMesh
public import GrowthFragmentationMartingales.Proofs.T68.AccumulatedClock
public import GrowthFragmentationMartingales.Proofs.P66.LargestChain

public section

open Filter MeasureTheory Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68

/-- Turn-length error with turns that start below a fixed fraction of
the original perimeter omitted. -/
@[expose] noncomputable def ordinaryTurnError (q : ℕ → NNReal) (γ a : ℝ) (ℓ r : ℕ) (u : BMap) : ℝ≥0∞ :=
  let pick := @EdgePeelingAlgorithm.pickLargest u.Dart
  let k := layerWatchStart u pick r
  let p := layerAlgorithm.perimLargest u k
  if a * ℓ ≤ p then edist ((layerTurnDuration u pick r k : ℝ) / p) (2 / aq q γ) else 0

private theorem aemeasurable_ordinaryTurnError {q : ℕ → NNReal} {γ a : ℝ} (ℓ r : ℕ) :
    AEMeasurable (ordinaryTurnError q γ a ℓ r) (boltzmannLaw q ℓ) := by
  let F (u : BMap) : ℕ × ℕ :=
    let pick := @EdgePeelingAlgorithm.pickLargest u.Dart
    let k := layerWatchStart u pick r
    (layerAlgorithm.perimLargest u k, layerTurnDuration u pick r k)
  have hF : AEMeasurable F (boltzmannLaw q ℓ) := by
    apply aemeasurable_finiteMap_observable ℓ F (0,0)
    intro m u hm h
    let : Finite m.Dart := hm
    dsimp only [F]
    rw [ordinary_layerWatchStart_eq_of_iso h r, ordinary_layerTurnDuration_eq_of_iso h,
      P66.perimLargest_eq_of_finiteIso layerAlgorithm_exhaustive h]
  exact (measurable_of_countable (fun z : ℕ × ℕ => if a * ℓ ≤ z.1 then
    edist ((z.2 : ℝ) / z.1) (2 / aq q γ) else 0)).comp_aemeasurable hF

private theorem ordinaryTurnError_le_of_finite {q : ℕ → NNReal} {γ a : ℝ} (ha : 0 < a)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (r : ℕ) (u : BMap) [Finite u.Dart] :
    ordinaryTurnError q γ a ℓ r u ≤ ENNReal.ofReal (3 + |2 / aq q γ|) := by
  let pick := @EdgePeelingAlgorithm.pickLargest u.Dart
  let k := layerWatchStart u pick r
  let p := layerAlgorithm.perimLargest u k
  let t := layerTurnDuration u pick r k
  change (if a * ℓ ≤ p then edist ((t : ℝ) / p) (2 / aq q γ) else 0) ≤ _
  split
  · rename_i h
    have hp : (0 : ℝ) < p := (mul_pos ha (by exact_mod_cast hℓ)).trans_le h
    cases hs : (layerAlgorithm.distSeq u pick k).2 with
    | none =>
      change (layerAlgorithm.distSeq u EdgePeelingAlgorithm.pickLargest k).2 = none at hs
      have hz : p = 0 := by
        simp [p, EdgePeelingAlgorithm.perimLargest, EdgePeelingAlgorithm.distHalfPerim, hs]
      simp [hz] at hp
    | some c =>
      change (layerAlgorithm.distSeq u EdgePeelingAlgorithm.pickLargest k).2 = some c at hs
      have hl := (layerWatchStart_spec (finite_hasFiniteApproximants u) pick
        (fun _ _ => List.mem_of_find?_eq_some) r).1 c hs
      obtain ⟨n, hn,hzero,hbefore,_⟩ := exists_turn_completion_le_length
        (finite_hasFiniteApproximants u) pick (fun _ _ => List.mem_of_find?_eq_some) hs hl
      have hte : t = n := layerTurnDuration_eq hzero hbefore
      have hpeq : p = c.length / 2 := by
        simp [p, EdgePeelingAlgorithm.perimLargest, EdgePeelingAlgorithm.distHalfPerim, hs]
      have hpN : 0 < p := by exact_mod_cast hp
      have hb : t ≤ 3*p := by omega
      have H : (t : ℝ) / p ≤ 3 := (div_le_iff₀ hp).mpr (by exact_mod_cast hb)
      rw [edist_dist, Real.dist_eq]
      apply ENNReal.ofReal_le_ofReal
      have hratio : |(t : ℝ) / p| ≤ 3 := by
        rwa [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hp.le)]
      exact (abs_sub _ _).trans (add_le_add_left hratio _)
  · exact zero_le

/-- The average ordinary turn error above a macroscopic size floor goes
to zero, for any deterministic number of observed layers. -/
theorem tendsto_average_ordinary_mesh_turn_error
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {a : ℝ} (ha : 0 < a) (N : ℕ → ℕ) {ε : ℝ≥0∞} (hε : 0 < ε) (hεtop : ε ≠ ⊤) :
    Tendsto (fun ℓ => boltzmannLaw q ℓ {u | ε ≤
      (∑ r ∈ Finset.range (N ℓ), ordinaryTurnError q γ a ℓ r u) / (N ℓ : ℝ≥0∞)})
      atTop (𝓝 0) := by
  let M := ENNReal.ofReal (3 + |2 / aq q γ|)
  have hM : 0 < M := ENNReal.ofReal_pos.mpr (by positivity)
  have hMt : M ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.tendsto_nhds_zero]
  intro ρ hρ
  by_cases hρtop : ρ = ⊤
  · exact Eventually.of_forall (fun _ => hρtop ▸ le_top)
  let η := ε * ρ / 2
  let β := η / M
  have hη : 0 < η := ENNReal.div_pos (ENNReal.mul_pos hε.ne' hρ.ne').ne' (by norm_num)
  have hβ : 0 < β := ENNReal.div_pos hη.ne' hMt
  obtain ⟨K,_,hK⟩ := exists_measure_ordinary_mesh_turn_error_le hq hθ hη hβ zero_lt_one
  have hlarge : ∀ᶠ ℓ : ℕ in atTop, (K : ℝ) ≤ a * ℓ := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((K : ℝ) / a)
    exact h.mono (fun k hk => by rw [mul_comm a]; exact (div_le_iff₀ ha).mp hk)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hlarge] with ℓ hℓ hl
  let μ := boltzmannLaw q ℓ
  let : IsProbabilityMeasure μ := N12.boltzmannLaw_prob q hℓ (partWfull_pos hq hℓ)
    (partWfull_ne_top hq hℓ).lt_top
  by_cases hn : N ℓ = 0
  · simp [hn, hε.not_ge]
  let Z := ordinaryTurnError q γ a ℓ
  let Y (r : ℕ) (u : BMap) := min M ((aemeasurable_ordinaryTurnError (q := q)
    (γ := γ) (a := a) ℓ r).mk (Z r) u)
  have hY (r : ℕ) : Measurable (Y r) :=
    measurable_const.min ((aemeasurable_ordinaryTurnError (q := q) (γ := γ) (a := a) ℓ r).measurable_mk)
  have he (r : ℕ) : Z r =ᵐ[μ] Y r := by
    filter_upwards [P64.ae_finiteDart_perimeter_boltzmannLaw q ℓ,
      (aemeasurable_ordinaryTurnError (q := q) (γ := γ) (a := a) ℓ r).ae_eq_mk] with u hu he
    let : Finite u.Dart := hu.1
    change Z r u = min M _
    rw [← he, min_eq_right (ordinaryTurnError_le_of_finite ha hℓ r u)]
  have hbad (r : ℕ) : μ {u | η < Y r u} ≤ β := by
    have hh : {u | η < Z r u} =ᵐ[μ] {u | η < Y r u} :=
      (he r).mono fun u hu => by simp only [mem_ofPred_eq, hu]
    rw [← measure_congr hh]
    refine (measure_mono ?_).trans (hK hℓ r)
    intro u hu
    change η < Z r u at hu
    dsimp only [Z, ordinaryTurnError] at hu
    split at hu
    · rename_i h
      exact ⟨by exact_mod_cast hl.trans h, Or.inl hu.le⟩
    · exact (not_lt_of_ge bot_le hu).elim
  have hc : {u | ε ≤ (∑ r ∈ Finset.range (N ℓ), Z r u) / (N ℓ : ℝ≥0∞)} =ᵐ[μ]
      {u | ε ≤ (∑ r ∈ Finset.range (N ℓ), Y r u) / (N ℓ : ℝ≥0∞)} := by
    filter_upwards [ae_all_iff.mpr he] with u hu
    simp only [hu]
  rw [measure_congr hc]
  refine (measure_average_turn_error (Nat.pos_of_ne_zero hn) Y hY
    (fun _ _ _ => min_le_left _ _) (fun r _ => hbad r) hε.ne' hεtop).trans ?_
  have hMβ : M * β = η := by
    rw [show β = η / M from rfl, mul_comm, ENNReal.div_mul_cancel hM.ne' hMt]
  rw [hMβ, show η = ε * ρ / 2 from rfl, ← two_mul, mul_comm 2,
    ENNReal.div_mul_cancel (by norm_num) (by norm_num), mul_comm,
    ENNReal.mul_div_cancel_right hε.ne' hεtop]

/-- Uniformly over prefixes within a deterministic layer budget, the
accumulated normalized errors above a macroscopic size floor vanish. -/
theorem tendsto_uniform_prefix_ordinary_mesh_turn_error
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {a : ℝ} (ha : 0 < a) (N : ℕ → ℕ) {ε : ℝ≥0∞} (hε : 0 < ε) (hεtop : ε ≠ ⊤) :
    Tendsto (fun ℓ => boltzmannLaw q ℓ {u | ∃ n ≤ N ℓ, ε ≤
      (∑ r ∈ Finset.range n, ordinaryTurnError q γ a ℓ r u) / (N ℓ : ℝ≥0∞)})
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_average_ordinary_mesh_turn_error hq hθ ha N hε hεtop) (fun _ => bot_le) ?_
  intro ℓ
  apply measure_mono
  rintro u ⟨n,hn,h⟩
  have H := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
    (f := fun r => ordinaryTurnError q γ a ℓ r u) (fun _ _ _ => bot_le)
  exact h.trans (by gcongr)

/-- Before falling below a fixed macroscopic entrance size, the ordinary
exploration cannot complete too many layers within the available peeling
time. The budget uses any positive lower bound `b` on half the limiting
normalized turn duration. -/
theorem tendsto_ordinary_mesh_budget_overrun
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hspeed : 2*b ≤ 2 / aq q γ)
    (N horizon : ℕ → ℕ)
    (hbudget : ∀ᶠ ℓ : ℕ in atTop, (horizon ℓ : ℝ) ≤ (a * ℓ) * (b * N ℓ)) :
    Tendsto (fun ℓ => boltzmannLaw q ℓ {u |
      0 < N ℓ ∧ layerWatchStart u EdgePeelingAlgorithm.pickLargest (N ℓ) ≤ horizon ℓ ∧
        ∀ r < N ℓ, a * ℓ ≤ layerAlgorithm.perimLargest u
          (layerWatchStart u EdgePeelingAlgorithm.pickLargest r)}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_average_ordinary_mesh_turn_error hq hθ ha N (ENNReal.ofReal_pos.mpr hb)
      ENNReal.ofReal_ne_top) (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hbudget, eventually_gt_atTop (0 : ℕ)] with ℓ hbudget hℓ
  apply measure_mono
  rintro u ⟨hn,hfit,hsize⟩
  let pick := @EdgePeelingAlgorithm.pickLargest u.Dart
  let T (r : ℕ) : ℝ := layerTurnDuration u pick r (layerWatchStart u pick r)
  let P (r : ℕ) : ℝ := layerAlgorithm.perimLargest u (layerWatchStart u pick r)
  let E (r : ℕ) : ℝ := |T r / P r - 2 / aq q γ|
  have hfloor : 0 < a * ℓ := mul_pos ha (by exact_mod_cast hℓ)
  have he (r : ℕ) (hr : r ∈ Finset.range (N ℓ)) :
      ordinaryTurnError q γ a ℓ r u = ENNReal.ofReal (E r) := by
    simp only [ordinaryTurnError, ite_eq_left (hsize r (Finset.mem_range.mp hr)), E, T, P, pick,
      edist_dist, Real.dist_eq]
  have hT : (∑ r ∈ Finset.range (N ℓ), T r) ≤ (horizon ℓ : ℝ) := by
    dsimp only [T]
    rw [← Nat.cast_sum, ← layerWatchStart_eq_sum]
    exact_mod_cast hfit
  have hl (r : ℕ) (hr : r ∈ Finset.range (N ℓ)) :
      2*b ≤ T r / (a * ℓ) + E r := by
    have H := neg_abs_le (T r / P r - 2 / aq q γ)
    have hP : a * ℓ ≤ P r := hsize r (Finset.mem_range.mp hr)
    have hratio := div_le_div_of_nonneg_left (show 0 ≤ T r by positivity) hfloor hP
    dsimp only [E]
    linarith
  have hsum : b * N ℓ ≤ ∑ r ∈ Finset.range (N ℓ), E r := by
    have h1 := Finset.sum_le_sum (fun r hr => hl r hr)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.sum_div] at h1
    have h2 : (∑ r ∈ Finset.range (N ℓ), T r) / (a * ℓ) ≤ b * N ℓ :=
      (div_le_iff₀ hfloor).mpr (hT.trans (by simpa only [mul_comm (a * ℓ)] using hbudget))
    linarith
  change ENNReal.ofReal b ≤ (∑ r ∈ Finset.range (N ℓ), ordinaryTurnError q γ a ℓ r u) / (N ℓ : ℝ≥0∞)
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))).2
  rw [Finset.sum_congr rfl he, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hb.le]
  exact ENNReal.ofReal_le_ofReal hsum

/-- Indicator of a macroscopic ordinary turn leaving a fixed relative
perimeter window. -/
@[expose] noncomputable def ordinaryTurnWindowFailure (a η : ℝ) (ℓ r : ℕ) (u : BMap) : ℝ≥0∞ :=
  let pick := @EdgePeelingAlgorithm.pickLargest u.Dart
  let k := layerWatchStart u pick r
  let p := layerAlgorithm.perimLargest u k
  if a * ℓ ≤ p ∧ ∃ i ≤ layerTurnDuration u pick r k,
      η < |(layerAlgorithm.perimLargest u (k+i) : ℝ) / p - 1| then 1 else 0

private theorem aemeasurable_ordinaryTurnWindowFailure {q : ℕ → NNReal} {a η : ℝ} (ℓ r : ℕ) :
    AEMeasurable (ordinaryTurnWindowFailure a η ℓ r) (boltzmannLaw q ℓ) := by
  let F (u : BMap) : Bool :=
    let pick := @EdgePeelingAlgorithm.pickLargest u.Dart
    let k := layerWatchStart u pick r
    let p := layerAlgorithm.perimLargest u k
    decide (a * ℓ ≤ p ∧ ∃ i ≤ layerTurnDuration u pick r k,
      η < |(layerAlgorithm.perimLargest u (k+i) : ℝ) / p - 1|)
  have hF : AEMeasurable F (boltzmannLaw q ℓ) := by
    apply aemeasurable_finiteMap_observable ℓ F false
    intro m u hm h
    let : Finite m.Dart := hm
    dsimp only [F]
    rw [← ordinary_layerWatchStart_eq_of_iso h r, ← ordinary_layerTurnDuration_eq_of_iso h]
    simp only [P66.perimLargest_eq_of_finiteIso layerAlgorithm_exhaustive h]
  convert (measurable_of_countable (fun b : Bool => if b then (1 : ℝ≥0∞) else 0)).comp_aemeasurable hF
  ext u
  simp [ordinaryTurnWindowFailure,F]

/-- Uniformly over prefixes within a deterministic layer budget, the
fraction of macroscopic turns leaving a prescribed perimeter window
converges to zero in probability. -/
theorem tendsto_uniform_prefix_ordinary_mesh_window_failures
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {a η : ℝ} (ha : 0 < a) (hη : 0 < η) (N : ℕ → ℕ) {ε : ℝ≥0∞}
    (hε : 0 < ε) (hεtop : ε ≠ ⊤) :
    Tendsto (fun ℓ => boltzmannLaw q ℓ {u | ∃ n ≤ N ℓ, ε ≤
      (∑ r ∈ Finset.range n, ordinaryTurnWindowFailure a η ℓ r u) / (N ℓ : ℝ≥0∞)})
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ρ hρ
  by_cases hρtop : ρ = ⊤
  · exact Eventually.of_forall (fun _ => hρtop ▸ le_top)
  obtain ⟨K,_,hK⟩ := exists_measure_ordinary_mesh_turn_error_le hq hθ one_pos
    (ENNReal.mul_pos hρ.ne' hε.ne') hη
  have hlarge : ∀ᶠ ℓ : ℕ in atTop, (K : ℝ) ≤ a * ℓ := by
    have H := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((K : ℝ) / a)
    exact H.mono (fun k hk => by rw [mul_comm a]; exact (div_le_iff₀ ha).mp hk)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hlarge] with ℓ hℓ hl
  let μ := boltzmannLaw q ℓ
  let : IsProbabilityMeasure μ := N12.boltzmannLaw_prob q hℓ (partWfull_pos hq hℓ)
    (partWfull_ne_top hq hℓ).lt_top
  by_cases hn : N ℓ = 0
  · simp [hn,hε.not_ge]
  let Z := ordinaryTurnWindowFailure a η ℓ
  let Y (r : ℕ) (u : BMap) := min 1 ((aemeasurable_ordinaryTurnWindowFailure (q := q)
    (a := a) (η := η) ℓ r).mk (Z r) u)
  have hy (r : ℕ) : Measurable (Y r) :=
    measurable_const.min (aemeasurable_ordinaryTurnWindowFailure (q := q) (a := a)
      (η := η) ℓ r).measurable_mk
  have he (r : ℕ) : Z r =ᵐ[μ] Y r := by
    filter_upwards [(aemeasurable_ordinaryTurnWindowFailure (q := q) (a := a) (η := η) ℓ r).ae_eq_mk]
      with u he
    change Z r u = min 1 _
    have hz : Z r u ≤ 1 := by
      dsimp only [Z, ordinaryTurnWindowFailure]
      split <;> simp
    rw [← he,min_eq_right hz]
  have hbad (r : ℕ) : μ {u | 0 < Y r u} ≤ ρ * ε := by
    have hh : {u | 0 < Z r u} =ᵐ[μ] {u | 0 < Y r u} :=
      (he r).mono fun u hu => by simp only [mem_ofPred_eq,hu]
    rw [← measure_congr hh]
    refine (measure_mono ?_).trans (hK hℓ r)
    intro u hu
    change 0 < Z r u at hu
    dsimp only [Z,ordinaryTurnWindowFailure] at hu
    split at hu
    · rename_i h
      exact ⟨by exact_mod_cast hl.trans h.1,Or.inr h.2⟩
    · exact (lt_irrefl _ hu).elim
  have hsub : {u | ∃ n ≤ N ℓ, ε ≤ (∑ r ∈ Finset.range n, Z r u) / (N ℓ : ℝ≥0∞)}
      ≤ᵐ[μ] {u | ε ≤ (∑ r ∈ Finset.range (N ℓ), Y r u) / (N ℓ : ℝ≥0∞)} := by
    filter_upwards [ae_all_iff.mpr he] with u hu ⟨n,hn',h⟩
    simp only [hu] at h
    have HH := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn')
      (f := fun r => Y r u) (fun _ _ _ => bot_le)
    exact h.trans (by gcongr)
  refine (measure_mono_ae hsub).trans ((measure_average_turn_error (Nat.pos_of_ne_zero hn) Y hy
    (fun _ _ _ => min_le_left _ _) (fun r _ => hbad r) hε.ne' hεtop).trans ?_)
  rw [zero_add, one_mul, ENNReal.mul_div_cancel_right hε.ne' hεtop]

end GrowthFragmentationMartingales.T68
