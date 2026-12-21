/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.HeightCalibration
public import GrowthFragmentationMartingales.Proofs.T68R.PopulationLimit
public import GrowthFragmentationMartingales.Proofs.T68R.AncestryHistory
public import GrowthFragmentationMartingales.Proofs.T68.PopulationFinite
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.Algebra.Module.Cardinality
public import BGW.Skorokhod.MeasurableJumps
public import PlanarMapsGrowthFragmentations.Paths.ClockUnique
public import PlanarMapsGrowthFragmentations.Paths.LawRepresentation

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace GrowthFragmentationMartingales.T68R

/-- The nonnegative upper-root power of a ranked population. -/
noncomputable def rankedPower (p : ℝ) (x : EllDec p) : NNReal := Real.toNNReal (‖x.val‖ ^ p)

theorem continuous_rankedPower (p : ℝ) (hp : 0 ≤ p) : Continuous (rankedPower p) :=
  continuous_real_toNNReal.comp ((continuous_norm.comp continuous_subtype_val).rpow_const
    (fun _ => Or.inr hp))

theorem rankedPower_coe_eq_tsum {p : ℝ} (hp : 1 ≤ p) (x : EllDec p) :
    (rankedPower p x : ℝ) = ∑' j, x j ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have he : (ENNReal.ofReal (max 1 p)).toReal = p := by
    rw [max_eq_right hp, ENNReal.toReal_ofReal hp0.le]
  have hh : 0 < (ENNReal.ofReal (max 1 p)).toReal := by rw [he]; exact hp0
  have H := lp.norm_rpow_eq_tsum hh x.val
  rw [he] at H
  unfold rankedPower
  rw [Real.coe_toNNReal _ (Real.rpow_nonneg (norm_nonneg _) _), H]
  apply tsum_congr
  intro j
  rw [Real.norm_of_nonneg (x.2.2 j)]
  rfl

/-- Ordinary ranked convergence at a continuity time also identifies
the finite-height likelihood law. -/
theorem exists_heightDensity_law_tendsto
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {X : Ω → ℝ≥0 → EllDec (θ + 3 / 2)}
    (h : TendstoInLaw atTop (boltzmannLaw q) (rankedBallPath θ) ν X)
    {t : ℝ≥0} (ht : ∀ᵐ w ∂ν, ContinuousAt (X w) t) :
    let r (n : ℕ) := ⌊((n + 1 : ℕ) : ℝ) ^ (θ - 1) * t⌋₊
    ∃ (D : ℕ → BMap → NNReal) (Q : ℕ → ProbabilityMeasure NNReal)
      (R : ProbabilityMeasure NNReal),
      (∀ n, Measurable (D n)) ∧
      (∀ n, (fun m => (D n m : ℝ≥0∞)) =ᵐ[boltzmannLaw q (n + 1)]
        heightLikelihood q γ (n + 1) (r n)) ∧
      (∀ n, (Q n : Measure NNReal) = (boltzmannLaw q (n + 1)).map (D n)) ∧
      (R : Measure NNReal) = ν.map (fun w => rankedPower (θ + 3 / 2) (X w t)) ∧
      Tendsto Q atTop (𝓝 R) := by
  intro r
  let p := θ + 3 / 2
  have hp : 1 ≤ p := by dsimp [p]; linarith [hq.2.2.2.1]
  let μ (n : ℕ) := boltzmannLaw q (n + 1)
  let (n : ℕ) : IsProbabilityMeasure (μ n) :=
    P64.isProbabilityMeasure_boltzmannLaw hq (Nat.succ_pos n)
  choose D hm hD using fun n => exists_heightDensity (q := q) (γ := γ) (n + 1) (r n)
  let V (w : Ω) := rankedPower p (X w t)
  let Y (n : ℕ) (m : BMap) := rankedPower p (rankedBallPath θ (n + 1) m t)
  have hc := continuous_rankedPower p (zero_le_one.trans hp)
  have hV : AEMeasurable V ν := hc.measurable.comp_aemeasurable (h.aePath_limit.1 t)
  have hY (n : ℕ) : AEMeasurable (Y n) (μ n) :=
    hc.measurable.comp_aemeasurable ((aePath_rankedBall_ordinary q θ (n + 1)).1 t)
  let Q (n : ℕ) := ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure BMap) (D n)
  let R := ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω) V
  refine ⟨D, Q, R, hm, hD, fun _ => rfl, rfl, ?_⟩
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro φ ⟨C, hC⟩ ⟨L, hL⟩
  change Tendsto (fun n => ∫ w, φ w ∂(μ n).map (D n)) atTop (𝓝 (∫ w, φ w ∂ν.map V))
  rw [integral_map hV hL.continuous.aestronglyMeasurable]
  have he (n : ℕ) : (∫ w, φ w ∂(μ n).map (D n)) = ∫ m, φ (D n m) ∂μ n :=
    integral_map (hm n).aemeasurable hL.continuous.aestronglyMeasurable
  simp_rw [he]
  refine tendsto_integral_of_approx (m := (atTop : Filter ℕ))
    (U' := fun _ => Y) (V' := fun _ => V)
    (fun n => (hm n).aemeasurable) hV (fun _ => hY) (fun _ => hV) hL hC ?_ ?_ ?_
  · intro k
    let ψ : EllDec p × Unit →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun z => φ (rankedPower p z.1), hL.continuous.comp (hc.comp continuous_fst)⟩ C
      (fun z w => hC _ _)
    have hh := h.comp_tendsto (tendsto_add_atTop_nat 1)
    exact hh.tendsto_integral_eval ht ψ
  · intro ε hε
    have H := (tendsto_measure_heightLikelihood_power_error_zero hq hε).comp
      (tendsto_add_atTop_nat 1)
    have hlim : Tendsto (fun n => μ n {m | ε < dist (Y n m) (D n m)}) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H
        (fun _ => bot_le) fun n => ?_
      apply measure_mono_ae
      filter_upwards [hD n] with m hm
      intro hx
      refine ⟨r n, ?_⟩
      have hd' := congrArg ENNReal.toReal hm
      rw [ENNReal.coe_toReal] at hd'
      change ε < dist (Y n m) (D n m) at hx
      change ε < dist (rankedPower p (rankedBallPath θ (n + 1) m t)) (D n m) at hx
      rw [NNReal.dist_eq, abs_sub_comm, hd', rankedPower_coe_eq_tsum hp] at hx
      exact hx
    rw [hlim.limsup_eq]
    exact tendsto_const_nhds
  · intro ε hε
    simp [hε.not_gt]

/-- The small-error transfer for any cutoff comparison observable at a
settled height, once the ordinary likelihood law has a mean-one limit. -/
theorem tendsto_infiniteBoltzmann_settledHistory_error
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (r : ℕ → ℕ) (U : ℕ → Measure BMap) (hU : ∀ n, IsInfiniteBoltzmann q (n + 1) (U n))
    (D : ℕ → BMap → NNReal) (hm : ∀ n, Measurable (D n))
    (hD : ∀ n, (fun m => (D n m : ℝ≥0∞)) =ᵐ[boltzmannLaw q (n + 1)]
      heightLikelihood q γ (n + 1) (r n))
    (Q : ℕ → ProbabilityMeasure NNReal)
    (hQ : ∀ n, (Q n : Measure NNReal) = (boltzmannLaw q (n + 1)).map (D n))
    (R : ProbabilityMeasure NNReal) (hR : Tendsto Q atTop (𝓝 R))
    (hmean : (∫⁻ w : NNReal, (w : ℝ≥0∞) ∂(R : Measure NNReal)) = 1)
    (J : ℕ → (n : ℕ) → Set (SettledHistory (n + 1) (r n)))
    (hord : Tendsto (fun k => limsup (fun n =>
      boltzmannLaw q (n + 1) (⋃ a : J k n, a.val.event)) atTop) atTop (𝓝 0)) :
    Tendsto (fun k => limsup (fun n => U n (⋃ a : J k n, a.val.event)) atTop) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ h => (not_lt_of_ge bot_le h).elim, fun e he => ?_⟩
  obtain ⟨ε, hε, hεe⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε < e := by
    obtain ⟨a, ha, hae⟩ := exists_between he
    have hat := ne_top_of_lt hae
    exact ⟨a.toReal, ENNReal.toReal_pos ha.ne' hat, by rwa [ENNReal.ofReal_toReal hat]⟩
  obtain ⟨δ, hδ, htransfer⟩ :=
    eventually_infiniteBoltzmann_settledHistory_small hq r U hU D hm hD Q hQ R hR hmean hε
  filter_upwards [hord.eventually_lt_const hδ] with k hk
  refine (limsup_le_of_le isCobounded_le_of_bot ?_).trans_lt hεe
  filter_upwards [htransfer, eventually_lt_of_limsup_lt hk] with n hn hn'
  exact (hn (J k n) hn'.le).le


/-- The power of a ranked population agrees with the upper power of
the enriched population wherever that power is finite. -/
theorem rankedCellPower_eq_popSum {Ω : Type*} (q : ℕ → NNReal) (c γ θ : ℝ)
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hp : 1 ≤ θ + 3 / 2) (w : Ω) (t : ℝ≥0)
    (hfin : ∀ s, popSum (1 - θ) 1 (ξ w) (ζ w) (θ + 3 / 2) s < ⊤) :
    (rankedPower (θ + 3 / 2) (rankedCellPath q c γ θ ξ ζ w t) : ℝ≥0∞) =
      popSum (1 - θ) 1 (ξ w) (ζ w) (θ + 3 / 2) (Real.toNNReal ((2 * cq c θ / aq q γ) * t)) := by
  let p := θ + 3 / 2
  let s := Real.toNNReal ((2 * cq c θ / aq q γ) * t)
  let x (u : Ulam) := cellAt (1 - θ) 1 (ξ w) (ζ w) u s
  have hx (u : Ulam) : 0 ≤ x u := N26.cellAt_nonneg zero_le_one _ _ _ _
  let a (u : Ulam) : NNReal := ⟨x u ^ p, Real.rpow_nonneg (hx u) _⟩
  have ha (u : Ulam) : (a u : ℝ≥0∞) = ENNReal.ofReal (x u ^ p) := ENNReal.coe_nnreal_eq _
  have he : (∑' u, (a u : ℝ≥0∞)) = popSum (1 - θ) 1 (ξ w) (ζ w) p s := by
    unfold popSum
    apply tsum_congr
    intro u
    rw [ha]
    change _ = if 0 < x u then _ else 0
    by_cases h : 0 < x u
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, le_antisymm (le_of_not_gt h) (hx u),
        Real.zero_rpow (zero_lt_one.trans_le hp).ne', ENNReal.ofReal_zero]
  have hs : Summable (fun u => x u ^ p) :=
    (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := a)).mp (he ▸ (hfin s).ne)
  change (rankedPower p (rankFamily p x) : ℝ≥0∞) = _
  rw [ENNReal.coe_nnreal_eq, rankedPower_coe_eq_tsum hp, (T68.rankFamily_spec_and_sum hp x hx hs).2,
    ENNReal.ofReal_tsum_of_nonneg (fun u => Real.rpow_nonneg (hx u) _) hs]
  simp_rw [← ha]
  exact he

/-- At every deterministic time the ordinary limiting ranked power is
a mean-one likelihood. -/
theorem lintegral_rankedCellPower_eq_one
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} (hξ : IsCellDriving cL ξ ζ ν)
    (t : ℝ≥0) :
    (∫⁻ w, (rankedPower (θ + 3 / 2) (rankedCellPath q c γ θ ξ ζ w t) : ℝ≥0∞) ∂ν) = 1 := by
  have hθ' := hq.2.2.2.2.1
  have hhalf : 1 / 2 < θ := by linarith
  obtain ⟨c', hc', had, _⟩ := P52.exists_admissible_kappaTheta_cell ⟨hhalf, hθ'.le⟩
  have ha : cL.IsAdmissible (θ + 3 / 2) := (P66.kappaThetaCell_unique hhalf hL hc').symm ▸ had
  rw [lintegral_congr_ae ((T68.ae_kappaTheta_popSum_finite hθ hθ' hL hξ).mono fun w hw =>
    rankedCellPower_eq_popSum q c γ θ (by linarith) w t hw),
    N28.lintegral_upperRootPop_eq ha zero_lt_one (show 1 - θ ≤ 0 by linarith) hξ,
    Real.one_rpow, ENNReal.ofReal_one]

/-- There is a deterministic almost-sure continuity time beyond any
given radius for a random càdlàg path. -/
theorem exists_aeContinuousAt_ge {E Ω : Type*}
    [MetricSpace E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ≥0 → E}
    (hX : AEPath μ X) (T : ℝ≥0) :
    ∃ t ≥ T, ∀ᵐ w ∂μ, ContinuousAt (X w) t := by
  let R : ℝ≥0 := T + 1
  let G (w : Ω) := CadlagPath.restrict R (CadlagPath.ofFun (X w))
  have hG : AEMeasurable G μ := (CadlagPath.measurable_restrict R).comp_aemeasurable hX.aemeasurable_ofFun
  let Q : ProbabilityMeasure (BGW.Skorokhod.D (R : ℝ) E) :=
    ProbabilityMeasure.map (⟨μ, inferInstance⟩ : ProbabilityMeasure Ω) G
  let B : Set (Icc (0 : ℝ) R) := {u | (Q : Measure _) {f : BGW.Skorokhod.D (R : ℝ) E | Function.leftLim f u ≠ f u} ≠ 0}
  have hB : B.Countable := BGW.Skorokhod.countable_setOf_measure_jump_ne_zero Q
  have hDense : Dense ((Subtype.val : Icc (0 : ℝ) R → ℝ) '' B)ᶜ := (hB.image _).dense_compl ℝ
  have hTR : (T : ℝ) < R := by dsimp [R]; exact_mod_cast (lt_add_one T)
  obtain ⟨s, hs, hs'⟩ := dense_iff_inter_open.mp hDense (Ioo (T : ℝ) R) isOpen_Ioo
    (nonempty_Ioo.mpr hTR)
  let t : ℝ≥0 := ⟨s, T.2.trans hs.1.le⟩
  let u : Icc (0 : ℝ) R := ⟨s, t.2, hs.2.le⟩
  have ht : T ≤ t := NNReal.coe_le_coe.mp hs.1.le
  have htR : t ≤ R := NNReal.coe_le_coe.mp hs.2.le
  have hnull : (Q : Measure _) {f : BGW.Skorokhod.D (R : ℝ) E | Function.leftLim f u ≠ f u} = 0 :=
    not_not.mp (show u ∉ B from fun hu => hs' ⟨u, hu, rfl⟩)
  have he : ∀ᵐ (f : BGW.Skorokhod.D (R : ℝ) E) ∂(Q : Measure _), Function.leftLim f u = f u := by
    simpa only [mem_ofPred_eq, not_not] using measure_eq_zero_iff_ae_notMem.mp hnull
  refine ⟨t, ht, ?_⟩
  filter_upwards [ae_of_ae_map hG he, hX.2] with w hw hc
  have hG' : G w = K4Clocks.cadlagRestrict (R : ℝ) (X w) hc := by
    have H := CadlagPath.coe_ofFun hc
    exact DFunLike.ext _ _ fun u => congrFun H (CadlagPath.ofIcc u)
  have he' : Function.leftLim (G w) u = G w u := hw
  rw [hG'] at he'
  exact K4Clocks.continuousAt_of_leftLim_eq_cadlagRestrict hc
    (show (t : ℝ) ≤ R from NNReal.coe_le_coe.mpr htR) rfl he'

/-- The finite-height density transfers the frozen error at arbitrary
integer cutoffs, once their ordinary error tends to zero. -/
theorem tendsto_infinite_frozenRankedBall_error_of_sequence
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} (hξ : IsCellDriving cL ξ ζ ν)
    (hOrd : TendstoInLaw atTop (boltzmannLaw q) (rankedBallPath θ) ν (rankedCellPath q c γ θ ξ ζ))
    (U : ℕ → Measure BMap) (hU : ∀ ℓ, 1 ≤ ℓ → IsInfiniteBoltzmann q ℓ (U ℓ))
    {T T' : ℝ≥0} (hT : T ≤ T') (hcont : ∀ᵐ w ∂ν, ContinuousAt (rankedCellPath q c γ θ ξ ζ w) T')
    (K : ℕ → ℕ → ℕ) {η : ℝ}
    (herror : Tendsto (fun k => limsup (fun n => boltzmannLaw q (n + 1) {w | ∃ t ≤ T,
      η < dist (frozenRankedBallPathAt θ (K k (n + 1)) (n + 1) w t)
        (rankedBallPath θ (n + 1) w t)}) atTop) atTop (𝓝 0)) :
    Tendsto (fun k => limsup (fun n => U (n + 1) {w | ∃ t ≤ T,
      η < dist (frozenRankedBallPathAt θ (K k (n + 1)) (n + 1) w t)
        (rankedBallPath θ (n + 1) w t)}) atTop) atTop (𝓝 0) := by
  let : IsProbabilityMeasure ν := (hξ.isDriver []).isProbabilityMeasure
  let r (n : ℕ) := ⌊((n + 1 : ℕ) : ℝ) ^ (θ - 1) * T'⌋₊
  obtain ⟨D, Q, R, hm, hD, hQ, hRV, hR⟩ := exists_heightDensity_law_tendsto hq hOrd hcont
  have hp : 1 ≤ θ + 3 / 2 := by linarith
  have hmV : AEMeasurable (fun w => rankedPower (θ + 3 / 2) (rankedCellPath q c γ θ ξ ζ w T')) ν :=
    (continuous_rankedPower _ (zero_le_one.trans hp)).measurable.comp_aemeasurable (hOrd.aePath_limit.1 T')
  have hmean : (∫⁻ w : NNReal, (w : ℝ≥0∞) ∂(R : Measure NNReal)) = 1 := by
    rw [hRV, lintegral_map' measurable_coe_nnreal_ennreal.aemeasurable hmV]
    exact lintegral_rankedCellPower_eq_one hq hθ hL hξ T'
  choose J hJ using fun k n : ℕ => exists_settledHistory_frozen_rank_error_at θ (K k (n + 1)) (n + 1) hT η
  have hord (k n : ℕ) := hJ k n (boltzmannLaw q (n + 1))
    ((P64.ae_finiteDart_perimeter_boltzmannLaw q (n + 1)).mono fun m hm =>
      let _ := hm.1; ⟨P63.finite_hasFiniteApproximants m, hm.2⟩)
  have hinf (k n : ℕ) := hJ k n (U (n + 1))
    ((P63.ae_hasFiniteApproximants (hU _ (Nat.succ_pos n))).and
      (P66.ae_perimeter_infiniteBoltzmann hq T68.layerAlgorithm (Nat.succ_pos n)
        (hU _ (Nat.succ_pos n))))
  have H := tendsto_infiniteBoltzmann_settledHistory_error hq r (fun n => U (n + 1))
    (fun n => hU _ (Nat.succ_pos n)) D hm hD Q hQ R hR hmean J (by
      simp_rw [← measure_congr (hord _ _)]
      exact herror)
  simpa only [← measure_congr (hinf _ _)] using H

/-- With the two geometric inputs explicit, ordinary ranked convergence
transfers the cutoff error to the infinite maps. The continuity time
only has to lie beyond the interval used for the error. -/
theorem tendsto_infinite_frozenRankedBall_error_of_ordinary
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} (hξ : IsCellDriving cL ξ ζ ν)
    (hOrd : TendstoInLaw atTop (boltzmannLaw q) (rankedBallPath θ) ν (rankedCellPath q c γ θ ξ ζ))
    (U : ℕ → Measure BMap) (hU : ∀ ℓ, 1 ≤ ℓ → IsInfiniteBoltzmann q ℓ (U ℓ))
    {T T' : ℝ≥0} (hT : T ≤ T') (hcont : ∀ᵐ w ∂ν, ContinuousAt (rankedCellPath q c γ θ ξ ζ w) T')
    (hpath : ∀ ℓ cutoff, ∀ᵐ m ∂boltzmannLaw q ℓ,
      ∀ k, FirstHalt (T68.cutoffLayerAlgorithm cutoff) m k →
        ∀ d ∈ ((T68.cutoffLayerAlgorithm cutoff).explore m k).sides,
          T68.ExploredPath ((T68.cutoffLayerAlgorithm cutoff).explore m k)
            (faceHeight m.toRootedMap (m.leftFace d)) d)
    (hdiscard : ∀ k ℓ, ∀ᵐ m ∂boltzmannLaw q ℓ,
      frozenRankedBallPath θ k ℓ m = cutHolePath θ k ℓ m)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun k => limsup (fun n => U (n + 1) {w | ∃ t ≤ T,
      η < dist (frozenRankedBallPath θ k (n + 1) w t) (rankedBallPath θ (n + 1) w t)}) atTop)
      atTop (𝓝 0) := by
  apply tendsto_infinite_frozenRankedBall_error_of_sequence hq hθ hL hξ hOrd U hU hT hcont
    (fun k ℓ => ℓ / (k + 1))
  have he (k n : ℕ) : boltzmannLaw q (n + 1) {w | ∃ t ≤ T,
      η < dist (frozenRankedBallPathAt θ ((n + 1) / (k + 1)) (n + 1) w t)
        (rankedBallPath θ (n + 1) w t)} =
      boltzmannLaw q (n + 1) {w | ∃ t ≤ T,
        η < dist (cutHolePath θ k (n + 1) w t) (rankedBallPath θ (n + 1) w t)} := by
    apply measure_congr
    filter_upwards [hdiscard k (n + 1)] with w hw
    change (∃ t ≤ T, η < dist (frozenRankedBallPath θ k (n + 1) w t)
      (rankedBallPath θ (n + 1) w t)) = _
    rw [hw]
  simp_rw [he]
  exact tendsto_ordinary_cutHole_metric_error hq hpath T hη

end GrowthFragmentationMartingales.T68R
