/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.HeightHistory
public import GrowthFragmentationMartingales.Proofs.T68R.DensityTransfer
public import GrowthFragmentationMartingales.Proofs.T68.UpperFrontier
public import GrowthFragmentationMartingales.Proofs.S42.SurvivalTilt
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68R

open T68

noncomputable def SettledHistory.representative {ℓ r : ℕ} (a : SettledHistory ℓ r) :
    allMapClasses ℓ :=
  Classical.choose a.val.2.property

theorem SettledHistory.event_eq {ℓ r : ℕ} (a : SettledHistory ℓ r) :
    InfBoltzmann.historyEvent layerAlgorithm a.val.1 a.representative = a.event :=
  by simpa only [SettledHistory.representative, SettledHistory.event] using
    Classical.choose_spec a.val.2.property

/-- The upper-root likelihood read from the first settled history of
radius r. It is zero on maps with no such history. -/
noncomputable def heightLikelihood (q : ℕ → NNReal) (γ : ℝ) (ℓ r : ℕ) (m : BMap) : ℝ≥0∞ :=
  if h : ∃ n, FirstSettled m r n then
    ENNReal.ofReal (upperFrontierMass q γ layerAlgorithm (Nat.find h) m / fUp q γ ℓ)
  else 0

theorem heightLikelihood_of_firstSettled {q : ℕ → NNReal} {γ : ℝ} {ℓ r n : ℕ}
    {m : BMap} (hn : FirstSettled m r n) :
    heightLikelihood q γ ℓ r m =
      ENNReal.ofReal (upperFrontierMass q γ layerAlgorithm n m / fUp q γ ℓ) := by
  let h : ∃ j, FirstSettled m r j := ⟨n, hn⟩
  rw [heightLikelihood, dite_eq_left h, firstSettled_unique (Nat.find_spec h) hn]

/-- The upper frontier likelihood has a measurable version on
the fixed-perimeter support of the two map laws. -/
theorem aemeasurable_heightLikelihood {q : ℕ → NNReal} {γ : ℝ} {μ : Measure BMap}
    {ℓ : ℕ} (hμ : ∀ᵐ m ∂μ, HasFiniteApproximants m ∧ m.perimeter = 2 * ℓ) (r : ℕ) :
    AEMeasurable (heightLikelihood q γ ℓ r) μ := by
  let W (a : SettledHistory ℓ r) : ℝ≥0∞ :=
    ENNReal.ofReal (upperFrontierMass q γ layerAlgorithm a.val.1
      (Quotient.out a.representative.val) / fUp q γ ℓ)
  let F (a : SettledHistory ℓ r) : BMap → ℝ≥0∞ := a.event.indicator (fun _ => W a)
  refine ⟨fun m => ∑' a, F a m,
    Measurable.tsum (fun a => measurable_const.indicator a.measurableSet_event), ?_⟩
  filter_upwards [hμ] with m hm
  obtain ⟨a, ha⟩ := exists_mem_settledHistory hm.1 hm.2 r
  have H : (layerAlgorithm.explore (Quotient.out a.representative.val) a.val.1).Same
      (layerAlgorithm.explore m a.val.1) :=
    show m ∈ InfBoltzmann.historyEvent layerAlgorithm a.val.1 a.representative from
      a.event_eq.symm ▸ ha
  have hsingle (b : SettledHistory ℓ r) (hb : b ≠ a) : F b m = 0 :=
    Set.indicator_of_notMem
      (fun h => Set.disjoint_left.mp (settledHistory_pairwise_disjoint ℓ r hb) h ha) _
  rw [tsum_eq_single a hsingle, show F a m = W a from Set.indicator_of_mem ha _,
    heightLikelihood_of_firstSettled (a.property m ha), ← upperFrontierMass_eq_of_same H]

/-- Proposition 6.3 at a finite height, on every union of first-settled
history cylinders. The density is the normalized upper harmonic mass
at that height. -/
theorem infiniteBoltzmann_measure_settledHistory_iUnion
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ r : ℕ} {U : Measure BMap} (hU : IsInfiniteBoltzmann q ℓ U)
    (J : Set (SettledHistory ℓ r)) :
    U (⋃ a : J, a.val.event) =
      ∫⁻ m in ⋃ a : J, a.val.event, heightLikelihood q γ ℓ r m ∂boltzmannLaw q ℓ := by
  let μ := boltzmannLaw q ℓ
  have hmeas (a : J) : MeasurableSet a.val.event := a.val.measurableSet_event
  have hdis : Pairwise (fun a b : J => Disjoint a.val.event b.val.event) :=
    fun a b hab => settledHistory_pairwise_disjoint ℓ r (fun h => hab (Subtype.ext h))
  rw [measure_iUnion hdis hmeas, lintegral_iUnion hmeas hdis]
  apply tsum_congr
  intro a
  let x := a.val.representative
  let m₀ : BMap := Quotient.out x.val
  let n := a.val.val.1
  let : Finite m₀.Dart := allMapClasses_out_finite x
  have hp : m₀.perimeter = 2 * ℓ := by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp x.property
    exact (P61.mapClass_out_constraints (⟨x.val, hk⟩ : mapClasses ℓ k)).2.1
  have he : InfBoltzmann.historyEvent layerAlgorithm n x = a.val.event := a.val.event_eq
  have H := infiniteBoltzmann_explore hq layerAlgorithm n ℓ hp hU
  have ht : U a.val.event =
      ENNReal.ofReal (upperFrontierMass q γ layerAlgorithm n m₀ / fUp q γ ℓ) * μ a.val.event := by
    rw [← he]
    simpa only [InfBoltzmann.historyEvent, μ, upperFrontierMass, ← List.ofFn_getElem_eq_map,
      List.sum_ofFn, Fin.getElem_fin] using H
  rw [ht, ← setLIntegral_const]
  refine lintegral_congr_ae ((ae_restrict_iff' (hmeas a)).mpr (Eventually.of_forall fun m hm => ?_))
  have hs : (layerAlgorithm.explore m₀ n).Same (layerAlgorithm.explore m n) :=
    show m ∈ InfBoltzmann.historyEvent layerAlgorithm n x from he.symm ▸ hm
  rw [heightLikelihood_of_firstSettled (a.val.property m hm), upperFrontierMass_eq_of_same hs]

theorem lintegral_heightLikelihood_eq_one {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ) (r : ℕ)
    {U : Measure BMap} (hU : IsInfiniteBoltzmann q ℓ U) :
    (∫⁻ m, heightLikelihood q γ ℓ r m ∂boltzmannLaw q ℓ) = 1 := by
  let J := (univ : Set (SettledHistory ℓ r))
  let S := ⋃ a : J, a.val.event
  have hS {μ : Measure BMap} (hs : ∀ᵐ m ∂μ, HasFiniteApproximants m ∧ m.perimeter = 2 * ℓ) :
      ∀ᵐ m ∂μ, m ∈ S := hs.mono fun m hm => by
    obtain ⟨a, ha⟩ := exists_mem_settledHistory hm.1 hm.2 r
    exact mem_iUnion.mpr ⟨⟨a, mem_univ a⟩, ha⟩
  have hμ : ∀ᵐ m ∂boltzmannLaw q ℓ, m ∈ S := hS
    ((P64.ae_finiteDart_perimeter_boltzmannLaw q ℓ).mono fun m hm =>
      let _ := hm.1; ⟨finite_hasFiniteApproximants m, hm.2⟩)
  have hν : ∀ᵐ m ∂U, m ∈ S := hS
    ((ae_hasFiniteApproximants hU).and (P66.ae_perimeter_infiniteBoltzmann hq layerAlgorithm hℓ hU))
  let : IsProbabilityMeasure U := hU.1
  have hu : U S = 1 := (measure_congr (eventuallyEqSet_univ.mpr hν)).trans measure_univ
  calc
    _ = ∫⁻ m in S, heightLikelihood q γ ℓ r m ∂boltzmannLaw q ℓ := by
      rw [Measure.restrict_eq_self_of_ae_mem hμ]
    _ = U S := (infiniteBoltzmann_measure_settledHistory_iUnion hq hU J).symm
    _ = 1 := hu


/-- Every ranked ball at a radius up to the settled height is
determined by the same finite history. -/
theorem SettledHistory.rank_dualBall_eq {ℓ r s : ℕ} (a : SettledHistory ℓ r)
    {m u : BMap} (hm : HasFiniteApproximants m) (hu : HasFiniteApproximants u)
    (hma : m ∈ a.event) (hua : u ∈ a.event) (hs : s ≤ r) (p : ℝ) :
    (rankFamily p fun cy : dualBallCycles m.toRootedMap s => (cy.val.ncard : ℝ) / 2 / ℓ) =
    (rankFamily p fun cy : dualBallCycles u.toRootedMap s => (cy.val.ncard : ℝ) / 2 / ℓ) := by
  let v : BMap := Quotient.out a.representative.val
  let : Finite v.Dart := allMapClasses_out_finite _
  let n := a.val.1
  have hva : v ∈ a.event := a.event_eq ▸
    (show v ∈ InfBoltzmann.historyEvent layerAlgorithm n a.representative from
      same_refl (layerAlgorithm.explore v n))
  have hsettled : LayerSettled s (layerAlgorithm.explore v n) := by
    intro c hc d hd
    exact (WithTop.coe_le_coe.mpr hs).trans ((a.property v hva).1 c hc d hd)
  have hb : ∃ j, LayerSettled s (layerAlgorithm.explore v j) := ⟨n, hsettled⟩
  let k := Nat.find hb
  have hk : FirstSettled v s k := ⟨Nat.find_spec hb, fun j hj => Nat.find_min hb hj⟩
  have hkn : k ≤ n := Nat.find_min' hb hsettled
  obtain ⟨f, hf⟩ : (layerAlgorithm.explore v n).Same (layerAlgorithm.explore m n) :=
    show m ∈ InfBoltzmann.historyEvent layerAlgorithm n a.representative from a.event_eq.symm ▸ hma
  obtain ⟨g, hg⟩ : (layerAlgorithm.explore v n).Same (layerAlgorithm.explore u n) :=
    show u ∈ InfBoltzmann.historyEvent layerAlgorithm n a.representative from a.event_eq.symm ▸ hua
  have hfm : (layerAlgorithm.explore v k).Same (layerAlgorithm.explore m k) :=
    ⟨f, finite_history_prefix_iso layerAlgorithm hkn hf⟩
  have hgu : (layerAlgorithm.explore v k).Same (layerAlgorithm.explore u k) :=
    ⟨g, finite_history_prefix_iso layerAlgorithm hkn hg⟩
  rw [rank_dualBall_eq_firstSettled hm ((firstSettled_iff_of_same hfm).mp hk) p ℓ,
    rank_dualBall_eq_firstSettled hu ((firstSettled_iff_of_same hgu).mp hk) p ℓ,
    ← frontier_rank_same (p := p) ℓ hfm, frontier_rank_same (p := p) ℓ hgu]

/-- At every finite height the infinite-map law on the whole ranked
prefix is the ordinary law weighted by the upper frontier likelihood. -/
theorem infiniteBoltzmann_measure_rankedPrefix
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ r : ℕ} (hℓ : 0 < ℓ) {U : Measure BMap} (hU : IsInfiniteBoltzmann q ℓ U)
    (E : Set (Fin (r + 1) → EllDec (θ + 3 / 2))) :
    U {m | (fun s : Fin (r + 1) => rankFamily (θ + 3 / 2)
      (fun cy : dualBallCycles m.toRootedMap s.val => (cy.val.ncard : ℝ) / 2 / ℓ)) ∈ E} =
    ∫⁻ m in {m | (fun s : Fin (r + 1) => rankFamily (θ + 3 / 2)
      (fun cy : dualBallCycles m.toRootedMap s.val => (cy.val.ncard : ℝ) / 2 / ℓ)) ∈ E},
      heightLikelihood q γ ℓ r m ∂boltzmannLaw q ℓ := by
  let P (m : BMap) (s : Fin (r + 1)) := rankFamily (θ + 3 / 2)
    (fun cy : dualBallCycles m.toRootedMap s.val => (cy.val.ncard : ℝ) / 2 / ℓ)
  let J := {a : SettledHistory ℓ r | P (Quotient.out a.representative.val) ∈ E}
  let S := ⋃ a : J, a.val.event
  have hEq {ν : Measure BMap}
      (h : ∀ᵐ m ∂ν, HasFiniteApproximants m ∧ m.perimeter = 2 * ℓ) :
      {m | P m ∈ E} =ᵐ[ν] S := h.mono fun m hm => by
    obtain ⟨a, ha⟩ := exists_mem_settledHistory hm.1 hm.2 r
    have H (b : SettledHistory ℓ r) (hb : m ∈ b.event) :
        P (Quotient.out b.representative.val) = P m := by
      let v : BMap := Quotient.out b.representative.val
      let : Finite v.Dart := allMapClasses_out_finite _
      have hv : v ∈ b.event := b.event_eq ▸
        (show v ∈ InfBoltzmann.historyEvent layerAlgorithm b.val.1 b.representative from
          same_refl (layerAlgorithm.explore v b.val.1))
      funext s
      exact b.rank_dualBall_eq (finite_hasFiniteApproximants v) hm.1 hv hb (by omega) _
    apply propext
    change P m ∈ E ↔ m ∈ S
    constructor
    · intro he
      exact mem_iUnion.mpr ⟨⟨a, (show P (Quotient.out a.representative.val) ∈ E by rw [H a ha]; exact he)⟩, ha⟩
    · intro he
      obtain ⟨b, hb⟩ := mem_iUnion.mp he
      have Hmem := b.property
      change P (Quotient.out b.val.representative.val) ∈ E at Hmem
      rwa [H b.val hb] at Hmem
  have hμ := hEq ((P64.ae_finiteDart_perimeter_boltzmannLaw q ℓ).mono fun m hm =>
    let _ := hm.1; ⟨finite_hasFiniteApproximants m, hm.2⟩)
  have hν := hEq ((ae_hasFiniteApproximants hU).and
    (P66.ae_perimeter_infiniteBoltzmann hq layerAlgorithm hℓ hU))
  change U {m | P m ∈ E} = ∫⁻ m in {m | P m ∈ E}, heightLikelihood q γ ℓ r m ∂boltzmannLaw q ℓ
  rw [measure_congr hν, Measure.restrict_congr_set hμ]
  exact infiniteBoltzmann_measure_settledHistory_iUnion hq hU J


/-- The finite-height density, in the nonnegative real codomain
used for weak convergence of the likelihoods. -/
theorem exists_heightDensity {q : ℕ → NNReal} {γ : ℝ} (ℓ r : ℕ) :
    ∃ D : BMap → NNReal, Measurable D ∧
      (fun m => (D m : ℝ≥0∞)) =ᵐ[boltzmannLaw q ℓ] heightLikelihood q γ ℓ r := by
  have hm := aemeasurable_heightLikelihood (q := q) (γ := γ)
    ((P64.ae_finiteDart_perimeter_boltzmannLaw q ℓ).mono fun m hm =>
      let _ := hm.1; ⟨finite_hasFiniteApproximants m, hm.2⟩) r
  let M := hm.ennreal_toNNReal
  refine ⟨M.mk _, M.measurable_mk, ?_⟩
  filter_upwards [M.ae_eq_mk] with m he
  rw [← he, ENNReal.coe_toNNReal]
  unfold heightLikelihood
  split
  · exact ENNReal.ofReal_ne_top
  · exact ENNReal.zero_ne_top

/-- Weak convergence of the finite-height likelihood with its mean
preserved transfers uniformly small stopped-history events to the
infinite maps. The heights can vary with the starting perimeter. -/
theorem eventually_infiniteBoltzmann_settledHistory_small
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (r : ℕ → ℕ) (U : ℕ → Measure BMap) (hU : ∀ n, IsInfiniteBoltzmann q (n + 1) (U n))
    (D : ℕ → BMap → NNReal) (hm : ∀ n, Measurable (D n))
    (hD : ∀ n, (fun m => (D n m : ℝ≥0∞)) =ᵐ[boltzmannLaw q (n + 1)]
      heightLikelihood q γ (n + 1) (r n))
    (Q : ℕ → ProbabilityMeasure NNReal)
    (hQ : ∀ n, (Q n : Measure NNReal) = (boltzmannLaw q (n + 1)).map (D n))
    (R : ProbabilityMeasure NNReal) (hR : Tendsto Q atTop (nhds R))
    (hmean : (∫⁻ w : NNReal, (w : ℝ≥0∞) ∂(R : Measure NNReal)) = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ᶠ n in atTop, ∀ J : Set (SettledHistory (n + 1) (r n)),
      boltzmannLaw q (n + 1) (⋃ a : J, a.val.event) ≤ δ →
        U n (⋃ a : J, a.val.event) < ENNReal.ofReal ε := by
  have hDM (n : ℕ) : (∫⁻ w, (D n w : ℝ≥0∞) ∂boltzmannLaw q (n + 1)) = 1 :=
    (lintegral_congr_ae (hD n)).trans (lintegral_heightLikelihood_eq_one hq
      (Nat.succ_pos n) (r n) (hU n))
  obtain ⟨δ, hδ, ht⟩ := eventually_withDensity_small_of_small
    (fun n => boltzmannLaw q (n + 1)) D hm hDM Q hQ R hR hmean hε
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [ht] with n hn J hJ
  let S := ⋃ a : J, a.val.event
  have hS : MeasurableSet S := MeasurableSet.iUnion fun a => a.val.measurableSet_event
  have he : U n S =
      ((boltzmannLaw q (n + 1)).withDensity (fun w => (D n w : ℝ≥0∞))) S := by
    rw [withDensity_congr_ae (hD n), withDensity_apply _ hS]
    exact infiniteBoltzmann_measure_settledHistory_iUnion hq (hU n) J
  exact he.trans_lt (hn S hJ)

/-- Upper-root tilting preserves vanishing probabilities for events
observable up to a fixed height. -/
theorem tendsto_upperTilt_measure_popEvent_zero
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {ω α : ℝ} (hc : c.IsAdmissible ω) (hα : α ≤ 0) (hξ : IsCellDriving c ξ ζ μ)
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsTiltedLaw α 1 ξ ζ μ ω P)
    (t : ℝ≥0) (A : ℕ → Set Ω)
    (hA : ∀ k, MeasurableSet[enrichedFiltration α 1 ξ ζ t] (A k))
    (hzero : Tendsto (fun k => μ (A k)) atTop (nhds 0)) :
    Tendsto (fun k => P (Prod.fst ⁻¹' A k)) atTop (nhds 0) := by
  have hint : (∫⁻ w, popSum α 1 (ξ w) (ζ w) ω t ∂μ) ≠ ⊤ := by
    rw [N28.lintegral_upperRootPop_eq hc zero_lt_one hα hξ]
    exact ENNReal.ofReal_ne_top
  apply tendsto_order.mpr
  refine ⟨fun _ h => (not_lt_of_ge bot_le h).elim, fun e he => ?_⟩
  obtain ⟨d, hd, h⟩ := exists_pos_setLIntegral_lt_of_measure_lt hint he.ne'
  filter_upwards [hzero.eventually_lt_const hd] with k hk
  have H := N28.tilted_measure_popEvent hc zero_lt_one hα hξ hP t (hA k)
  rw [Real.one_rpow, ENNReal.ofReal_one, one_mul] at H
  exact H.trans_lt (h (A k) hk)

end GrowthFragmentationMartingales.T68R
