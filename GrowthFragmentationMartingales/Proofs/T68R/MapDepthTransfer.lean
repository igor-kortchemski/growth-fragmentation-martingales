/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.MapDepth
public import GrowthFragmentationMartingales.Proofs.T68R.InfiniteTransfer

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68R

open T68

/-- The pointed law inherits the ordinary depth bound by uniform absolute
continuity on events of the underlying map. -/
theorem tendsto_pointed_retainedDepthAt_tail {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (hθ : 1 < θ) (K : ℕ → ℕ) {k : ℕ}
    (hK : ∀ᶠ n in atTop, (n + 1) / (k + 1) ≤ K (n + 1)) (T : ℝ≥0) :
    Tendsto (fun D : ℕ => limsup (fun n => pointedBoltzmannLaw q (n + 1)
      {p | ∃ u : List Bool, D < u.length ∧ ∃ t ≤ T,
        0 < retainedLabelPathAt θ (K (n + 1)) (n + 1) p.map t u}) atTop) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ h => (not_lt_of_ge bot_le h).elim, fun e he => ?_⟩
  obtain ⟨a, ha, hae⟩ := exists_between he
  have hat := ne_top_of_lt hae
  obtain ⟨δ, hδ, htransfer⟩ :=
    eventually_pointedBoltzmann_small_of_ordinary_small hq (ENNReal.toReal_pos ha.ne' hat)
  filter_upwards [(tendsto_ordinary_retainedDepthAt_tail hq hθ K hK T).eventually_lt_const hδ] with D hD
  refine (limsup_le_of_le isCobounded_le_of_bot ?_).trans_lt hae
  filter_upwards [htransfer, eventually_lt_of_limsup_lt hD] with n hn hn'
  rw [← ENNReal.ofReal_toReal hat]
  exact (hn _ hn'.le).le

/-- The pointed depth bound at a reciprocal cutoff. -/
theorem tendsto_pointed_retainedDepth_tail {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (hθ : 1 < θ) (k : ℕ) (T : ℝ≥0) :
    Tendsto (fun D : ℕ => limsup (fun n => pointedBoltzmannLaw q (n + 1)
      {p | ∃ u : List Bool, D < u.length ∧ ∃ t ≤ T,
        0 < retainedLabelPath θ k (n + 1) p.map t u}) atTop) atTop (𝓝 0) :=
  tendsto_pointed_retainedDepthAt_tail hq hθ (fun ℓ => ℓ / (k + 1)) (Eventually.of_forall fun _ => le_rfl) T

/-- The settled history determines each earlier address value. -/
theorem SettledHistory.retainedLabelAt_eq {ℓ r s : ℕ} (a : SettledHistory ℓ r)
    {m w : BMap} (hma : m ∈ a.event) (hwa : w ∈ a.event) (hs : s ≤ r)
    (cutoff : ℕ) (u : List Bool) :
    retainedLabelAt ℓ cutoff s m u = retainedLabelAt ℓ cutoff s w u := by
  let v : BMap := Quotient.out a.representative.val
  let : Finite v.Dart := allMapClasses_out_finite _
  let n := a.val.1
  have hva : v ∈ a.event := a.event_eq ▸
    (show v ∈ InfBoltzmann.historyEvent layerAlgorithm n a.representative from
      same_refl (layerAlgorithm.explore v n))
  have hs' : LayerSettled s (layerAlgorithm.explore v n) :=
    fun c hc d hd => (WithTop.coe_le_coe.mpr hs).trans ((a.property v hva).1 c hc d hd)
  have hb : ∃ j, LayerSettled s (layerAlgorithm.explore v j) := ⟨n, hs'⟩
  let i := Nat.find hb
  have hi : FirstSettled v s i := ⟨Nat.find_spec hb, fun j hj => Nat.find_min hb hj⟩
  have hin : i ≤ n := Nat.find_min' hb hs'
  have H (z : BMap) (hz : z ∈ a.event) :
      retainedLabelAt ℓ cutoff s v u = retainedLabelAt ℓ cutoff s z u := by
    obtain ⟨f, hf⟩ : (layerAlgorithm.explore v n).Same (layerAlgorithm.explore z n) :=
      show z ∈ InfBoltzmann.historyEvent layerAlgorithm n a.representative from a.event_eq.symm ▸ hz
    exact retainedLabelAt_eq_of_same hi ⟨f, finite_history_prefix_iso layerAlgorithm hin hf⟩ ℓ cutoff u
  exact (H m hma).symm.trans (H w hwa)

/-- The retained depth event up to a radius is read from the first
settled history at any larger radius. -/
theorem exists_settledHistory_deep_retainedAt (θ : ℝ) (cutoff ℓ D : ℕ)
    {T T' : ℝ≥0} (hT : T ≤ T') :
    let r := ⌊(ℓ : ℝ) ^ (θ - 1) * T'⌋₊
    ∃ J : Set (SettledHistory ℓ r), ∀ μ : Measure BMap,
      (∀ᵐ m ∂μ, HasFiniteApproximants m ∧ m.perimeter = 2 * ℓ) →
      {m | ∃ u : List Bool, D < u.length ∧ ∃ t ≤ T, 0 < retainedLabelPathAt θ cutoff ℓ m t u}
        =ᵐ[μ] ⋃ a : J, a.val.event := by
  intro r
  let E := {m | ∃ u : List Bool, D < u.length ∧ ∃ t ≤ T, 0 < retainedLabelPathAt θ cutoff ℓ m t u}
  let J := {a : SettledHistory ℓ r | Quotient.out a.representative.val ∈ E}
  refine ⟨J, fun μ hm => hm.mono fun m ⟨hm, hp⟩ => ?_⟩
  obtain ⟨a, ha⟩ := exists_mem_settledHistory hm hp r
  have H (b : SettledHistory ℓ r) (hb : m ∈ b.event) :
      Quotient.out b.representative.val ∈ E ↔ m ∈ E := by
    let v : BMap := Quotient.out b.representative.val
    have hv : v ∈ b.event := b.event_eq ▸
      (show v ∈ InfBoltzmann.historyEvent layerAlgorithm b.val.1 b.representative from
        same_refl (layerAlgorithm.explore v b.val.1))
    have he (t : ℝ≥0) (ht : t ≤ T) (u : List Bool) :
        retainedLabelPathAt θ cutoff ℓ v t u = retainedLabelPathAt θ cutoff ℓ m t u := by
      have hs : ⌊(ℓ : ℝ) ^ (θ - 1) * t⌋₊ ≤ r := Nat.floor_mono (mul_le_mul_of_nonneg_left
        (NNReal.coe_le_coe.mpr (ht.trans hT)) (Real.rpow_nonneg (Nat.cast_nonneg ℓ) _))
      exact b.retainedLabelAt_eq hv hb hs _ u
    exact ⟨fun ⟨u, hu, t, ht, h⟩ => ⟨u, hu, t, ht, (he t ht u) ▸ h⟩,
      fun ⟨u, hu, t, ht, h⟩ => ⟨u, hu, t, ht, (he t ht u).symm ▸ h⟩⟩
  apply propext
  change m ∈ E ↔ m ∈ ⋃ a : J, a.val.event
  constructor
  · intro hm
    exact mem_iUnion.mpr ⟨⟨a, (H a ha).mpr hm⟩, ha⟩
  · intro h
    obtain ⟨b, hb⟩ := mem_iUnion.mp h
    exact (H b.val hb).mp b.property

/-- The settled history events at reciprocal cutoffs. -/
theorem exists_settledHistory_deep_retained (θ : ℝ) (k ℓ D : ℕ)
    {T T' : ℝ≥0} (hT : T ≤ T') :
    let r := ⌊(ℓ : ℝ) ^ (θ - 1) * T'⌋₊
    ∃ J : Set (SettledHistory ℓ r), ∀ μ : Measure BMap,
      (∀ᵐ m ∂μ, HasFiniteApproximants m ∧ m.perimeter = 2 * ℓ) →
      {m | ∃ u : List Bool, D < u.length ∧ ∃ t ≤ T, 0 < retainedLabelPath θ k ℓ m t u}
        =ᵐ[μ] ⋃ a : J, a.val.event :=
  exists_settledHistory_deep_retainedAt θ (ℓ / (k + 1)) ℓ D hT

/-- Once the ordinary ranked limit is available, the infinite law inherits
retained-depth tightness by the settled-history likelihood. -/
theorem tendsto_infinite_retainedDepthAt_tail_of_ordinary
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} (hξ : IsCellDriving cL ξ ζ ν)
    (hOrd : TendstoInLaw atTop (boltzmannLaw q) (rankedBallPath θ) ν (rankedCellPath q c γ θ ξ ζ))
    (U : ℕ → Measure BMap) (hU : ∀ ℓ, 1 ≤ ℓ → IsInfiniteBoltzmann q ℓ (U ℓ))
    (K : ℕ → ℕ) {k : ℕ}
    (hK : ∀ᶠ n in atTop, (n + 1) / (k + 1) ≤ K (n + 1)) (T : ℝ≥0) :
    Tendsto (fun D : ℕ => limsup (fun n => U (n + 1)
      {m | ∃ u : List Bool, D < u.length ∧ ∃ t ≤ T, 0 < retainedLabelPathAt θ (K (n + 1)) (n + 1) m t u})
      atTop) atTop (𝓝 0) := by
  let : IsProbabilityMeasure ν := (hξ.isDriver []).isProbabilityMeasure
  obtain ⟨T', hT, hcont⟩ := exists_aeContinuousAt_ge hOrd.aePath_limit T
  let r (n : ℕ) := ⌊((n + 1 : ℕ) : ℝ) ^ (θ - 1) * T'⌋₊
  obtain ⟨L, Q, R, hm, hL', hQ, hRV, hR⟩ := exists_heightDensity_law_tendsto hq hOrd hcont
  have hp : 1 ≤ θ + 3 / 2 := by linarith
  have hmV : AEMeasurable (fun w => rankedPower (θ + 3 / 2) (rankedCellPath q c γ θ ξ ζ w T')) ν :=
    (continuous_rankedPower _ (zero_le_one.trans hp)).measurable.comp_aemeasurable (hOrd.aePath_limit.1 T')
  have hmean : (∫⁻ w : NNReal, (w : ℝ≥0∞) ∂(R : Measure NNReal)) = 1 := by
    rw [hRV, lintegral_map' measurable_coe_nnreal_ennreal.aemeasurable hmV]
    exact lintegral_rankedCellPower_eq_one hq hθ hL hξ T'
  choose J hJ using fun D n : ℕ => exists_settledHistory_deep_retainedAt θ (K (n + 1)) (n + 1) D hT
  have hord (D n : ℕ) := hJ D n (boltzmannLaw q (n + 1))
    ((P64.ae_finiteDart_perimeter_boltzmannLaw q (n + 1)).mono fun m hm =>
      let _ := hm.1; ⟨P63.finite_hasFiniteApproximants m, hm.2⟩)
  have hinf (D n : ℕ) := hJ D n (U (n + 1))
    ((P63.ae_hasFiniteApproximants (hU _ (Nat.succ_pos n))).and
      (P66.ae_perimeter_infiniteBoltzmann hq layerAlgorithm (Nat.succ_pos n) (hU _ (Nat.succ_pos n))))
  have H := tendsto_infiniteBoltzmann_settledHistory_error hq r (fun n => U (n + 1))
    (fun n => hU _ (Nat.succ_pos n)) L hm hL' Q hQ R hR hmean J (by
      simp_rw [← measure_congr (hord _ _)]
      exact tendsto_ordinary_retainedDepthAt_tail hq hθ K hK T)
  simpa only [← measure_congr (hinf _ _)] using H

/-- The infinite depth bound at a reciprocal cutoff. -/
theorem tendsto_infinite_retainedDepth_tail_of_ordinary
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} (hξ : IsCellDriving cL ξ ζ ν)
    (hOrd : TendstoInLaw atTop (boltzmannLaw q) (rankedBallPath θ) ν (rankedCellPath q c γ θ ξ ζ))
    (U : ℕ → Measure BMap) (hU : ∀ ℓ, 1 ≤ ℓ → IsInfiniteBoltzmann q ℓ (U ℓ))
    (k : ℕ) (T : ℝ≥0) :
    Tendsto (fun D : ℕ => limsup (fun n => U (n + 1)
      {m | ∃ u : List Bool, D < u.length ∧ ∃ t ≤ T, 0 < retainedLabelPath θ k (n + 1) m t u})
      atTop) atTop (𝓝 0) :=
  tendsto_infinite_retainedDepthAt_tail_of_ordinary hq hθ hL hξ hOrd U hU
    (fun ℓ => ℓ / (k + 1)) (Eventually.of_forall fun _ => le_rfl) T

end GrowthFragmentationMartingales.T68R
