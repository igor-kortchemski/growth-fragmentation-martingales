/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.Projection
public import GrowthFragmentationMartingales.Proofs.T68R.HeightDensity
public import GrowthFragmentationMartingales.Proofs.T68R.MapDepthTransfer
public import GrowthFragmentationMartingales.Proofs.T68I.Stopping

/-!
Project the normalized volume onto the actual layer history. First identify
the full volume bias and the projection on each first-settled cylinder.
Later settled histories refine the earlier cylinders and preserve their
density integrals. These cylinders carry the entire ranked prefix.
-/

@[expose] public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68P

open T68 T68R P63

/-- The normalized terminal vertex count. -/
noncomputable def volumeDensity (q : ℕ → NNReal) (γ : ℝ) (ℓ : ℕ) (m : BMap) : ℝ≥0∞ :=
  (ENNReal.ofReal (fDown q γ ℓ))⁻¹ * (Nat.card m.Vertex : ℝ≥0∞)

theorem measurable_volumeDensity (q : ℕ → NNReal) (γ : ℝ) (ℓ : ℕ) :
    Measurable (volumeDensity q γ ℓ) :=
  measurable_const.mul ((measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp
    P64.measurable_card_vertex)

theorem map_pointed_eq_withDensity_volume {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (pointedBoltzmannLaw q ℓ).map PMap.map =
      (boltzmannLaw q ℓ).withDensity (volumeDensity q γ ℓ) := by
  have hm : Measurable PMap.map := fun _ _ => trivial
  have hcard : Measurable (fun m : BMap => (Nat.card m.Vertex : ℝ≥0∞)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp P64.measurable_card_vertex
  have ha := ENNReal.ofReal_pos.mpr (fDown_pos hq hℓ)
  ext S hS
  rw [Measure.map_apply hm hS, withDensity_apply _ hS]
  change _ = ∫⁻ m in S, (ENNReal.ofReal (fDown q γ ℓ))⁻¹ * (Nat.card m.Vertex : ℝ≥0∞)
    ∂boltzmannLaw q ℓ
  rw [lintegral_const_mul _ hcard, P64.lintegral_card_vertex_eq_pointed hq hℓ hS,
    ← mul_assoc, ENNReal.inv_mul_cancel ha.ne' ENNReal.ofReal_ne_top, one_mul]
  rfl

/-- The normalized volume prediction recorded when the layer first settles. -/
noncomputable def settledAreaDensity (q : ℕ → NNReal) (γ : ℝ) (ℓ r : ℕ) (m : BMap) : ℝ≥0∞ :=
  if h : ∃ n, FirstSettled m r n then areaDensity q γ ℓ layerAlgorithm (Nat.find h) m else 0

theorem settledAreaDensity_of_firstSettled {q : ℕ → NNReal} {γ : ℝ} {ℓ r n : ℕ}
    {m : BMap} (hn : FirstSettled m r n) :
    settledAreaDensity q γ ℓ r m = areaDensity q γ ℓ layerAlgorithm n m := by
  let h : ∃ j, FirstSettled m r j := ⟨n, hn⟩
  rw [settledAreaDensity, dite_eq_left h, firstSettled_unique (Nat.find_spec h) hn]

private theorem settledHistory_mem_filtration {ℓ r : ℕ} (a : SettledHistory ℓ r) :
    MeasurableSet[layerAlgorithm.filtration a.val.1] a.event := by
  let : Finite (Quotient.out a.representative.val).Dart := allMapClasses_out_finite _
  rw [← a.event_eq]
  exact P64.measurableSet_filtration_explore layerAlgorithm _ _

private theorem ae_ordinary_mem_settledHistory (q : ℕ → NNReal) (ℓ r : ℕ) :
    ∀ᵐ m ∂boltzmannLaw q ℓ, ∃ a : SettledHistory ℓ r, m ∈ a.event := by
  filter_upwards [P64.ae_finiteDart_perimeter_boltzmannLaw q ℓ] with m ⟨hm, hp⟩
  let _ := hm
  exact exists_mem_settledHistory (finite_hasFiniteApproximants m) hp r

theorem aemeasurable_settledAreaDensity (q : ℕ → NNReal) (γ : ℝ) (ℓ r : ℕ) :
    AEMeasurable (settledAreaDensity q γ ℓ r) (boltzmannLaw q ℓ) := by
  let F (a : SettledHistory ℓ r) : BMap → ℝ≥0∞ :=
    a.event.indicator (areaDensity q γ ℓ layerAlgorithm a.val.1)
  refine ⟨fun m => ∑' a, F a m, Measurable.tsum (fun a =>
    (measurable_areaDensity q γ ℓ layerAlgorithm a.val.1).indicator a.measurableSet_event), ?_⟩
  filter_upwards [ae_ordinary_mem_settledHistory q ℓ r] with m ⟨a, ha⟩
  have hsingle (b : SettledHistory ℓ r) (hb : b ≠ a) : F b m = 0 :=
    Set.indicator_of_notMem
      (fun h => Set.disjoint_left.mp (settledHistory_pairwise_disjoint ℓ r hb) h ha) _
  rw [tsum_eq_single a hsingle, settledAreaDensity_of_firstSettled (a.property m ha)]
  exact (Set.indicator_of_mem ha _).symm

/-- The exact pointed density on a union of cylinders at the settled layer. -/
theorem pointed_measure_settledHistory_iUnion {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ r : ℕ} (hℓ : 0 < ℓ) (J : Set (SettledHistory ℓ r)) :
    pointedBoltzmannLaw q ℓ (PMap.map ⁻¹' (⋃ a : J, a.val.event)) =
      ∫⁻ m in ⋃ a : J, a.val.event, settledAreaDensity q γ ℓ r m ∂boltzmannLaw q ℓ := by
  have hm : Measurable PMap.map := fun _ _ => trivial
  have hmeas (a : J) : MeasurableSet a.val.event := a.val.measurableSet_event
  have hdis : Pairwise (fun a b : J => Disjoint a.val.event b.val.event) :=
    fun a b hab => settledHistory_pairwise_disjoint ℓ r (fun h => hab (Subtype.ext h))
  rw [preimage_iUnion,
    measure_iUnion (fun _ _ hab => (hdis hab).preimage _) (fun a => hm (hmeas a)),
    lintegral_iUnion hmeas hdis]
  apply tsum_congr
  intro a
  refine (pointed_measure_history_event hq hℓ layerAlgorithm a.val.val.1
    (settledHistory_mem_filtration a.val)).trans ?_
  apply setLIntegral_congr_fun (hmeas a)
  intro m hm
  exact (settledAreaDensity_of_firstSettled (a.val.property m hm)).symm

private theorem settledHistory_subset_of_inter {ℓ r s : ℕ} (hrs : r ≤ s)
    (a : SettledHistory ℓ r) (b : SettledHistory ℓ s) {m : BMap}
    (ha : m ∈ a.event) (hb : m ∈ b.event) : b.event ⊆ a.event := by
  let A := layerAlgorithm
  let v : BMap := Quotient.out b.representative.val
  let : Finite v.Dart := allMapClasses_out_finite _
  let u : BMap := Quotient.out a.representative.val
  have hv : (A.explore v b.val.1).Same (A.explore m b.val.1) :=
    show m ∈ InfBoltzmann.historyEvent A b.val.1 b.representative from b.event_eq.symm ▸ hb
  have hu : (A.explore u a.val.1).Same (A.explore m a.val.1) :=
    show m ∈ InfBoltzmann.historyEvent A a.val.1 a.representative from a.event_eq.symm ▸ ha
  have hij : a.val.1 ≤ b.val.1 := by
    by_contra! h
    apply (a.property m ha).2 _ h
    intro c hc d hd
    exact (WithTop.coe_le_coe.mpr hrs).trans ((b.property m hb).1 c hc d hd)
  have he (w : BMap) (i : ℕ) := valid_of_edgeReachable (perimeter_pos w) (explore_reachable A w i)
  have hvm := P64.explore_same_of_le A hij hv
  intro z hz
  have hvz : (A.explore v b.val.1).Same (A.explore z b.val.1) :=
    show z ∈ InfBoltzmann.historyEvent A b.val.1 b.representative from b.event_eq.symm ▸ hz
  rw [← a.event_eq]
  exact same_trans (he u _) (same_trans (he u _) hu
    (same_symm (he v _) (he m _) hvm)) (P64.explore_same_of_le A hij hvz)

/-- The tower identity at two settled layer horizons, expressed on a union
of the earlier cylinders. The later layer may explore the earlier holes. -/
theorem setLIntegral_settledAreaDensity_tower {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ r s : ℕ} (hℓ : 0 < ℓ) (hrs : r ≤ s)
    (J : Set (SettledHistory ℓ r)) :
    (∫⁻ m in ⋃ a : J, a.val.event, settledAreaDensity q γ ℓ s m ∂boltzmannLaw q ℓ) =
      ∫⁻ m in ⋃ a : J, a.val.event, settledAreaDensity q γ ℓ r m ∂boltzmannLaw q ℓ := by
  let S := ⋃ a : J, a.val.event
  let K := {b : SettledHistory ℓ s | b.event ⊆ S}
  let U := ⋃ b : K, b.val.event
  have hsub : U ⊆ S := iUnion_subset fun b => b.property
  have he {μ : Measure BMap} (hs : ∀ᵐ m ∂μ, ∃ b : SettledHistory ℓ s, m ∈ b.event) :
      S =ᵐ[μ] U := hs.mono fun m ⟨b, hb⟩ => by
    apply propext
    constructor
    · intro hm
      obtain ⟨a, ha⟩ := mem_iUnion.mp hm
      have h := (settledHistory_subset_of_inter hrs a.val b ha hb).trans (subset_iUnion (fun x : J => x.val.event) a)
      exact mem_iUnion.mpr ⟨⟨b, h⟩, hb⟩
    · exact fun hz => hsub hz
  have hμ := he (ae_ordinary_mem_settledHistory q ℓ s)
  have hs : ∀ᵐ m ∂(pointedBoltzmannLaw q ℓ).map PMap.map,
      ∃ b : SettledHistory ℓ s, m ∈ b.event := by
    rw [map_pointed_eq_withDensity_volume hq hℓ]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_ordinary_mem_settledHistory q ℓ s)
  have hν := he hs
  have hm : Measurable PMap.map := fun _ _ => trivial
  have hS : MeasurableSet S := MeasurableSet.iUnion fun a => a.val.measurableSet_event
  have hU : MeasurableSet U := MeasurableSet.iUnion fun b => b.val.measurableSet_event
  have hmass : pointedBoltzmannLaw q ℓ (PMap.map ⁻¹' S) =
      pointedBoltzmannLaw q ℓ (PMap.map ⁻¹' U) := by
    rw [← Measure.map_apply hm hS, ← Measure.map_apply hm hU, measure_congr hν]
  calc
    (∫⁻ m in S, settledAreaDensity q γ ℓ s m ∂boltzmannLaw q ℓ) =
        ∫⁻ m in U, settledAreaDensity q γ ℓ s m ∂boltzmannLaw q ℓ :=
      setLIntegral_congr hμ
    _ = pointedBoltzmannLaw q ℓ (PMap.map ⁻¹' U) :=
      (pointed_measure_settledHistory_iUnion hq hℓ K).symm
    _ = pointedBoltzmannLaw q ℓ (PMap.map ⁻¹' S) := hmass.symm
    _ = _ := pointed_measure_settledHistory_iUnion hq hℓ J

/-- Every readout of an earlier layer has the exact pointed pushforward
when weighted by the volume prediction at any later settled layer. -/
theorem map_pointed_eq_map_settledAreaDensity {E : Type*} [MeasurableSpace E]
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) {ℓ r s : ℕ}
    (hℓ : 0 < ℓ) (hrs : r ≤ s) (F : BMap → E)
    (hF : ∀ (a : SettledHistory ℓ r) ⦃m w⦄, m ∈ a.event → w ∈ a.event → F m = F w)
    (hm : AEMeasurable F (boltzmannLaw q ℓ)) :
    (pointedBoltzmannLaw q ℓ).map (F ∘ PMap.map) =
      ((boltzmannLaw q ℓ).withDensity (settledAreaDensity q γ ℓ s)).map F := by
  let μ := boltzmannLaw q ℓ
  let ν := (pointedBoltzmannLaw q ℓ).map PMap.map
  have hν : ν ≪ μ := by
    dsimp only [ν]
    rw [map_pointed_eq_withDensity_volume hq hℓ]
    exact withDensity_absolutelyContinuous _ _
  have hp : Measurable PMap.map := fun _ _ => trivial
  rw [← AEMeasurable.map_map_of_aemeasurable (hm.mono_ac hν) hp.aemeasurable]
  ext S hS
  let J := {a : SettledHistory ℓ r | F (Quotient.out a.representative.val) ∈ S}
  let B := ⋃ a : J, a.val.event
  have hB : MeasurableSet B := MeasurableSet.iUnion fun a => a.val.measurableSet_event
  have he : F ⁻¹' S =ᵐ[μ] B := by
    filter_upwards [ae_ordinary_mem_settledHistory q ℓ r] with m ⟨a, ha⟩
    have H (b : SettledHistory ℓ r) (hb : m ∈ b.event) :
        F (Quotient.out b.representative.val) = F m := by
      apply hF b _ hb
      rw [← b.event_eq]
      exact same_refl _
    apply propext
    constructor
    · intro hm
      refine mem_iUnion.mpr ⟨⟨a, ?_⟩, ha⟩
      change F (Quotient.out a.representative.val) ∈ S
      rwa [H a ha]
    · intro hb
      obtain ⟨b, hb⟩ := mem_iUnion.mp hb
      change F m ∈ S
      rw [← H b.val hb]
      exact b.property
  rw [Measure.map_apply_of_aemeasurable (hm.mono_ac hν) hS,
    Measure.map_apply_of_aemeasurable (hm.mono_ac (withDensity_absolutelyContinuous _ _)) hS,
    withDensity_apply₀ _ (hm.nullMeasurable hS), measure_congr (hν.ae_le he),
    setLIntegral_congr he, setLIntegral_settledAreaDensity_tower hq hℓ hrs J,
    ← pointed_measure_settledHistory_iUnion hq hℓ J]
  exact Measure.map_apply hp hB

/-- The finite-depth binary readout up to a fixed time is carried by the
same layer history as its volume projection. The projection can be updated
at any later layer without changing the law of this prefix. -/
theorem map_pointed_stop_binary_eq_map_settledAreaDensity
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) {ℓ : ℕ}
    (hℓ : 0 < ℓ) (K D : ℕ) (T : ℝ≥0) {s : ℕ}
    (hs : ⌊(ℓ : ℝ) ^ (θ - 1) * (T : ℝ)⌋₊ ≤ s) :
    let F (m : BMap) := CadlagPath.ofFun (T68I.stop T
      (fun t (a : cutoffAddresses D) => retainedLabelPathAt θ K ℓ m t a.val))
    (pointedBoltzmannLaw q ℓ).map (F ∘ PMap.map) =
      ((boltzmannLaw q ℓ).withDensity (settledAreaDensity q γ ℓ s)).map F := by
  intro F
  apply map_pointed_eq_map_settledAreaDensity hq hℓ hs F
  · intro a m w hm hw
    change CadlagPath.ofFun _ = CadlagPath.ofFun _
    apply congrArg CadlagPath.ofFun
    funext t u
    apply a.retainedLabelAt_eq hm hw
    apply Nat.floor_mono
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (min_le_right t T))
      (Real.rpow_nonneg (Nat.cast_nonneg ℓ) _)
  · apply (T68I.aePath_stop _ T).aemeasurable_ofFun
    apply aePath_retainedLabelPathAt_finite _ θ K
    filter_upwards [P64.ae_finiteDart_perimeter_boltzmannLaw q ℓ] with m ⟨hm, hp⟩
    let _ := hm
    exact ⟨finite_hasFiniteApproximants m, hp⟩

end GrowthFragmentationMartingales.T68P
