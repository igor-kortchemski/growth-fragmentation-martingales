/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.CutoffReplay

/-!
Project the pointed law onto the halted cutoff history. The exact
binary replay makes the whole finite-depth readout a test of this
history. The volume prediction on it still includes the contribution
from every frozen hole.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68P

open T68 T68R P63

/-- The area prediction at the first halt of the small-hole cutoff. -/
noncomputable def cutoffHaltAreaDensity (q : ℕ → NNReal) (γ : ℝ) (ℓ K : ℕ) (m : BMap) : ℝ≥0∞ :=
  if h : ∃ n, FirstHalt (cutoffLayerAlgorithm K) m n then
    areaDensity q γ ℓ (cutoffLayerAlgorithm K) (Nat.find h) m else 0

theorem cutoffHaltAreaDensity_of_firstHalt {q : ℕ → NNReal} {γ : ℝ} {ℓ K n : ℕ} {m : BMap}
    (hn : FirstHalt (cutoffLayerAlgorithm K) m n) :
    cutoffHaltAreaDensity q γ ℓ K m = areaDensity q γ ℓ (cutoffLayerAlgorithm K) n m := by
  let h : ∃ j, FirstHalt (cutoffLayerAlgorithm K) m j := ⟨n, hn⟩
  rw [cutoffHaltAreaDensity, dite_eq_left h, firstHalt_unique (Nat.find_spec h) hn]

/-- Evaluating the cutoff prediction after its first halt gives the
same density as evaluating it at the halt. -/
theorem cutoffHaltAreaDensity_eq_areaDensity_of_ge {q : ℕ → NNReal} {γ : ℝ} {ℓ K n j : ℕ}
    {m : BMap} (hn : FirstHalt (cutoffLayerAlgorithm K) m n) (hj : n ≤ j) :
    cutoffHaltAreaDensity q γ ℓ K m = areaDensity q γ ℓ (cutoffLayerAlgorithm K) j m := by
  let C := cutoffLayerAlgorithm K
  have H (i : ℕ) (hi : n ≤ i) : C.explore m i = C.explore m n := by
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i _ ih => rw [EdgePeelingAlgorithm.explore, ih, hn.1]
  rw [cutoffHaltAreaDensity_of_firstHalt hn]
  unfold areaDensity EdgePeelingAlgorithm.areaMart
  rw [H j hj]

/-- The nonempty filling returned by a terminal gluing side contributes
its mean volume. A zero half-perimeter represents no filling. -/
@[expose] noncomputable def terminalFillingWeight (q : ℕ → NNReal) (γ : ℝ) (p k : ℕ) : ℝ≥0∞ :=
  if k = 0 then 0 else ENNReal.ofReal (fDown q γ k / fDown q γ p)

/-- A first hit of the cutoff (including absorption) is a first halt of
the cutoff replay. Both terminal gluing sides contribute to its volume
prediction together with any selected earlier frozen holes. -/
theorem sum_add_terminal_le_cutoffHaltAreaDensity
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) {p : ℕ} (hp : 0 < p)
    {m : BMap} [Finite m.Dart] {K N : ℕ}
    (hlarge : ∀ i ≤ N, K < layerAlgorithm.perimLargest m i)
    (hstep : ∀ i < N, layerAlgorithm.perimLargest m i ≤
      layerAlgorithm.perimLargest m (i + 1) + K + 1)
    (hlast : layerAlgorithm.perimLargest m (N + 1) ≤ K)
    {I : Type*} [Fintype I] (w : I ↪ List m.Dart)
    (hw : ∀ i, w i ∈ ((cutoffLayerAlgorithm K).explore m N).holes ∧
      (w i).length / 2 ≤ K) :
    (∑ i, ENNReal.ofReal (fDown q γ ((w i).length / 2) / fDown q γ p)) +
      terminalFillingWeight q γ p (layerAlgorithm.perimLargest m (N + 1)) +
      terminalFillingWeight q γ p (layerAlgorithm.perimLargest m N -
        layerAlgorithm.perimLargest m (N + 1) - 1) ≤ cutoffHaltAreaDensity q γ p K m := by
  let C := cutoffLayerAlgorithm K
  have hK : K < m.boundary.length / 2 := by
    simpa [EdgePeelingAlgorithm.perimLargest, EdgePeelingAlgorithm.distHalfPerim,
      EdgePeelingAlgorithm.distSeq] using hlarge 0 (Nat.zero_le _)
  have hwatch (i : ℕ) (hi : i < N) :=
    exists_watchedPeel_of_retained_perimeter_step (hlarge i hi.le) (hlarge (i + 1) hi) (hstep i hi)
  obtain ⟨l, r, cy, front, back, a, b, hN, hN', hcy, hsmall, ha, hb, hpre, hpost⟩ :=
    cutoff_root_gluing_of_strict_drop hlarge hstep (hlast.trans_lt (hlarge N le_rfl))
  have haK : a ≤ K := (le_max_left a b).trans (hpost ▸ hlast)
  have hbK : b ≤ K := (le_max_right a b).trans (hpost ▸ hlast)
  have hhalt : FirstHalt C m (N + 1) := by
    refine ⟨?_, fun j hj => ?_⟩
    · apply (cutoffLayerAlgorithm_none_iff (explore_reachable C m _) K).mpr
      intro z hz
      change z ∈ ((cutoffLayerAlgorithm K).explore m (N + 1)).holes at hz
      rw [hN'] at hz
      simp only [List.mem_append, List.mem_filter, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      rcases hz with (hz | ⟨hz | hz, _⟩) | hz
      · exact hsmall _ (List.mem_append_left _ hz)
      · rw [hz, ha]
        omega
      · rw [hz, hb]
        omega
      · exact hsmall _ (List.mem_append_right _ hz)
    · obtain ⟨_, z, _, hz, hbig, _⟩ :=
        cutoff_root_frontier_of_single_retained hK hwatch j (Nat.lt_succ_iff.mp hj)
      exact fun he => hbig.not_ge ((cutoffLayerAlgorithm_none_iff (explore_reachable C m _) K).mp
        he z hz)
  have hw' (i : I) : w i ∈ l ++ r := by
    have H := (hw i).1
    rw [hN, List.mem_append, List.mem_cons] at H
    rcases H with h | h | h
    · exact List.mem_append_left _ h
    · exact (hcy.not_ge (h ▸ (hw i).2)).elim
    · exact List.mem_append_right _ h
  let v (k : ℕ) : ℝ := if k = 0 then 0 else fDown q γ k
  let f (z : List m.Dart) : ℝ := fDown q γ (z.length / 2)
  have hf (k : ℕ) : 0 ≤ fDown q γ k := by
    have := hq.2.2.1
    unfold fDown hDown
    positivity
  have hv (k : ℕ) : 0 ≤ v k := by
    by_cases h : k = 0 <;> simp [v, h, hf]
  have hvw (k : ℕ) :
      terminalFillingWeight q γ p k = ENNReal.ofReal (v k / fDown q γ p) := by
    by_cases h : k = 0 <;> simp [terminalFillingWeight, v, h]
  have hside (z : List m.Dart) (k : ℕ) (hz : z.length = 2 * k) :
      (([z].filter (· ≠ [])).map f).sum = v k := by
    have hlen : z.length / 2 = k := by omega
    by_cases h : k = 0
    · have hnil : z = [] := List.length_eq_zero_iff.mp (by omega)
      simp [hnil, v, h]
    · have hnil : z ≠ [] := fun he => h (by simp [he] at hz; omega)
      simp [hnil, v, h, f, hlen]
  have hrw : v (max a b) + v (a + b + 1 - max a b - 1) = v a + v b := by
    rcases le_total a b with h | h
    · rw [max_eq_right h, show a + b + 1 - b - 1 = a by omega, add_comm]
    · rw [max_eq_left h, show a + b + 1 - a - 1 = b by omega]
  have hden := (fDown_pos hq hp).le
  have hsum : (∑ i, f (w i)) ≤ ((l ++ r).map f).sum :=
    sum_le_list_sum _ w hw' f (fun z => hf (z.length / 2))
  rw [cutoffHaltAreaDensity_of_firstHalt hhalt, areaDensity_eq_ofReal hq hp, hpost, hpre,
    hvw, hvw, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (hf _) hden),
    ← Finset.sum_div]
  change ENNReal.ofReal ((∑ i, f (w i)) / fDown q γ p) + _ + _ ≤ _
  rw [← ENNReal.ofReal_add (div_nonneg (Finset.sum_nonneg fun i _ => hf _) hden)
    (div_nonneg (hv _) hden), ← ENNReal.ofReal_add
    (add_nonneg (div_nonneg (Finset.sum_nonneg fun i _ => hf _) hden) (div_nonneg (hv _) hden))
    (div_nonneg (hv _) hden), ← add_div, ← add_div]
  apply ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right _ hden)
  change _ ≤ (internalVertices (C.explore m (N + 1)) : ℝ) +
    (((cutoffLayerAlgorithm K).explore m (N + 1)).holes.map f).sum
  rw [hN', show [front, back] = [front] ++ [back] by rfl, List.filter_append]
  simp only [List.map_append, List.sum_append, hside front a ha, hside back b hb] at hsum ⊢
  have hn : (0 : ℝ) ≤ internalVertices (C.explore m (N + 1)) := Nat.cast_nonneg _
  linarith

/-- The halted volume bound expressed entirely in the raw largest-watch
indices, including the last two sides at the cutoff hit. -/
theorem sum_rootDropWeights_add_terminal_le_cutoffHaltAreaDensity
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) {p : ℕ} (hp : 0 < p)
    {m : BMap} [Finite m.Dart] {K N : ℕ}
    (hlarge : ∀ i ≤ N, K < layerAlgorithm.perimLargest m i)
    (hstep : ∀ i < N, layerAlgorithm.perimLargest m i ≤
      layerAlgorithm.perimLargest m (i + 1) + K + 1)
    (hlast : layerAlgorithm.perimLargest m (N + 1) ≤ K)
    {I : Type*} [Fintype I] (i : I ↪ ℕ) (hi : ∀ j, i j < N)
    (hdrop : ∀ j, layerAlgorithm.perimLargest m (i j + 1) + 1 < layerAlgorithm.perimLargest m (i j)) :
    (∑ j, ENNReal.ofReal (fDown q γ (layerAlgorithm.perimLargest m (i j) -
      layerAlgorithm.perimLargest m (i j + 1) - 1) / fDown q γ p)) +
      terminalFillingWeight q γ p (layerAlgorithm.perimLargest m (N + 1)) +
      terminalFillingWeight q γ p (layerAlgorithm.perimLargest m N -
        layerAlgorithm.perimLargest m (N + 1) - 1) ≤ cutoffHaltAreaDensity q γ p K m := by
  have hK : K < m.boundary.length / 2 := by
    simpa [EdgePeelingAlgorithm.perimLargest, EdgePeelingAlgorithm.distHalfPerim,
      EdgePeelingAlgorithm.distSeq] using hlarge 0 (Nat.zero_le _)
  have hwatch (j : ℕ) (hj : j < N) :=
    exists_watchedPeel_of_retained_perimeter_step (hlarge j hj.le) (hlarge (j + 1) hj) (hstep j hj)
  choose W _ hu using fun j => hwatch (i j) (hi j)
  choose b hb hne using fun j => exists_root_sibling_of_live_drop (W j) (hdrop j)
  have hs (j : I) : (b j).length / 2 ≤ K := le_of_not_gt (fun h => hne j (hu j _ (hb j) h))
  obtain ⟨hinj, hmem⟩ := cutoff_root_discards_injective hK hwatch i hi hi W b hb hs hne
  have he (j : I) : layerAlgorithm.perimLargest m (i j) - layerAlgorithm.perimLargest m (i j + 1) - 1 =
      (b j).length / 2 := by
    have H := root_sibling_halfPerimeter_eq_drop (W j) (hb j) (hne j)
    omega
  simp_rw [he]
  exact sum_add_terminal_le_cutoffHaltAreaDensity hq hp hlarge hstep hlast ⟨b, hinj⟩ (fun j => ⟨hmem j, hs j⟩)

private def haltTestFibre {E : Type*} (ℓ K n : ℕ) (F : BMap → E) (S : Set E) : Set BMap :=
  ⋃ x : {x : allMapClasses ℓ //
      FirstHalt (cutoffLayerAlgorithm K) (Quotient.out x.val) n ∧ F (Quotient.out x.val) ∈ S},
    InfBoltzmann.historyEvent (cutoffLayerAlgorithm K) n x.val

private theorem haltTestFibre_in_filtration {E : Type*} (ℓ K n : ℕ) (F : BMap → E) (S : Set E) :
    MeasurableSet[(cutoffLayerAlgorithm K).filtration n] (haltTestFibre ℓ K n F S) := by
  let : Countable (allMapClasses ℓ) := countable_allMapClasses ℓ
  apply MeasurableSet.iUnion
  intro x
  let : Finite (Quotient.out x.val.val).Dart := allMapClasses_out_finite x.val
  exact P64.measurableSet_filtration_explore _ _ _

private theorem haltTestFibre_firstHalt {E : Type*} {ℓ K n : ℕ} {F : BMap → E} {S : Set E}
    {m : BMap} (hm : m ∈ haltTestFibre ℓ K n F S) : FirstHalt (cutoffLayerAlgorithm K) m n := by
  obtain ⟨x, hx⟩ := mem_iUnion.mp hm
  let : Finite (Quotient.out x.val.val).Dart := allMapClasses_out_finite x.val
  exact (first_halt_iff_of_same hx).mp x.property.1

theorem aemeasurable_cutoffHaltAreaDensity (q : ℕ → NNReal) (γ : ℝ) (ℓ K : ℕ) :
    AEMeasurable (cutoffHaltAreaDensity q γ ℓ K) (boltzmannLaw q ℓ) := by
  let C := cutoffLayerAlgorithm K
  let B (n : ℕ) := haltTestFibre ℓ K n (fun _ => ()) univ
  let D (n : ℕ) := (B n).indicator (areaDensity q γ ℓ C n)
  have hB (n : ℕ) : MeasurableSet (B n) := (C.filtration.le n) _ (haltTestFibre_in_filtration ℓ K n _ _)
  refine ⟨fun m => ∑' n, D n m, Measurable.tsum (fun n =>
    (measurable_areaDensity q γ ℓ C n).indicator (hB n)), ?_⟩
  filter_upwards [P64.ae_exists_positive_class q ℓ, P64.ae_finiteDart_boltzmannLaw q ℓ]
    with m ⟨x, _, hxm⟩ hfin
  let : Finite m.Dart := hfin
  let : Finite (Quotient.out x.val).Dart := allMapClasses_out_finite x
  obtain ⟨i, hi, _⟩ := cutoffLayerAlgorithm_stops m K
  have hex : ∃ j, C.next m (C.explore m j) = none := ⟨i, hi⟩
  let j := Nat.find hex
  have hj : FirstHalt C m j := ⟨Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hs := explore_same_of_finiteIso C hxm j
  have hmem : m ∈ B j := mem_iUnion.mpr
    ⟨⟨x, (first_halt_iff_of_same hs).mpr hj, mem_univ _⟩, hs⟩
  have hzero (n : ℕ) (hne : n ≠ j) : D n m = 0 :=
    Set.indicator_of_notMem
      (fun hm => hne (firstHalt_unique (haltTestFibre_firstHalt hm) hj)) _
  rw [tsum_eq_single j hzero, cutoffHaltAreaDensity_of_firstHalt hj]
  exact (Set.indicator_of_mem hmem _).symm

/-- The full law of a binary readout can be weighted by the halted
area prediction of an exploration that still has the discarded holes. -/
theorem map_pointed_eq_map_cutoffHaltAreaDensity {E : Type*} [MeasurableSpace E]
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (K : ℕ) (F : BMap → E) (hm : AEMeasurable F (boltzmannLaw q ℓ))
    (hF : ∀ {m u : BMap} [Finite m.Dart] [Finite u.Dart] {n},
      FirstHalt (cutoffLayerAlgorithm K) m n →
      ((cutoffLayerAlgorithm K).explore m n).Same ((cutoffLayerAlgorithm K).explore u n) →
      F m = F u) :
    (pointedBoltzmannLaw q ℓ).map (F ∘ PMap.map) =
      ((boltzmannLaw q ℓ).withDensity (cutoffHaltAreaDensity q γ ℓ K)).map F := by
  let C := cutoffLayerAlgorithm K
  let μ := boltzmannLaw q ℓ
  let ν := (pointedBoltzmannLaw q ℓ).map PMap.map
  have hν : ν ≪ μ := by
    dsimp only [ν]
    rw [map_pointed_eq_withDensity_volume hq hℓ]
    exact withDensity_absolutelyContinuous _ _
  have hp : Measurable PMap.map := fun _ _ => trivial
  rw [← AEMeasurable.map_map_of_aemeasurable (hm.mono_ac hν) hp.aemeasurable]
  ext S hS
  let B (n : ℕ) := haltTestFibre ℓ K n F S
  have hB (n : ℕ) : MeasurableSet (B n) := (C.filtration.le n) _ (haltTestFibre_in_filtration ℓ K n F S)
  have he : F ⁻¹' S =ᵐ[μ] ⋃ n, B n := by
    filter_upwards [P64.ae_finiteDart_boltzmannLaw q ℓ,
      P64.ae_exists_positive_class q ℓ] with m hfin ⟨x, _, hxm⟩
    let : Finite m.Dart := hfin
    let v := Quotient.out x.val
    let : Finite v.Dart := allMapClasses_out_finite x
    obtain ⟨i, hi, _⟩ := cutoffLayerAlgorithm_stops m K
    have hex : ∃ j, C.next m (C.explore m j) = none := ⟨i, hi⟩
    let j := Nat.find hex
    have hj : FirstHalt C m j := ⟨Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
    have hs := explore_same_of_finiteIso C hxm j
    have hv := (first_halt_iff_of_same hs).mpr hj
    apply propext
    constructor
    · intro hm
      refine mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨⟨x, hv, ?_⟩, hs⟩⟩
      change F m ∈ S at hm
      change F v ∈ S
      rwa [hF hv hs]
    · intro hu
      obtain ⟨k, hk⟩ := mem_iUnion.mp hu
      obtain ⟨y, hy⟩ := mem_iUnion.mp hk
      let : Finite (Quotient.out y.val.val).Dart := allMapClasses_out_finite y.val
      change F m ∈ S
      rw [← hF y.property.1 hy]
      exact y.property.2
  have hdis : Pairwise (fun i j => Disjoint (B i) (B j)) :=
    fun i j hne => Set.disjoint_left.mpr fun _ hi hj =>
      hne (firstHalt_unique (haltTestFibre_firstHalt hi) (haltTestFibre_firstHalt hj))
  rw [Measure.map_apply_of_aemeasurable (hm.mono_ac hν) hS,
    Measure.map_apply_of_aemeasurable (hm.mono_ac (withDensity_absolutelyContinuous _ _)) hS,
    withDensity_apply₀ _ (hm.nullMeasurable hS), measure_congr (hν.ae_le he),
    setLIntegral_congr he, Measure.map_apply hp (MeasurableSet.iUnion hB), preimage_iUnion,
    measure_iUnion (fun _ _ hij => (hdis hij).preimage _) (fun n => hp (hB n)),
    lintegral_iUnion hB hdis]
  apply tsum_congr
  intro n
  refine (pointed_measure_history_event hq hℓ C n (haltTestFibre_in_filtration ℓ K n F S)).trans ?_
  apply setLIntegral_congr_fun (hB n)
  intro w hw
  exact (cutoffHaltAreaDensity_of_firstHalt (haltTestFibre_firstHalt hw)).symm

/-- Exact change of measure on the complete binary path at finite
depth, using one cutoff history for every observation time. -/
theorem map_pointed_binary_eq_map_cutoffHaltAreaDensity
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ) (K D : ℕ) :
    let F (m : BMap) := CadlagPath.ofFun
      (fun t (a : cutoffAddresses D) => retainedLabelPathAt θ K ℓ m t a.val)
    (pointedBoltzmannLaw q ℓ).map (F ∘ PMap.map) =
      ((boltzmannLaw q ℓ).withDensity (cutoffHaltAreaDensity q γ ℓ K)).map F := by
  intro F
  apply map_pointed_eq_map_cutoffHaltAreaDensity hq hℓ K F
  · apply AEPath.aemeasurable_ofFun
    apply aePath_retainedLabelPathAt_finite _ θ K
    filter_upwards [P64.ae_finiteDart_perimeter_boltzmannLaw q ℓ] with m ⟨hm, hp⟩
    let _ := hm
    exact ⟨finite_hasFiniteApproximants m, hp⟩
  · intro m u _ _ n hh hs
    change CadlagPath.ofFun _ = CadlagPath.ofFun _
    apply congrArg CadlagPath.ofFun
    funext t a
    exact retainedLabelAt_eq_of_cutoff_halt_same hh hs ℓ _ a.val

theorem lintegral_cutoffHaltAreaDensity_eq_one {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ) (K : ℕ) :
    (∫⁻ m, cutoffHaltAreaDensity q γ ℓ K m ∂boltzmannLaw q ℓ) = 1 := by
  let : IsProbabilityMeasure (pointedBoltzmannLaw q ℓ) :=
    N12.pointedBoltzmannLaw_prob q hℓ (partWpt_pos hq hℓ) (partWpt_ne_top hq hℓ).lt_top
  have H := map_pointed_eq_map_cutoffHaltAreaDensity hq hℓ K (fun _ => ()) aemeasurable_const
    (fun _ _ => rfl)
  have h := congrArg (fun μ : Measure Unit => μ univ) H
  simp only [Function.comp_def] at h
  rw [Measure.map_apply measurable_const MeasurableSet.univ,
    Measure.map_apply measurable_const MeasurableSet.univ,
    Set.preimage_univ, Set.preimage_univ, measure_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h
  exact h.symm

end GrowthFragmentationMartingales.T68P
