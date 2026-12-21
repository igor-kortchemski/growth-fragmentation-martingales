/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.CutBirthReadout
public import GrowthFragmentationMartingales.Proofs.T68R.SelectedRestartRows
public import GrowthFragmentationMartingales.Proofs.T68R.RestartCylinders

public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical ENNReal NNReal

namespace GrowthFragmentationMartingales.T68R

open T68

/-- The selected uniform slots in one history cylinder have a product
law for tests of the full marked descendant readouts. -/
theorem measure_ordinary_uniformCut_marked_row_rectangle
    {q : ℕ → NNReal} {c₀ γ θ : ℝ} (hq : IsWeightClass q c₀ γ θ)
    {m : BMap} [Finite m.Dart] {ℓ start cutoff : ℕ} (hp : m.perimeter = 2 * ℓ)
    {I : Type*} [Fintype I] (j : I ↪ Fin (layerAlgorithm.explore m start).holes.length)
    (a : I → List Bool) (r : I → ℕ)
    (hlabel : ∀ i, retainedSlotAddress layerAlgorithm m cutoff start (j i).val = some (a i))
    (hr : ∀ i, ∀ d ∈ (layerAlgorithm.explore m start).holes[(j i).val], boundarySideHeight m d = r i)
    (hbefore : ∀ i, ∀ n < start, ¬ LayerSettled (r i) (layerAlgorithm.explore m n))
    (B : I → Set RetainedMarkedReadout) (hB : ∀ i, MeasurableSet (B i)) :
    let E := {u | (layerAlgorithm.explore m start).Same (layerAlgorithm.explore u start)}
    boltzmannLaw q ℓ {u | u ∈ E ∧
      ∀ i, retainedMarkedReadout ℓ cutoff start (r i) (a i) u ∈ B i} =
      boltzmannLaw q ℓ E * ∏ i,
        ((boltzmannLaw q ((layerAlgorithm.explore m start).holes[(j i).val].length / 2)).map
          (finiteRetainedMarkedReadout ℓ cutoff)) (B i) := by
  intro E
  let F := finiteRetainedMarkedReadout ℓ cutoff
  let C (i : I) := F ⁻¹' B i
  have hC (i : I) : MeasurableSet (C i) := measurable_finiteRetainedMarkedReadout ℓ cutoff (hB i)
  have he (i : I) : ((boltzmannLaw q ((layerAlgorithm.explore m start).holes[(j i).val].length / 2)).map F)
      (B i) = boltzmannLaw q ((layerAlgorithm.explore m start).holes[j i].length / 2) (C i) :=
    Measure.map_apply (measurable_finiteRetainedMarkedReadout ℓ cutoff) (hB i)
  have hprod :
      (∏ i, ((boltzmannLaw q ((layerAlgorithm.explore m start).holes[(j i).val].length / 2)).map
        (finiteRetainedMarkedReadout ℓ cutoff)) (B i)) =
      ∏ i, boltzmannLaw q ((layerAlgorithm.explore m start).holes[j i].length / 2) (C i) :=
    Finset.prod_congr rfl fun i _ => he i
  rw [hprod]
  refine Eq.trans ?_ (measure_ordinary_restart_selected_row hq layerAlgorithm hp start j C hC)
  apply measure_congr
  filter_upwards [P64.ae_finiteDart_boltzmannLaw q ℓ] with u hu
  let : Finite u.Dart := hu
  have obs (hs : u ∈ E) (i : I) {d : List u.Dart}
      (hd : (layerAlgorithm.explore u start).holes[(j i).val]? = some d) :
      ∃ (H : CutGeometry (layerAlgorithm.explore u start)) (hm : d ∈ (layerAlgorithm.explore u start).holes),
        retainedMarkedReadout ℓ cutoff start (r i) (a i) u = F (H.filling hm) := by
    obtain ⟨c, hc, haddr, hh, hb⟩ := cutReadout_conditions_of_same (j i) (hlabel i) (hr i) (hbefore i) hs
    have Hc := Option.some.inj (hd.symm.trans hc)
    subst c
    let H := explore_cutGeometry layerAlgorithm start hs (finite_hasFiniteApproximants u)
    let hm := List.mem_of_getElem? hd
    let : Finite (H.filling hm).Dart := inferInstanceAs (Finite (cutDartSet u.toRootedMap d))
    exact ⟨H, hm, retainedMarkedReadout_eq_cut H hm haddr hh hb⟩
  apply propext
  constructor
  · intro ⟨hs, hall⟩
    refine ⟨hs, fun i d hd => ?_⟩
    obtain ⟨H, hm, hobs⟩ := obs hs i hd
    refine ⟨H.filling hm, ?_, H.isFilling hm⟩
    show F (H.filling hm) ∈ B i
    rw [← hobs]
    exact hall i
  · intro ⟨hs, hall⟩
    refine ⟨hs, fun i => ?_⟩
    have hj : (j i).val < (layerAlgorithm.explore u start).holes.length := by
      obtain ⟨f, hf⟩ := hs
      simpa only [hf.holes, List.length_map] using (j i).isLt
    have hd := List.getElem?_eq_getElem hj
    obtain ⟨H, hm, hobs⟩ := obs hs i hd
    obtain ⟨v, htest, hfill⟩ := hall i _ hd
    have hiso := filling_unique (H.frontier.valid.nonempty _ hm) (H.isFilling hm) hfill
    let : Finite (H.filling hm).Dart := inferInstanceAs (Finite (cutDartSet u.toRootedMap _))
    exact hobs.symm ▸ (measurable_finiteIsoInvariant (hC i)
      (inferInstance : Finite (H.filling hm).Dart) hiso).mpr htest

/-- Joint probability law of a finite row on a positive-mass uniform
history cylinder. The rectangle computation determines arbitrary
measurable tests of the full readout row. -/
theorem daughterConditionalLaw_map_marked_row
    {q : ℕ → NNReal} {c₀ γ θ : ℝ} (hq : IsWeightClass q c₀ γ θ)
    {m : BMap} [Finite m.Dart] {ℓ start cutoff : ℕ} (hp : m.perimeter = 2 * ℓ)
    {I : Type*} [Fintype I] (j : I ↪ Fin (layerAlgorithm.explore m start).holes.length)
    (a : I → List Bool) (r : I → ℕ)
    (hlabel : ∀ i, retainedSlotAddress layerAlgorithm m cutoff start (j i).val = some (a i))
    (hr : ∀ i, ∀ d ∈ (layerAlgorithm.explore m start).holes[(j i).val], boundarySideHeight m d = r i)
    (hbefore : ∀ i, ∀ n < start, ¬ LayerSettled (r i) (layerAlgorithm.explore m n))
    (hmass : boltzmannLaw q ℓ {u | (layerAlgorithm.explore m start).Same (layerAlgorithm.explore u start)} ≠ 0) :
    (T68W.daughterConditionalLaw q ℓ m start).map
      (fun u i => finiteRetainedMarkedReadoutAt ℓ cutoff start (r i) (a i) u) =
      Measure.pi (fun i =>
        (boltzmannLaw q ((layerAlgorithm.explore m start).holes[(j i).val].length / 2)).map
          (finiteRetainedMarkedReadout ℓ cutoff)) := by
  let E := {u | (layerAlgorithm.explore m start).Same (layerAlgorithm.explore u start)}
  let F (u : BMap) (i : I) := finiteRetainedMarkedReadoutAt ℓ cutoff start (r i) (a i) u
  let μ := boltzmannLaw q ℓ
  let Q (i : I) := (boltzmannLaw q ((layerAlgorithm.explore m start).holes[(j i).val].length / 2)).map
    (finiteRetainedMarkedReadout ℓ cutoff)
  have hE : MeasurableSet E := by
    obtain ⟨R, hR⟩ := exploreEvent_ball_invariant layerAlgorithm m start
    exact measurableSet_of_ball_invariant R hR
  change μ E ≠ 0 at hmass
  have hℓ : 0 < ℓ := by have := perimeter_pos m; omega
  let : IsProbabilityMeasure μ :=
    N12.boltzmannLaw_prob q hℓ (partWfull_pos hq hℓ) (partWfull_ne_top hq hℓ).lt_top
  let (i : I) : IsProbabilityMeasure (Q i) := by
    let p := (layerAlgorithm.explore m start).holes[(j i).val].length / 2
    have hpos : 0 < p := hole_halfPerimeter_pos
      (frontier_of_reachable (perimeter_pos m) (explore_reachable layerAlgorithm m start))
      (List.getElem_mem (j i).isLt)
    let : IsProbabilityMeasure (boltzmannLaw q p) :=
      N12.boltzmannLaw_prob q hpos (partWfull_pos hq hpos) (partWfull_ne_top hq hpos).lt_top
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_finiteRetainedMarkedReadout ℓ cutoff).aemeasurable).2 inferInstance
  have hF : Measurable F := Measurable.of_eval fun i =>
    measurable_finiteRetainedMarkedReadoutAt ℓ cutoff start (r i) (a i)
  change _ = Measure.pi Q
  symm
  apply Measure.pi_eq
  intro B hB
  have htest := MeasurableSet.pi countable_univ fun i (_ : i ∈ (univ : Set I)) => hB i
  rw [Measure.map_apply hF htest, T68W.daughterConditionalLaw, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply' hE]
  have he : μ (F ⁻¹' univ.pi B ∩ E) =
      μ {u | u ∈ E ∧ ∀ i, retainedMarkedReadout ℓ cutoff start (r i) (a i) u ∈ B i} := by
    apply measure_congr
    filter_upwards [P64.ae_finiteDart_boltzmannLaw q ℓ] with u hu
    apply propext
    simp only [mem_inter_iff, mem_preimage, mem_univ_pi, F, finiteRetainedMarkedReadoutAt, ite_eq_left hu]
    exact and_comm
  change (μ E)⁻¹ * μ (F ⁻¹' univ.pi B ∩ E) = _
  rw [he, measure_ordinary_uniformCut_marked_row_rectangle hq hp j a r hlabel hr hbefore B hB,
    ← mul_assoc, ENNReal.inv_mul_cancel hmass (measure_ne_top μ E), one_mul]

/-- Independent samples of the fresh filling laws reproduce the
conditional marked row under ordinary Boltzmann sampling. -/
theorem measurePreserving_seeded_uniformCut_marked_row
    {q : ℕ → NNReal} {c₀ γ θ : ℝ} (hq : IsWeightClass q c₀ γ θ)
    {m : BMap} [Finite m.Dart] {ℓ start cutoff : ℕ} (hp : m.perimeter = 2 * ℓ)
    {I : Type*} [Fintype I] (j : I ↪ Fin (layerAlgorithm.explore m start).holes.length)
    (a : I → List Bool) (r : I → ℕ)
    (hlabel : ∀ i, retainedSlotAddress layerAlgorithm m cutoff start (j i).val = some (a i))
    (hr : ∀ i, ∀ d ∈ (layerAlgorithm.explore m start).holes[(j i).val], boundarySideHeight m d = r i)
    (hbefore : ∀ i, ∀ n < start, ¬ LayerSettled (r i) (layerAlgorithm.explore m n))
    (hmass : boltzmannLaw q ℓ {u | (layerAlgorithm.explore m start).Same (layerAlgorithm.explore u start)} ≠ 0)
    {V : Type*} [MeasurableSpace V] {σ : Measure V} {X : ℕ → V → BMap}
    (hX : ∀ p > 0, MeasurePreserving (X p) σ (boltzmannLaw q p)) :
    let p (i : I) := (layerAlgorithm.explore m start).holes[(j i).val].length / 2
    MeasurePreserving (fun w : I → V => fun i => finiteRetainedMarkedReadout ℓ cutoff (X (p i) (w i)))
      (Measure.pi (fun _ : I => σ))
      ((T68W.daughterConditionalLaw q ℓ m start).map
        (fun u i => finiteRetainedMarkedReadoutAt ℓ cutoff start (r i) (a i) u)) := by
  intro p
  let Q (i : I) := (boltzmannLaw q (p i)).map (finiteRetainedMarkedReadout ℓ cutoff)
  have hpos (i : I) : 0 < p i := hole_halfPerimeter_pos
    (frontier_of_reachable (perimeter_pos m) (explore_reachable layerAlgorithm m start))
    (List.getElem_mem (j i).isLt)
  let (i : I) : IsProbabilityMeasure (boltzmannLaw q (p i)) :=
    N12.boltzmannLaw_prob q (hpos i) (partWfull_pos hq (hpos i)) (partWfull_ne_top hq (hpos i)).lt_top
  let (i : I) : IsProbabilityMeasure (Q i) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_finiteRetainedMarkedReadout ℓ cutoff).aemeasurable).2
      inferInstance
  rw [daughterConditionalLaw_map_marked_row hq hp j a r hlabel hr hbefore hmass]
  exact measurePreserving_pi (fun _ => σ) Q fun i =>
    (Measurable.measurePreserving (measurable_finiteRetainedMarkedReadout ℓ cutoff) _).comp (hX _ (hpos i))

/-- The restarted readout row, together with a countable stopped history,
has the ambient joint law. A history code specifies its cylinder and
the uniform live slots on that cylinder. -/
theorem measurePreserving_restart_marked_row_on_stopped_histories
    {q : ℕ → NNReal} {c₀ γ θ : ℝ} (hq : IsWeightClass q c₀ γ θ)
    {ℓ cutoff : ℕ} (hℓ : 0 < ℓ)
    {A I : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] [Fintype I]
    {Hs : BMap → A} (hHs : Measurable Hs)
    (m : A → BMap) [∀ z, Finite (m z).Dart]
    (hp : ∀ z, (m z).perimeter = 2 * ℓ) (n : A → ℕ)
    (j : ∀ z, I ↪ Fin (layerAlgorithm.explore (m z) (n z)).holes.length)
    (a : A → I → List Bool) (r : A → I → ℕ)
    (hlabel : ∀ z i, retainedSlotAddress layerAlgorithm (m z) cutoff (n z) (j z i).val = some (a z i))
    (hr : ∀ z i, ∀ d ∈ (layerAlgorithm.explore (m z) (n z)).holes[(j z i).val],
      boundarySideHeight (m z) d = r z i)
    (hbefore : ∀ z i, ∀ t < n z, ¬ LayerSettled (r z i) (layerAlgorithm.explore (m z) t))
    (hcyl : ∀ z, ∀ᵐ u ∂boltzmannLaw q ℓ,
      Hs u = z ↔ (layerAlgorithm.explore (m z) (n z)).Same (layerAlgorithm.explore u (n z)))
    {V : Type*} [MeasurableSpace V] {σ : Measure V} [IsProbabilityMeasure σ]
    {X : ℕ → V → BMap} (hX : ∀ p > 0, MeasurePreserving (X p) σ (boltzmannLaw q p)) :
    let p (z : A) (i : I) := (layerAlgorithm.explore (m z) (n z)).holes[(j z i).val].length / 2
    let Y (u : BMap) (i : I) := finiteRetainedMarkedReadoutAt ℓ cutoff (n (Hs u)) (r (Hs u) i) (a (Hs u) i) u
    MeasurePreserving
      (appendRestartRow p (fun (_ : I) k w => finiteRetainedMarkedReadout ℓ cutoff (X k w)))
      (((boltzmannLaw q ℓ).map Hs).prod (Measure.pi (fun _ : I => σ)))
      ((boltzmannLaw q ℓ).map (fun u => (Hs u, Y u))) := by
  intro p Y
  let μ := boltzmannLaw q ℓ
  let F := finiteRetainedMarkedReadout ℓ cutoff
  let Q (_ : I) (k : ℕ) := (boltzmannLaw q (max k 1)).map F
  let X' (_ : I) (k : ℕ) (w : V) := F (X (max k 1) w)
  let : IsProbabilityMeasure μ :=
    N12.boltzmannLaw_prob q hℓ (partWfull_pos hq hℓ) (partWfull_ne_top hq hℓ).lt_top
  let hQ : ∀ (i : I) (k : ℕ), IsProbabilityMeasure (Q i k) := fun i k => by
    have hk : 0 < max k 1 := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right ..)
    let : IsProbabilityMeasure (boltzmannLaw q (max k 1)) :=
      N12.boltzmannLaw_prob q hk (partWfull_pos hq hk) (partWfull_ne_top hq hk).lt_top
    exact (Measure.isProbabilityMeasure_map_iff (measurable_finiteRetainedMarkedReadout ℓ cutoff).aemeasurable).2
      inferInstance
  have hpos (z : A) (i : I) : 1 ≤ p z i := hole_halfPerimeter_pos
    (frontier_of_reachable (perimeter_pos (m z)) (explore_reachable layerAlgorithm (m z) (n z)))
    (List.getElem_mem (j z i).isLt)
  have hY : Measurable Y := Measurable.of_eval fun i => by
    have H : Measurable (fun z : A × BMap =>
        finiteRetainedMarkedReadoutAt ℓ cutoff (n z.1) (r z.1 i) (a z.1 i) z.2) :=
      measurable_from_prod_countable_right fun z =>
        measurable_finiteRetainedMarkedReadoutAt ℓ cutoff (n z) (r z i) (a z i)
    exact H.comp (hHs.prodMk measurable_id)
  have hdraw (i k) : MeasurePreserving (X' i k) σ (Q i k) :=
    (Measurable.measurePreserving (measurable_finiteRetainedMarkedReadout ℓ cutoff) _).comp
      (hX _ (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right ..)))
  have he : appendRestartRow p X' =
      appendRestartRow p (fun (_ : I) k w => F (X k w)) := by
    funext w
    unfold appendRestartRow
    congr 1
    funext i
    exact congrArg (fun k => F (X k (w.2 i))) (max_eq_left (hpos w.1 i))
  rw [← he]
  refine @measurePreserving_appendRestartRow_of_cylinders BMap A RetainedMarkedReadout I
    _ _ _ _ _ _ (fun _ => V) (fun _ => inferInstance) μ _ (fun _ => σ) (fun _ => inferInstance)
    Hs hHs Y hY p (measurable_of_countable p) Q hQ X' hdraw ?_
  intro z B hB
  have hlaw := measure_ordinary_uniformCut_marked_row_rectangle hq (hp z) (j z) (a z) (r z)
    (hlabel z) (hr z) (hbefore z) B hB
  have hμ : μ (Hs ⁻¹' {z}) =
      μ {u | (layerAlgorithm.explore (m z) (n z)).Same (layerAlgorithm.explore u (n z))} :=
    measure_congr ((hcyl z).mono fun u hu => propext hu)
  have hl : μ {u | Hs u = z ∧ Y u ∈ univ.pi B} =
      μ {u | (layerAlgorithm.explore (m z) (n z)).Same (layerAlgorithm.explore u (n z)) ∧
        ∀ i, retainedMarkedReadout ℓ cutoff (n z) (r z i) (a z i) u ∈ B i} := by
    apply measure_congr
    filter_upwards [hcyl z, P64.ae_finiteDart_boltzmannLaw q ℓ] with u hu hf
    apply propext
    constructor
    · rintro ⟨hz, htest⟩
      refine ⟨hu.mp hz, ?_⟩
      simpa only [Y, hz, mem_univ_pi, finiteRetainedMarkedReadoutAt, ite_eq_left hf] using htest
    · rintro ⟨hs, htest⟩
      have hz := hu.mpr hs
      exact ⟨hz, by simpa only [Y, hz, mem_univ_pi, finiteRetainedMarkedReadoutAt, ite_eq_left hf] using htest⟩
  rw [hl, hμ]
  refine hlaw.trans ?_
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  change _ = ((boltzmannLaw q (max (p z i) 1)).map F) (B i)
  rw [max_eq_left (hpos z i)]

end GrowthFragmentationMartingales.T68R
