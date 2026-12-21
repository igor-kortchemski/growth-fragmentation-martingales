/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.TaggedRestartRectangle
public import GrowthFragmentationMartingales.Proofs.T68R.CutBirthReadout

public section

open MeasureTheory Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

open T68 T68R

/-- On one stopped pointed cylinder, the selected ordinary branches and the
pointed branch have independent marked descendant readouts. -/
theorem measure_pointed_markedDaughter_readout_rectangle_optional_tag
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ birth slot r₀ n cutoff : ℕ} {m : BMap} [Finite m.Dart] (hp : m.perimeter = 2*ℓ)
    (j : Fin (layerAlgorithm.explore m n).holes.length)
    {v : PMap} (hv : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore v.map n))
    (hmark : Finite v.map.Dart ∧ pointedSlot layerAlgorithm v n j.val)
    (hstop : MarkedDaughterStop (fun d => v.pt ∈ fillingVertices d) birth slot r₀ n j.val)
    {I : Type*} [Fintype I] (k : I ↪ Fin (layerAlgorithm.explore m n).holes.length)
    (hk : ∀ i, k i ≠ j) (a : Fin (layerAlgorithm.explore m n).holes.length → List Bool)
    (r : Fin (layerAlgorithm.explore m n).holes.length → ℕ)
    {B : Set RetainedMarkedReadout} (hB : MeasurableSet B)
    (hlabel : ∀ i, ((i = j ∧ B ≠ univ) ∨ i ∈ range k) → retainedSlotAddress layerAlgorithm m cutoff n i.val = some (a i))
    (hr : ∀ i, ((i = j ∧ B ≠ univ) ∨ i ∈ range k) → ∀ d ∈ (layerAlgorithm.explore m n).holes[i], boundarySideHeight m d = r i)
    (hbefore : ∀ i, ((i = j ∧ B ≠ univ) ∨ i ∈ range k) → ∀ t < n, ¬ LayerSettled (r i) (layerAlgorithm.explore m t))
    (D : I → Set RetainedMarkedReadout) (hD : ∀ i, MeasurableSet (D i)) :
    let E := {u : PMap | (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u.map n) ∧
      PointedInHole layerAlgorithm n j.val univ u ∧
      MarkedDaughterStop (fun d => u.pt ∈ fillingVertices d) birth slot r₀ n j.val}
    let L (i : Fin (layerAlgorithm.explore m n).holes.length) :=
      (layerAlgorithm.explore m n).holes[i].length / 2
    let F := finiteRetainedMarkedReadout ℓ cutoff
    let O (i) (u : PMap) := retainedMarkedReadout ℓ cutoff n (r i) (a i) u.map
    pointedBoltzmannLaw q ℓ {u | u ∈ E ∧ O j u ∈ B ∧ ∀ i, O (k i) u ∈ D i} =
      pointedBoltzmannLaw q ℓ E *
        (((pointedBoltzmannLaw q (L j)).map (fun p => F p.map)) B *
         ∏ i, ((boltzmannLaw q (L (k i))).map F) (D i)) := by
  intro E L F O
  let k' : I ↪ ℕ := k.trans ⟨Fin.val, Fin.val_injective⟩
  let C (s : ℕ) := if h : s ∈ range k' then F ⁻¹' D h.choose else univ
  let S : Set PMap := (fun p => F p.map) ⁻¹' B
  have hC (s : ℕ) : MeasurableSet (C s) := by
    unfold C
    split
    · exact measurable_finiteRetainedMarkedReadout ℓ cutoff (hD _)
    · exact MeasurableSet.univ
  have hS : PMap.IsIsoInvariant S := by
    rintro u w ⟨f, hf, he, _⟩
    exact measurable_isoInvariant (measurable_finiteRetainedMarkedReadout ℓ cutoff hB) ⟨f, hf, he⟩
  have htest (i : I) : C (k i).val = F ⁻¹' D i := by
    have hu : (k i).val ∈ range k' := ⟨i, rfl⟩
    dsimp only [C]
    rw [dite_eq_left hu, k'.injective hu.choose_spec]
  let R (C : ℕ → Set BMap) (S : Set PMap) := {u : PMap |
    (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u.map n) ∧
      PointedInHole layerAlgorithm n j.val S u ∧ HolesFilledIn (layerAlgorithm.explore u.map n) C {j.val} ∧
      MarkedDaughterStop (fun d => u.pt ∈ fillingVertices d) birth slot r₀ n j.val}
  have mass : pointedBoltzmannLaw q ℓ (R (fun _ => univ) univ) = pointedBoltzmannLaw q ℓ E := by
    apply measure_congr
    filter_upwards [ae_pointedBoltzmann_finiteDart q ℓ] with u hu
    apply propext
    refine ⟨fun ⟨hs, hj, _, ht⟩ => ⟨hs, hj, ht⟩, fun ⟨hs, hj, ht⟩ => ⟨hs, hj, ?_, ht⟩⟩
    let H := explore_cutGeometry layerAlgorithm n hs (finite_hasFiniteApproximants u.map)
    intro i d _ hd
    exact ⟨H.filling (List.mem_of_getElem? hd), mem_univ _, H.isFilling _⟩
  have hmass := measure_pointed_markedDaughter_restart_rectangle hq hp j hv hmark hstop C hC hS
  change pointedBoltzmannLaw q ℓ (R C S) = _ at hmass
  rw [mass] at hmass
  have hprod :
      (∏ i : Fin (layerAlgorithm.explore m n).holes.length,
        if i = j then 1 else boltzmannLaw q (L i) (C i.val)) =
        ∏ i, ((boltzmannLaw q (L (k i))).map F) (D i) := by
    let g (i : Fin (layerAlgorithm.explore m n).holes.length) :=
      if i = j then 1 else boltzmannLaw q (L i) (C i.val)
    calc
      ∏ i, g i = ∏ i, g (k i) := by
        refine (Finset.prod_subset (Finset.subset_univ (Finset.univ.map k)) ?_).symm.trans ?_
        · intro i _ hi
          by_cases hj : i = j
          · simp [g, hj]
          have hn : i.val ∉ range k' := by
            rintro ⟨v, hv⟩
            exact hi (Finset.mem_map.mpr ⟨v, Finset.mem_univ _, Fin.ext hv⟩)
          have hpos := hole_halfPerimeter_pos
            (frontier_of_reachable (perimeter_pos m) (explore_reachable layerAlgorithm m n))
            (List.getElem_mem i.isLt)
          let : IsProbabilityMeasure (boltzmannLaw q (L i)) :=
            N12.boltzmannLaw_prob q hpos (partWfull_pos hq hpos) (partWfull_ne_top hq hpos).lt_top
          simp only [g, ite_eq_right hj, C, dite_eq_right hn, measure_univ]
        · exact Finset.prod_map _ _ _
      _ = _ := Finset.prod_congr rfl fun i _ => by
        simp only [g, ite_eq_right (hk i), htest]
        exact (Measure.map_apply (show Measurable F from measurable_finiteRetainedMarkedReadout ℓ cutoff)
          (hD i)).symm
  have hF : Measurable (fun p : PMap => F p.map) := fun _ _ => trivial
  rw [Measure.map_apply hF hB, ← hprod]
  refine Eq.trans ?_ hmass
  apply measure_congr
  filter_upwards [ae_pointedBoltzmann_finiteDart q ℓ] with u hu
  let : Finite u.map.Dart := hu
  have obs (hs : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u.map n))
      (i : Fin (layerAlgorithm.explore m n).holes.length) (hi : (i = j ∧ B ≠ univ) ∨ i ∈ range k)
      {d : List u.map.Dart}
      (hd : (layerAlgorithm.explore u.map n).holes[i.val]? = some d) :
      ∃ (H : CutGeometry (layerAlgorithm.explore u.map n)) (hm : d ∈ (layerAlgorithm.explore u.map n).holes),
        O i u = F (H.filling hm) := by
    obtain ⟨d', he, ha, hh, hb⟩ := cutReadout_conditions_of_same i (hlabel i hi) (hr i hi) (hbefore i hi) hs
    have Hc := Option.some.inj (hd.symm.trans he)
    subst d'
    let H := explore_cutGeometry layerAlgorithm n hs (finite_hasFiniteApproximants u.map)
    let hm := List.mem_of_getElem? hd
    let : Finite (H.filling hm).Dart := inferInstanceAs (Finite (cutDartSet u.map.toRootedMap d))
    exact ⟨H, hm, retainedMarkedReadout_eq_cut H hm ha hh hb⟩
  have obsFill (hs : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u.map n))
      (i : Fin (layerAlgorithm.explore m n).holes.length) (hi : (i = j ∧ B ≠ univ) ∨ i ∈ range k)
      {d : List u.map.Dart}
      (hd : (layerAlgorithm.explore u.map n).holes[i.val]? = some d)
      {w : BMap} (hw : IsFilling d w.toRootedMap) {T : Set RetainedMarkedReadout} (hT : MeasurableSet T) :
      O i u ∈ T ↔ F w ∈ T := by
    obtain ⟨H, hm, hobs⟩ := obs hs i hi hd
    rw [hobs]
    exact measurable_isoInvariant (measurable_finiteRetainedMarkedReadout ℓ cutoff hT)
      (filling_unique (H.frontier.valid.nonempty _ hm) (H.isFilling hm) hw)
  have length_eq (hs : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u.map n)) :
      (layerAlgorithm.explore m n).holes.length = (layerAlgorithm.explore u.map n).holes.length :=
    same_hole_count hs
  apply propext
  constructor
  · rintro ⟨⟨hs, hj, ht⟩, hB', hD'⟩
    refine ⟨hs, ?_, ?_, ht⟩
    · intro d hd
      obtain ⟨hm, w, _, hw⟩ := hj d hd
      refine ⟨hm, w, ?_, hw⟩
      by_cases h : B = univ
      · change F w.map ∈ B
        rw [h]
        exact mem_univ _
      · exact (obsFill hs j (Or.inl ⟨rfl, h⟩) hd ⟨hw.choose, hw.choose_spec.1⟩ hB).mp hB'
    · intro i d _ hd
      by_cases hi : i ∈ range k'
      · obtain ⟨x, hx⟩ := hi
        change (k x).val = i at hx
        subst i
        obtain ⟨H, hm, he⟩ := obs hs (k x) (Or.inr ⟨x, rfl⟩) hd
        refine ⟨H.filling hm, ?_, H.isFilling _⟩
        rw [htest]
        change F (H.filling hm) ∈ D x
        rw [← he]
        exact hD' x
      · let H := explore_cutGeometry layerAlgorithm n hs (finite_hasFiniteApproximants u.map)
        exact ⟨H.filling (List.mem_of_getElem? hd), by simp only [C, dite_eq_right hi, mem_univ], H.isFilling _⟩
  · rintro ⟨hs, hj, htests, ht⟩
    refine ⟨⟨hs, ?_, ht⟩, ?_, ?_⟩
    · intro d hd
      obtain ⟨hm, w, _, hw⟩ := hj d hd
      exact ⟨hm, w, mem_univ _, hw⟩
    · have hlt : j.val < (layerAlgorithm.explore u.map n).holes.length := length_eq hs ▸ j.isLt
      have hd := List.getElem?_eq_getElem hlt
      obtain ⟨_, w, hwB, hw⟩ := hj _ hd
      by_cases h : B = univ
      · rw [h]
        exact mem_univ _
      · exact (obsFill hs j (Or.inl ⟨rfl, h⟩) hd ⟨hw.choose, hw.choose_spec.1⟩ hB).mpr hwB
    · intro i
      have hlt : (k i).val < (layerAlgorithm.explore u.map n).holes.length :=
        length_eq hs ▸ (k i).isLt
      have hd := List.getElem?_eq_getElem hlt
      have hn : (k i).val ∉ ({j.val} : Set ℕ) := fun h => hk i (Fin.ext h)
      obtain ⟨w, hwD, hw⟩ := htests (k i).val _ hn hd
      rw [htest] at hwD
      exact (obsFill hs (k i) (Or.inr ⟨i, rfl⟩) hd hw (hD i)).mpr hwD

/-- The mixed readout rectangle when the tagged address is retained. -/
theorem measure_pointed_markedDaughter_readout_rectangle
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ birth slot r₀ n cutoff : ℕ} {m : BMap} [Finite m.Dart] (hp : m.perimeter = 2*ℓ)
    (j : Fin (layerAlgorithm.explore m n).holes.length)
    {v : PMap} (hv : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore v.map n))
    (hmark : Finite v.map.Dart ∧ pointedSlot layerAlgorithm v n j.val)
    (hstop : MarkedDaughterStop (fun d => v.pt ∈ fillingVertices d) birth slot r₀ n j.val)
    {I : Type*} [Fintype I] (k : I ↪ Fin (layerAlgorithm.explore m n).holes.length)
    (hk : ∀ i, k i ≠ j) (a : Fin (layerAlgorithm.explore m n).holes.length → List Bool)
    (r : Fin (layerAlgorithm.explore m n).holes.length → ℕ)
    (hlabel : ∀ i, (i = j ∨ i ∈ range k) → retainedSlotAddress layerAlgorithm m cutoff n i.val = some (a i))
    (hr : ∀ i, (i = j ∨ i ∈ range k) → ∀ d ∈ (layerAlgorithm.explore m n).holes[i], boundarySideHeight m d = r i)
    (hbefore : ∀ i, (i = j ∨ i ∈ range k) → ∀ t < n, ¬ LayerSettled (r i) (layerAlgorithm.explore m t))
    {B : Set RetainedMarkedReadout} (hB : MeasurableSet B)
    (D : I → Set RetainedMarkedReadout) (hD : ∀ i, MeasurableSet (D i)) :
    let E := {u : PMap | (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u.map n) ∧
      PointedInHole layerAlgorithm n j.val univ u ∧
      MarkedDaughterStop (fun d => u.pt ∈ fillingVertices d) birth slot r₀ n j.val}
    let L (i : Fin (layerAlgorithm.explore m n).holes.length) :=
      (layerAlgorithm.explore m n).holes[i].length / 2
    let F := finiteRetainedMarkedReadout ℓ cutoff
    let O (i) (u : PMap) := retainedMarkedReadout ℓ cutoff n (r i) (a i) u.map
    pointedBoltzmannLaw q ℓ {u | u ∈ E ∧ O j u ∈ B ∧ ∀ i, O (k i) u ∈ D i} =
      pointedBoltzmannLaw q ℓ E *
        (((pointedBoltzmannLaw q (L j)).map (fun p => F p.map)) B *
         ∏ i, ((boltzmannLaw q (L (k i))).map F) (D i)) :=
  measure_pointed_markedDaughter_readout_rectangle_optional_tag hq hp j hv hmark hstop k hk a r hB
    (fun i hi => hlabel i (hi.imp And.left id))
    (fun i hi => hr i (hi.imp And.left id))
    (fun i hi => hbefore i (hi.imp And.left id)) D hD

/-- The probability law of the joint pointed and ordinary readouts,
conditional on a positive-mass stopped history. The samples from the
pointed and ordinary kernels can therefore use independent seeds. -/
theorem map_pointed_markedDaughter_readout_row
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ birth slot r₀ n cutoff : ℕ} {m : BMap} [Finite m.Dart] (hp : m.perimeter = 2*ℓ)
    (j : Fin (layerAlgorithm.explore m n).holes.length)
    {v : PMap} (hv : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore v.map n))
    (hmark : Finite v.map.Dart ∧ pointedSlot layerAlgorithm v n j.val)
    (hstop : MarkedDaughterStop (fun d => v.pt ∈ fillingVertices d) birth slot r₀ n j.val)
    {I : Type*} [Fintype I] (k : I ↪ Fin (layerAlgorithm.explore m n).holes.length)
    (hk : ∀ i, k i ≠ j) (a : Fin (layerAlgorithm.explore m n).holes.length → List Bool)
    (r : Fin (layerAlgorithm.explore m n).holes.length → ℕ)
    (hlabel : ∀ i, (i = j ∨ i ∈ range k) → retainedSlotAddress layerAlgorithm m cutoff n i.val = some (a i))
    (hr : ∀ i, (i = j ∨ i ∈ range k) → ∀ d ∈ (layerAlgorithm.explore m n).holes[i], boundarySideHeight m d = r i)
    (hbefore : ∀ i, (i = j ∨ i ∈ range k) → ∀ t < n, ¬ LayerSettled (r i) (layerAlgorithm.explore m t))
    (hmass : pointedBoltzmannLaw q ℓ {u : PMap |
      (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u.map n) ∧
        PointedInHole layerAlgorithm n j.val univ u ∧
        MarkedDaughterStop (fun d => u.pt ∈ fillingVertices d) birth slot r₀ n j.val} ≠ 0) :
    let E := {u : PMap | (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u.map n) ∧
      PointedInHole layerAlgorithm n j.val univ u ∧
      MarkedDaughterStop (fun d => u.pt ∈ fillingVertices d) birth slot r₀ n j.val}
    let L (i : Fin (layerAlgorithm.explore m n).holes.length) :=
      (layerAlgorithm.explore m n).holes[i].length / 2
    let F := finiteRetainedMarkedReadout ℓ cutoff
    let O (i) (u : PMap) := finiteRetainedMarkedReadoutAt ℓ cutoff n (r i) (a i) u.map
    let μ := pointedBoltzmannLaw q ℓ
    let G (u : PMap) : Option I → RetainedMarkedReadout := fun i =>
      i.elim (O j u) (fun i => O (k i) u)
    let Q (i : Option I) : Measure RetainedMarkedReadout :=
      i.elim ((pointedBoltzmannLaw q (L j)).map (fun p => F p.map))
        (fun i => (boltzmannLaw q (L (k i))).map F)
    (((μ E)⁻¹ • μ.restrict E).map G) = Measure.pi Q := by
  intro E L F O μ G Q
  have hpos (i) : 0 < L i := hole_halfPerimeter_pos
    (frontier_of_reachable (perimeter_pos m) (explore_reachable layerAlgorithm m n))
    (List.getElem_mem i.isLt)
  have hℓ : 0 < ℓ := by have := perimeter_pos m; omega
  let : IsProbabilityMeasure μ :=
    N12.pointedBoltzmannLaw_prob q hℓ (partWpt_pos hq hℓ) (partWpt_ne_top hq hℓ).lt_top
  let (i : Option I) : IsProbabilityMeasure (Q i) := by
    cases i with
    | none =>
      let : IsProbabilityMeasure (pointedBoltzmannLaw q (L j)) :=
        N12.pointedBoltzmannLaw_prob q (hpos _) (partWpt_pos hq (hpos _)) (partWpt_ne_top hq (hpos _)).lt_top
      exact (Measure.isProbabilityMeasure_map_iff
        (show Measurable (fun p : PMap => F p.map) from fun _ _ => trivial).aemeasurable).2 inferInstance
    | some i =>
      let : IsProbabilityMeasure (boltzmannLaw q (L (k i))) :=
        N12.boltzmannLaw_prob q (hpos _) (partWfull_pos hq (hpos _)) (partWfull_ne_top hq (hpos _)).lt_top
      exact (Measure.isProbabilityMeasure_map_iff
        (measurable_finiteRetainedMarkedReadout ℓ cutoff).aemeasurable).2 inferInstance
  have hG : Measurable G := fun _ _ => trivial
  have hE : MeasurableSet E := trivial
  change μ E ≠ 0 at hmass
  symm
  apply Measure.pi_eq
  intro B hB
  have htest := MeasurableSet.pi countable_univ fun i (_ : i ∈ (univ : Set (Option I))) => hB i
  rw [Measure.map_apply hG htest, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' hE]
  have he : μ (G ⁻¹' univ.pi B ∩ E) =
      μ {u | u ∈ E ∧ retainedMarkedReadout ℓ cutoff n (r j) (a j) u.map ∈ B none ∧
        ∀ i, retainedMarkedReadout ℓ cutoff n (r (k i)) (a (k i)) u.map ∈ B (some i)} := by
    apply measure_congr
    filter_upwards [ae_pointedBoltzmann_finiteDart q ℓ] with u hu
    apply propext
    simp only [mem_inter_iff, mem_preimage, mem_univ_pi, G, O, finiteRetainedMarkedReadoutAt, ite_eq_left hu]
    rw [Option.forall]
    exact and_comm
  change (μ E)⁻¹ * μ (G ⁻¹' univ.pi B ∩ E) = _
  rw [he, measure_pointed_markedDaughter_readout_rectangle hq hp j hv hmark hstop k hk a r
    hlabel hr hbefore (hB none) (fun i => B (some i)) (fun i => hB (some i)),
    ← mul_assoc, ENNReal.inv_mul_cancel hmass (measure_ne_top μ E), one_mul, Fintype.prod_option]
  rfl

end GrowthFragmentationMartingales.T68W
