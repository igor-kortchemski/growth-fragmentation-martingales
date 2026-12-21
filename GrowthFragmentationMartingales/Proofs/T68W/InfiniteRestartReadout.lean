/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.ApproximantReadoutLaw

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical GrowthFragmentationMartingales.InfBoltzmann

namespace GrowthFragmentationMartingales.T68W

open T68 T68R

private theorem approximant_cut_conditions_of_same {m u : BMap} [Finite m.Dart] (hu : HasFiniteApproximants u)
    {start cutoff r : ℕ} {a : List Bool} (j : Fin (layerAlgorithm.explore m start).holes.length)
    (hlabel : retainedSlotAddress layerAlgorithm m cutoff start j.val = some a)
    (hr : ∀ d ∈ (layerAlgorithm.explore m start).holes[j.val], boundarySideHeight m d = r)
    (hbefore : ∀ n < start, ¬ LayerSettled r (layerAlgorithm.explore m n))
    (hs : (layerAlgorithm.explore m start).Same (layerAlgorithm.explore u start)) :
    ∃ c : List u.Dart, (layerAlgorithm.explore u start).holes[j.val]? = some c ∧
      (c, some a) ∈ retainedAddresses layerAlgorithm u cutoff start ∧
      (∀ d ∈ c, boundarySideHeight u d = r) ∧
      ∀ n < start, ¬ LayerSettled r (layerAlgorithm.explore u n) := by
  obtain ⟨hl, he⟩ := retainedSlotAddress_spec hlabel
  obtain ⟨f, hf⟩ := hs
  let c := (layerAlgorithm.explore m start).holes[j.val]
  let g := across f
  have hec : (retainedAddresses layerAlgorithm m cutoff start)[j.val].1 = c := by
    have H := congrArg (fun l : List (List m.Dart) => l[j.val]?)
      (retainedAddresses_map_fst layerAlgorithm m cutoff start)
    rw [List.getElem?_map, List.getElem?_eq_getElem hl, Option.map_some, List.getElem?_eq_getElem j.isLt] at H
    exact Option.some.inj H
  have hm : (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff start := by
    rw [← hec, ← he, Prod.mk.eta]
    exact List.getElem_mem hl
  have hms : (c.map g, some a) ∈ retainedAddresses layerAlgorithm u cutoff start := by
    rw [retainedAddresses_map_of_history_iso layerAlgorithm cutoff hf start le_rfl]
    exact List.mem_map_of_mem hm
  refine ⟨c.map g, ?_, hms, ?_, ?_⟩
  · rw [hf.holes, List.getElem?_map, List.getElem?_eq_getElem j.isLt, Option.map_some]
  · intro d hd
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd
    have vm := valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m start)
    have vu := valid_of_edgeReachable (perimeter_pos u) (explore_reachable layerAlgorithm u start)
    have hmb := List.getElem_mem j.isLt
    have hub := hf.holes.symm ▸ List.mem_map_of_mem hmb
    have hh := exploredHeight_across hf vm (vm.right_side c hmb b hb)
    rw [exploredHeight_eq (layerAlgorithm_exploredPath m start _ (vm.right_side c hmb b hb)),
      exploredHeight_eq (layerAlgorithm_exploredPath_of_approximants u hu start _
        (vu.right_side (c.map g) hub (g b) (List.mem_map_of_mem hb)))] at hh
    exact (WithTop.coe_injective hh).trans (hr b hb)
  · intro n hn hsettled
    exact hbefore n hn ((layerSettled_iff_of_iso (explore_reachable layerAlgorithm m n)
      (finite_history_prefix_iso layerAlgorithm hn.le hf)).mpr hsettled)

private theorem finite_cut_of_finite_inside {m : BMap} {e : WithHoles m.toRootedMap}
    (H : CutGeometry e) {d : List m.Dart} (hd : d ∈ e.holes) (h : (m.inside d).Finite) :
    Finite (H.filling hd).Dart := by
  apply Set.Finite.to_subtype
  have hf : {x : m.Dart | m.leftFace x ∈ m.inside d}.Finite := by
    refine (h.biUnion (t := fun x => {y : m.Dart | m.leftFace y = x}) fun x _ =>
      (m.face_finite x.out).subset fun y hy =>
        Quotient.exact ((Quotient.out_eq x).trans hy.symm)).subset ?_
    exact fun x hx => mem_iUnion₂.mpr ⟨m.leftFace x, hx, rfl⟩
  exact hf.union ((List.finite_toSet d).preimage m.edge.injective.injOn)

/-- On one stopped infinite cylinder, the selected ordinary branches and the
infinite branch have independent marked descendant readouts. -/
theorem measure_infinite_markedDaughter_readout_rectangle_optional_tag
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (U : ℕ → Measure BMap) (hU : ∀ l ≥ 1, IsInfiniteBoltzmann q l (U l))
    {ℓ birth slot r₀ n cutoff : ℕ} {m : BMap} [Finite m.Dart] (hℓ : 0 < ℓ) (hp : m.perimeter = 2*ℓ)
    (j : Fin (layerAlgorithm.explore m n).holes.length)
    {v : BMap} (hv : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore v n))
    (hmark : InfiniteLayerSupport v ∧ infiniteSlot layerAlgorithm v n j.val)
    (hstop : MarkedDaughterStop (fun d => (v.inside d).Infinite) birth slot r₀ n j.val)
    {I : Type*} [Fintype I] (k : I ↪ Fin (layerAlgorithm.explore m n).holes.length)
    (hk : ∀ i, k i ≠ j) (a : Fin (layerAlgorithm.explore m n).holes.length → List Bool)
    (r : Fin (layerAlgorithm.explore m n).holes.length → ℕ)
    {B : Set RetainedMarkedReadout} (hB : MeasurableSet B)
    (hlabel : ∀ i, ((i = j ∧ B ≠ univ) ∨ i ∈ range k) → retainedSlotAddress layerAlgorithm m cutoff n i.val = some (a i))
    (hr : ∀ i, ((i = j ∧ B ≠ univ) ∨ i ∈ range k) → ∀ d ∈ (layerAlgorithm.explore m n).holes[i], boundarySideHeight m d = r i)
    (hbefore : ∀ i, ((i = j ∧ B ≠ univ) ∨ i ∈ range k) → ∀ t < n, ¬ LayerSettled (r i) (layerAlgorithm.explore m t))
    (D : I → Set RetainedMarkedReadout) (hD : ∀ i, MeasurableSet (D i)) :
    let E := {u : BMap | u ∈ IndexedFillingEvent (m := m) layerAlgorithm n j (fun _ => univ) ∧
      MarkedDaughterStop (fun d => (u.inside d).Infinite) birth slot r₀ n j.val}
    let L (i : Fin (layerAlgorithm.explore m n).holes.length) :=
      (layerAlgorithm.explore m n).holes[i].length / 2
    let F := finiteRetainedMarkedReadout ℓ cutoff
    let O (i) (u : BMap) := retainedMarkedReadout ℓ cutoff n (r i) (a i) u
    U ℓ {u | u ∈ E ∧ O j u ∈ B ∧ ∀ i, O (k i) u ∈ D i} =
      U ℓ E * (((U (L j)).map (retainedMarkedReadout ℓ cutoff 0 0 [])) B *
         ∏ i, ((boltzmannLaw q (L (k i))).map F) (D i)) := by
  intro E L F O
  let k' : I ↪ ℕ := k.trans ⟨Fin.val, Fin.val_injective⟩
  let C (s : ℕ) := if h : s ∈ range k' then F ⁻¹' D h.choose else univ
  let G := retainedMarkedReadout ℓ cutoff 0 0 []
  let S := G ⁻¹' B
  have hC (s : ℕ) : MeasurableSet (C s) := by
    unfold C
    split
    · exact measurable_finiteRetainedMarkedReadout ℓ cutoff (hD _)
    · exact MeasurableSet.univ
  have hpos (i) : 0 < L i := hole_halfPerimeter_pos
    (frontier_of_reachable (perimeter_pos m) (explore_reachable layerAlgorithm m n))
    (List.getElem_mem i.isLt)
  have hG : AEMeasurable G (U (L j)) :=
    aemeasurable_retainedMarkedReadout ((ae_hasFiniteApproximants (hU _ (hpos j))).and
      (P66.ae_perimeter_infiniteBoltzmann hq layerAlgorithm (hpos j) (hU _ (hpos j)))) ℓ cutoff 0 0 []
  have htest (i : I) : C (k i).val = F ⁻¹' D i := by
    have hu : (k i).val ∈ range k' := ⟨i, rfl⟩
    dsimp only [C]
    rw [dite_eq_left hu, k'.injective hu.choose_spec]
  let R (C : ℕ → Set BMap) := {u : BMap |
    u ∈ IndexedFillingEvent (m := m) layerAlgorithm n j C ∧
      MarkedDaughterStop (fun d => (u.inside d).Infinite) birth slot r₀ n j.val}
  have hmass := measure_infinite_markedDaughter_restart_rectangle_null hq U hU hℓ hp j hv hmark
    hstop hC (hG.nullMeasurableSet_preimage hB)
  change U ℓ (R (fun i => if i = j.val then S else C i)) = _ at hmass
  have hprod :
      (∏ i : Fin (layerAlgorithm.explore m n).holes.length,
        if i = j then U (L i) S else boltzmannLaw q (L i) (C i.val)) =
       U (L j) S * ∏ i, ((boltzmannLaw q (L (k i))).map F) (D i) := by
    let g (i : Fin (layerAlgorithm.explore m n).holes.length) :=
      if i = j then U (L i) S else boltzmannLaw q (L i) (C i.val)
    let e : Option I ↪ Fin (layerAlgorithm.explore m n).holes.length :=
      ⟨fun i => i.elim j k, by
        intro a b hab
        cases a <;> cases b
        · rfl
        · exact (hk _ hab.symm).elim
        · exact (hk _ hab).elim
        · exact congrArg some (k.injective hab)⟩
    calc
      ∏ i, g i = ∏ i, g (e i) := by
        refine (Finset.prod_subset (Finset.subset_univ (Finset.univ.map e)) ?_).symm.trans ?_
        · intro i _ hi
          have hj : i ≠ j := by
            rintro rfl
            exact hi (Finset.mem_map.mpr ⟨none, Finset.mem_univ _, rfl⟩)
          have hn : i.val ∉ range k' := by
            rintro ⟨v, hv⟩
            exact hi (Finset.mem_map.mpr ⟨some v, Finset.mem_univ _, Fin.ext hv⟩)
          let : IsProbabilityMeasure (boltzmannLaw q (L i)) :=
            N12.boltzmannLaw_prob q (hpos _) (partWfull_pos hq (hpos _)) (partWfull_ne_top hq (hpos _)).lt_top
          simp only [g, ite_eq_right hj, C, dite_eq_right hn, measure_univ]
        · exact Finset.prod_map _ _ _
      _ = _ := by
        rw [Fintype.prod_option]
        have hnone : g (e none) = U (L j) S := ite_eq_left rfl
        rw [hnone]
        congr 1
        exact Finset.prod_congr rfl fun i _ => by
          change (if k i = j then U (L (k i)) S else boltzmannLaw q (L (k i)) (C (k i).val)) = _
          rw [ite_eq_right (hk i), htest]
          exact (Measure.map_apply (show Measurable F from measurable_finiteRetainedMarkedReadout ℓ cutoff)
            (hD i)).symm
  rw [Measure.map_apply_of_aemeasurable hG hB, ← hprod]
  refine Eq.trans ?_ hmass
  apply measure_congr
  filter_upwards [ae_infiniteLayerSupport hq hℓ (hU ℓ hℓ)] with u hu
  have obs (hs : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u n))
      (i : Fin (layerAlgorithm.explore m n).holes.length) (hi : (i = j ∧ B ≠ univ) ∨ i ∈ range k)
      {d : List u.Dart} (hd : (layerAlgorithm.explore u n).holes[i.val]? = some d) :
      ∃ (H : CutGeometry (layerAlgorithm.explore u n)) (hm : d ∈ (layerAlgorithm.explore u n).holes),
        O i u = G (H.filling hm) := by
    obtain ⟨d', he, ha, hh, hb⟩ := approximant_cut_conditions_of_same hu.1 i
      (hlabel i hi) (hr i hi) (hbefore i hi) hs
    have Hc := Option.some.inj (hd.symm.trans he)
    subst d'
    let H := explore_cutGeometry layerAlgorithm n hs hu.1
    let hm := List.mem_of_getElem? hd
    exact ⟨H, hm, retainedMarkedReadout_eq_cut_of_approximants H hm hu.1 ha hh hb⟩
  have sideFin (hinf : ∀ cy, (layerAlgorithm.explore u n).holes[j.val]? = some cy → (u.inside cy).Infinite)
      (hs : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u n))
      {i : Fin (layerAlgorithm.explore m n).holes.length} (hi : i ≠ j)
      {d : List u.Dart} (hd : (layerAlgorithm.explore u n).holes[i.val]? = some d) :
      (u.inside d).Finite := by
    obtain ⟨cy, hc, hcy, hfin⟩ := hu.2 n
    have hj : j.val < (layerAlgorithm.explore u n).holes.length := (same_hole_count hs) ▸ j.isLt
    have hw := List.getElem?_eq_getElem hj
    have he : (layerAlgorithm.explore u n).holes[j.val] = cy := by
      by_contra hn
      exact hinf _ hw (hfin _ (List.getElem_mem hj) hn)
    apply hfin d (List.mem_of_getElem? hd)
    intro he'
    have hnd := (explore_cutGeometry layerAlgorithm n hs hu.1).frontier.nodup
    have hh := List.pairwise_iff_getElem.mp (List.nodup_flatten.mp hnd).2
    have hi' := (List.getElem?_eq_some_iff.mp hd).1
    have hc' := (List.getElem?_eq_some_iff.mp hd).2
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil d
      ((explore_cutGeometry layerAlgorithm n hs hu.1).frontier.valid.nonempty _ (List.mem_of_getElem? hd))
    have hxi : x ∈ (layerAlgorithm.explore u n).holes[i.val] := hc'.symm ▸ hx
    have hxj : x ∈ (layerAlgorithm.explore u n).holes[j.val] := he.symm ▸ (he' ▸ hx)
    have heq : i.val = j.val := by
      rcases lt_trichotomy i.val j.val with h | h | h
      · exact ((List.disjoint_left.mp (hh _ _ hi' hj h)) hxi hxj).elim
      · exact h
      · exact ((List.disjoint_left.mp (hh _ _ hj hi' h)) hxj hxi).elim
    exact hi (Fin.ext heq)
  have sideObs (hs : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u n))
      (x : I) {d : List u.Dart} (hd : (layerAlgorithm.explore u n).holes[(k x).val]? = some d)
      (hf : (u.inside d).Finite) {w : BMap} (hw : IsFilling d w.toRootedMap) :
      O (k x) u ∈ D x ↔ F w ∈ D x := by
    obtain ⟨H, hm, he⟩ := obs hs (k x) (Or.inr ⟨x, rfl⟩) hd
    have hfinite := finite_cut_of_finite_inside H hm hf
    let hiso := filling_unique (H.frontier.valid.nonempty _ hm) (H.isFilling hm) hw
    rw [he]
    change G (H.filling hm) ∈ D x ↔ F w ∈ D x
    have hFcut : F (H.filling hm) = G (H.filling hm) := by
      simp only [F, G, finiteRetainedMarkedReadout, finiteRetainedMarkedReadoutAt, ite_eq_left hfinite]
    rw [← hFcut]
    exact measurable_isoInvariant (measurable_finiteRetainedMarkedReadout ℓ cutoff (hD x)) hiso
  have tagObs (hs : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u n))
      {d : List u.Dart} (hd : (layerAlgorithm.explore u n).holes[j.val]? = some d)
      {w : BMap} (hw : IsFilling d w.toRootedMap) : O j u ∈ B ↔ G w ∈ B := by
    by_cases h : B = univ
    · simp [h]
    obtain ⟨H, hm, he⟩ := obs hs j (Or.inl ⟨rfl, h⟩) hd
    rw [he]
    change retainedMarkedReadout ℓ cutoff 0 0 [] (H.filling hm) ∈ B ↔
      retainedMarkedReadout ℓ cutoff 0 0 [] w ∈ B
    rw [retainedMarkedReadout_eq_of_approximantIso (cut_hasFiniteApproximants hu.1 _ _ hm H)
      (filling_unique (H.frontier.valid.nonempty _ hm) (H.isFilling hm) hw) ℓ cutoff 0 0 []]
  apply propext
  constructor
  · rintro ⟨⟨⟨hs, hinf, hall⟩, ht⟩, hB', hD'⟩
    refine ⟨⟨hs, hinf, ?_⟩, ht⟩
    intro i d hi hd
    obtain ⟨w, _, hw⟩ := hall i d hi hd
    refine ⟨w, ?_, hw⟩
    change w ∈ (if i = j.val then S else C i)
    by_cases hj : i = j.val
    · subst i
      rw [ite_eq_left rfl]
      exact (tagObs hs hd hw).mp hB'
    · rw [ite_eq_right hj]
      by_cases hh : i ∈ range k'
      · obtain ⟨x, hx⟩ := hh
        change (k x).val = i at hx
        subst i
        rw [htest]
        exact (sideObs hs x hd (sideFin hinf hs (hk x) hd) hw).mp (hD' x)
      · simp only [C, dite_eq_right hh, mem_univ]
  · rintro ⟨⟨hs, hinf, hall⟩, ht⟩
    refine ⟨⟨⟨hs, hinf, ?_⟩, ht⟩, ?_, ?_⟩
    · intro i d hi hd
      obtain ⟨w, _, hw⟩ := hall i d hi hd
      exact ⟨w, mem_univ _, hw⟩
    · have hlt : j.val < (layerAlgorithm.explore u n).holes.length := (same_hole_count hs) ▸ j.isLt
      have hd := List.getElem?_eq_getElem hlt
      obtain ⟨w, hwB, hw⟩ := hall j.val _ (notMem_empty _) hd
      change w ∈ (if j.val = j.val then S else C j.val) at hwB
      rw [ite_eq_left rfl] at hwB
      exact (tagObs hs hd hw).mpr hwB
    · intro x
      have hlt : (k x).val < (layerAlgorithm.explore u n).holes.length := (same_hole_count hs) ▸ (k x).isLt
      have hd := List.getElem?_eq_getElem hlt
      obtain ⟨w, hwD, hw⟩ := hall (k x).val _ (notMem_empty _) hd
      have hn : (k x).val ≠ j.val := fun h => hk x (Fin.ext h)
      change w ∈ (if (k x).val = j.val then S else C (k x).val) at hwD
      rw [ite_eq_right hn, htest] at hwD
      exact (sideObs hs x hd (sideFin hinf hs (hk x) hd) hw).mpr hwD

/-- The mixed readout rectangle when the tagged address is retained. -/
theorem measure_infinite_markedDaughter_readout_rectangle
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (U : ℕ → Measure BMap) (hU : ∀ l ≥ 1, IsInfiniteBoltzmann q l (U l))
    {ℓ birth slot r₀ n cutoff : ℕ} {m : BMap} [Finite m.Dart] (hℓ : 0 < ℓ) (hp : m.perimeter = 2*ℓ)
    (j : Fin (layerAlgorithm.explore m n).holes.length)
    {v : BMap} (hv : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore v n))
    (hmark : InfiniteLayerSupport v ∧ infiniteSlot layerAlgorithm v n j.val)
    (hstop : MarkedDaughterStop (fun d => (v.inside d).Infinite) birth slot r₀ n j.val)
    {I : Type*} [Fintype I] (k : I ↪ Fin (layerAlgorithm.explore m n).holes.length)
    (hk : ∀ i, k i ≠ j) (a : Fin (layerAlgorithm.explore m n).holes.length → List Bool)
    (r : Fin (layerAlgorithm.explore m n).holes.length → ℕ)
    (hlabel : ∀ i, (i = j ∨ i ∈ range k) → retainedSlotAddress layerAlgorithm m cutoff n i.val = some (a i))
    (hr : ∀ i, (i = j ∨ i ∈ range k) → ∀ d ∈ (layerAlgorithm.explore m n).holes[i], boundarySideHeight m d = r i)
    (hbefore : ∀ i, (i = j ∨ i ∈ range k) → ∀ t < n, ¬ LayerSettled (r i) (layerAlgorithm.explore m t))
    {B : Set RetainedMarkedReadout} (hB : MeasurableSet B)
    (D : I → Set RetainedMarkedReadout) (hD : ∀ i, MeasurableSet (D i)) :
    let E := {u : BMap | u ∈ IndexedFillingEvent (m := m) layerAlgorithm n j (fun _ => univ) ∧
      MarkedDaughterStop (fun d => (u.inside d).Infinite) birth slot r₀ n j.val}
    let L (i : Fin (layerAlgorithm.explore m n).holes.length) :=
      (layerAlgorithm.explore m n).holes[i].length / 2
    let F := finiteRetainedMarkedReadout ℓ cutoff
    let O (i) (u : BMap) := retainedMarkedReadout ℓ cutoff n (r i) (a i) u
    U ℓ {u | u ∈ E ∧ O j u ∈ B ∧ ∀ i, O (k i) u ∈ D i} =
      U ℓ E * (((U (L j)).map (retainedMarkedReadout ℓ cutoff 0 0 [])) B *
         ∏ i, ((boltzmannLaw q (L (k i))).map F) (D i)) :=
  measure_infinite_markedDaughter_readout_rectangle_optional_tag hq U hU hℓ hp j hv hmark hstop k hk a r hB
    (fun i hi => hlabel i (hi.imp And.left id))
    (fun i hi => hr i (hi.imp And.left id))
    (fun i hi => hbefore i (hi.imp And.left id)) D hD

/-- The selected ordinary readouts and the infinite tagged readout have
their product law after conditioning on a positive-mass stopped history. -/
theorem map_infinite_markedDaughter_readout_row
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (U : ℕ → Measure BMap) (hU : ∀ l ≥ 1, IsInfiniteBoltzmann q l (U l))
    {ℓ birth slot r₀ n cutoff : ℕ} {m : BMap} [Finite m.Dart] (hℓ : 0 < ℓ) (hp : m.perimeter = 2*ℓ)
    (j : Fin (layerAlgorithm.explore m n).holes.length)
    {v : BMap} (hv : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore v n))
    (hmark : InfiniteLayerSupport v ∧ infiniteSlot layerAlgorithm v n j.val)
    (hstop : MarkedDaughterStop (fun d => (v.inside d).Infinite) birth slot r₀ n j.val)
    {I : Type*} [Fintype I] (k : I ↪ Fin (layerAlgorithm.explore m n).holes.length)
    (hk : ∀ i, k i ≠ j) (a : Fin (layerAlgorithm.explore m n).holes.length → List Bool)
    (r : Fin (layerAlgorithm.explore m n).holes.length → ℕ)
    (hlabel : ∀ i, (i = j ∨ i ∈ range k) → retainedSlotAddress layerAlgorithm m cutoff n i.val = some (a i))
    (hr : ∀ i, (i = j ∨ i ∈ range k) → ∀ d ∈ (layerAlgorithm.explore m n).holes[i], boundarySideHeight m d = r i)
    (hbefore : ∀ i, (i = j ∨ i ∈ range k) → ∀ t < n, ¬ LayerSettled (r i) (layerAlgorithm.explore m t))
    (hmass : U ℓ {u : BMap | u ∈ IndexedFillingEvent (m := m) layerAlgorithm n j (fun _ => univ) ∧
      MarkedDaughterStop (fun d => (u.inside d).Infinite) birth slot r₀ n j.val} ≠ 0) :
    let E := {u : BMap | u ∈ IndexedFillingEvent (m := m) layerAlgorithm n j (fun _ => univ) ∧
      MarkedDaughterStop (fun d => (u.inside d).Infinite) birth slot r₀ n j.val}
    let L (i : Fin (layerAlgorithm.explore m n).holes.length) :=
      (layerAlgorithm.explore m n).holes[i].length / 2
    let F := finiteRetainedMarkedReadout ℓ cutoff
    let O (i) (u : BMap) := retainedMarkedReadout ℓ cutoff n (r i) (a i) u
    let μ := U ℓ
    let G (u : BMap) : Option I → RetainedMarkedReadout := fun i =>
      i.elim (O j u) (fun i => O (k i) u)
    let Q (i : Option I) : Measure RetainedMarkedReadout :=
      i.elim ((U (L j)).map (retainedMarkedReadout ℓ cutoff 0 0 []))
        (fun i => (boltzmannLaw q (L (k i))).map F)
    (((μ E)⁻¹ • μ.restrict E).map G) = Measure.pi Q := by
  intro E L F O μ G Q
  have hpos (i) : 0 < L i := hole_halfPerimeter_pos
    (frontier_of_reachable (perimeter_pos m) (explore_reachable layerAlgorithm m n))
    (List.getElem_mem i.isLt)
  have sup (l) (hl : 0 < l) : ∀ᵐ u ∂U l, HasFiniteApproximants u ∧ u.perimeter = 2*l :=
    (ae_hasFiniteApproximants (hU l hl)).and (P66.ae_perimeter_infiniteBoltzmann hq layerAlgorithm hl (hU l hl))
  let : IsProbabilityMeasure μ := (hU ℓ hℓ).1
  let (i : Option I) : IsProbabilityMeasure (Q i) := by
    cases i with
    | none =>
      let : IsProbabilityMeasure (U (L j)) := (hU _ (hpos j)).1
      exact (Measure.isProbabilityMeasure_map_iff
        (aemeasurable_retainedMarkedReadout (sup _ (hpos j)) ℓ cutoff 0 0 [])).2 inferInstance
    | some i =>
      let : IsProbabilityMeasure (boltzmannLaw q (L (k i))) :=
        N12.boltzmannLaw_prob q (hpos _) (partWfull_pos hq (hpos _)) (partWfull_ne_top hq (hpos _)).lt_top
      exact (Measure.isProbabilityMeasure_map_iff
        (measurable_finiteRetainedMarkedReadout ℓ cutoff).aemeasurable).2 inferInstance
  have hG : AEMeasurable G μ := aemeasurable_pi_iff.mpr fun i => by
    cases i with
    | none => exact aemeasurable_retainedMarkedReadout (sup ℓ hℓ) ℓ cutoff n (r j) (a j)
    | some i => exact aemeasurable_retainedMarkedReadout (sup ℓ hℓ) ℓ cutoff n (r (k i)) (a (k i))
  change μ E ≠ 0 at hmass
  symm
  apply Measure.pi_eq
  intro B hB
  have htest := MeasurableSet.pi countable_univ fun i (_ : i ∈ (univ : Set (Option I))) => hB i
  have hGr := hG.mono_measure (Measure.restrict_le_self (s := E))
  rw [Measure.map_apply_of_aemeasurable (hGr.smul_measure (μ E)⁻¹) htest,
    Measure.smul_apply, smul_eq_mul, Measure.restrict_apply₀ (hGr.nullMeasurableSet_preimage htest)]
  have he : G ⁻¹' univ.pi B ∩ E =
      {u | u ∈ E ∧ O j u ∈ B none ∧ ∀ i, O (k i) u ∈ B (some i)} := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_univ_pi, G, mem_ofPred_eq, Option.forall]
    exact and_comm
  change (μ E)⁻¹ * μ (G ⁻¹' univ.pi B ∩ E) = _
  rw [he, measure_infinite_markedDaughter_readout_rectangle hq U hU hℓ hp j hv hmark hstop k hk a r
    hlabel hr hbefore (hB none) (fun i => B (some i)) (fun i => hB (some i)),
    ← mul_assoc, ENNReal.inv_mul_cancel hmass (measure_ne_top μ E), one_mul, Fintype.prod_option]
  rfl

end GrowthFragmentationMartingales.T68W
