/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.MarkedContinuationCodes

public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open GrowthFragmentationMartingales.T68 GrowthFragmentationMartingales.T68R
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

/-- Cut data of the two addressed children at the common settled layer. -/
structure SiblingRestartGeometry (m : BMap) (cutoff n : ℕ) (a : List Bool) where
  height : ℕ
  settled : FirstSettled m (height + 1) n
  slot : Bool ↪ Fin (layerAlgorithm.explore m n).holes.length
  address : ∀ b, retainedSlotAddress layerAlgorithm m cutoff n (slot b).val = some (a ++ [b])
  level : ∀ b, ∀ d ∈ (layerAlgorithm.explore m n).holes[(slot b).val],
    boundarySideHeight m d = height + 1

/-- A finite representative records the restart height and both
continuation slots of the actual sibling stop. -/
theorem nonempty_siblingRestartGeometry {m : BMap} [Finite m.Dart]
    {cutoff n j : ℕ} {a : List Bool} (h : SiblingContinuationStop cutoff a m n j) :
    Nonempty (SiblingRestartGeometry m cutoff n a) := by
  obtain ⟨_, r, _, _, I, _, _, _, hn, _, _, hrows⟩ := h
  have hh (b : Bool) : I b < (layerAlgorithm.explore m n).holes.length := by
    obtain ⟨c, hc, _⟩ := (hrows b).2
    exact (List.getElem?_eq_some_iff.mp hc).1
  let J (b : Bool) : Fin (layerAlgorithm.explore m n).holes.length := ⟨I b, hh b⟩
  have hi : Function.Injective J := by
    intro b b' he
    have H := congrArg (fun i : Fin (layerAlgorithm.explore m n).holes.length =>
      retainedSlotAddress layerAlgorithm m cutoff n i.val) he
    change retainedSlotAddress layerAlgorithm m cutoff n (I b) =
      retainedSlotAddress layerAlgorithm m cutoff n (I b') at H
    rw [(hrows b).1, (hrows b').1] at H
    exact List.singleton_inj.mp (List.append_cancel_left (Option.some.inj H))
  refine ⟨⟨r, hn, ⟨J, hi⟩, fun b => (hrows b).1, ?_⟩⟩
  intro b d hd
  obtain ⟨c, hc, hlevel⟩ := (hrows b).2
  have hcb : c = (layerAlgorithm.explore m n).holes[(J b).val] :=
    Option.some.inj (hc.symm.trans (List.getElem?_eq_getElem (hh b)))
  subst c
  have V := valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m n)
  have he := exploredHeight_eq (layerAlgorithm_exploredPath m n _
    (V.right_side _ (List.getElem_mem (J b).isLt) d hd))
  exact WithTop.coe_injective (he.symm.trans (hlevel d hd))

/-- The selected perimeter on a finite representative is the mass
at the same address in every realization of the cylinder. -/
theorem siblingContinuationHalfPerim_eq_of_geometry {m u : BMap} [Finite m.Dart]
    {cutoff n k : ℕ} {a : List Bool} (G : SiblingRestartGeometry m cutoff n a)
    (hstop : SiblingContinuationStop cutoff a m n k)
    (h : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u n)) (b : Bool) :
    siblingContinuationHalfPerim u cutoff a b =
      (layerAlgorithm.explore m n).holes[(G.slot b).val].length / 2 := by
  let i := G.slot b
  have hi : i.val < (layerAlgorithm.explore u n).holes.length := (same_hole_count h) ▸ i.isLt
  have ha := (retainedSlotAddress_eq_of_finite_history h).trans (G.address b)
  rw [siblingContinuationHalfPerim_eq_of_stop
    ((siblingContinuationStop_iff_of_finite_history h).mp hstop) ⟨i.val, hi⟩ ha]
  obtain ⟨f, hf⟩ := h
  have he := congrArg (fun l : List (List u.Dart) => l[i.val]?) hf.holes
  rw [List.getElem?_eq_getElem hi, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
    Option.map_some, Option.some.injEq] at he
  simp only [he, List.length_map, i]

/-- The selected cylinder supplies a common settled sibling geometry
on a finite representative of the marked history. -/
theorem exists_siblingRestartGeometry_of_cylinder {W : Type*}
    {m : W → BMap} {M : W → ℕ → ℕ → Prop} {l cutoff : ℕ} {a : List Bool}
    (hmark : ∀ {w n j}, M w n j → j < (layerAlgorithm.explore (m w) n).holes.length)
    (E : MarkedStopCylinder layerAlgorithm l m M
      (fun w n _ => ∃ k, SiblingContinuationStop cutoff a (m w) n k)) :
    ∃ (v : BMap) (_ : Finite v.Dart) (n : ℕ) (j : Fin (layerAlgorithm.explore v n).holes.length)
      (_G : SiblingRestartGeometry v cutoff n a) (w : W),
      v.perimeter = 2*l ∧ (∃ k, SiblingContinuationStop cutoff a v n k) ∧
      (layerAlgorithm.explore v n).Same (layerAlgorithm.explore (m w) n) ∧ M w n j.val ∧
      E.val = {u | (layerAlgorithm.explore v n).Same (layerAlgorithm.explore (m u) n) ∧ M u n j.val} := by
  obtain ⟨x, n, j, ⟨w, hw, hm, k, hk⟩, hE⟩ := E.property
  let v := Quotient.out x.val
  let hv : Finite v.Dart := allMapClasses_out_finite x
  let : Finite v.Dart := hv
  have hp : v.perimeter = 2*l := by
    obtain ⟨t, ht⟩ := mem_iUnion.mp x.property
    exact (P61.mapClass_out_constraints (⟨x.val, ht⟩ : mapClasses l t)).2.1
  have hj : j < (layerAlgorithm.explore v n).holes.length :=
    (same_hole_count hw).symm ▸ hmark hm
  have hk' := (siblingContinuationStop_iff_of_finite_history hw).mpr hk
  obtain ⟨G⟩ := nonempty_siblingRestartGeometry hk'
  exact ⟨v, hv, n, ⟨j, hj⟩, G, w, hp, ⟨k, hk'⟩, hw, hm, hE⟩

private noncomputable def siblingChosenAddress {m : BMap} {cutoff n : ℕ} {a : List Bool}
    (G : SiblingRestartGeometry m cutoff n a) (i : Fin (layerAlgorithm.explore m n).holes.length) :=
  if h : i ∈ range G.slot then a ++ [h.choose] else []

private noncomputable def siblingChosenTest {m : BMap} {cutoff n : ℕ} {a : List Bool}
    (G : SiblingRestartGeometry m cutoff n a) (C : Bool → Set RetainedMarkedReadout)
    (i : Fin (layerAlgorithm.explore m n).holes.length) : Set RetainedMarkedReadout :=
  if h : i ∈ range G.slot then C h.choose else univ

private theorem siblingChosenAddress_slot {m : BMap} {cutoff n : ℕ} {a : List Bool}
    (G : SiblingRestartGeometry m cutoff n a) (b : Bool) :
    siblingChosenAddress G (G.slot b) = a ++ [b] := by
  let h : G.slot b ∈ range G.slot := ⟨b, rfl⟩
  rw [siblingChosenAddress, dite_eq_left h, G.slot.injective h.choose_spec]

private theorem siblingChosenTest_slot {m : BMap} {cutoff n : ℕ} {a : List Bool}
    (G : SiblingRestartGeometry m cutoff n a) (C : Bool → Set RetainedMarkedReadout) (b : Bool) :
    siblingChosenTest G C (G.slot b) = C b := by
  let h : G.slot b ∈ range G.slot := ⟨b, rfl⟩
  rw [siblingChosenTest, dite_eq_left h, G.slot.injective h.choose_spec]

private theorem measurableSet_siblingChosenTest {m : BMap} {cutoff n : ℕ} {a : List Bool}
    (G : SiblingRestartGeometry m cutoff n a) {C : Bool → Set RetainedMarkedReadout}
    (hC : ∀ b, MeasurableSet (C b)) (i : Fin (layerAlgorithm.explore m n).holes.length) :
    MeasurableSet (siblingChosenTest G C i) := by
  unfold siblingChosenTest
  split
  · exact hC _
  · exact MeasurableSet.univ

private theorem siblingChosenTest_mem_iff {m : BMap} {cutoff n : ℕ} {a : List Bool}
    (G : SiblingRestartGeometry m cutoff n a) (C : Bool → Set RetainedMarkedReadout)
    (j : Fin (layerAlgorithm.explore m n).holes.length)
    (f : Fin (layerAlgorithm.explore m n).holes.length → RetainedMarkedReadout) :
    (f j ∈ siblingChosenTest G C j ∧
      ∀ b : {b : Bool // G.slot b ≠ j}, f (G.slot b.val) ∈ C b.val) ↔
      ∀ b : Bool, f (G.slot b) ∈ C b := by
  constructor
  · intro h b
    by_cases hb : G.slot b = j
    · have he := h.1
      rwa [← hb, siblingChosenTest_slot] at he
    · exact h.2 ⟨b, hb⟩
  · intro h
    refine ⟨?_, fun b => h b.val⟩
    by_cases hj : j ∈ range G.slot
    · rw [← hj.choose_spec, siblingChosenTest_slot]
      exact h hj.choose
    · rw [siblingChosenTest, dite_eq_right hj]
      exact mem_univ _

private theorem siblingChosenTest_prod {m : BMap} {cutoff n : ℕ} {a : List Bool}
    (G : SiblingRestartGeometry m cutoff n a) (C : Bool → Set RetainedMarkedReadout)
    (j : Fin (layerAlgorithm.explore m n).holes.length) (L : Measure RetainedMarkedReadout)
    [IsProbabilityMeasure L] (Q : Bool → Measure RetainedMarkedReadout) :
    L (siblingChosenTest G C j) * (∏ b : {b : Bool // G.slot b ≠ j}, Q b.val (C b.val)) =
      ∏ b, (if G.slot b = j then L else Q b) (C b) := by
  let f (b : Bool) := (if G.slot b = j then L else Q b) (C b)
  change _ = ∏ b, f b
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun b => G.slot b = j) f]
  congr 1
  · by_cases hj : j ∈ range G.slot
    · rw [siblingChosenTest, dite_eq_left hj]
      have huniq : ∀ b : {b : Bool // G.slot b = j}, b = ⟨hj.choose, hj.choose_spec⟩ :=
        fun b => Subtype.ext (G.slot.injective (b.property.trans hj.choose_spec.symm))
      let : Unique {b : Bool // G.slot b = j} := ⟨⟨hj.choose, hj.choose_spec⟩, huniq⟩
      rw [Fintype.prod_unique]
      exact (congrArg (fun μ : Measure RetainedMarkedReadout => μ (C hj.choose))
        (ite_eq_left hj.choose_spec)).symm
    · rw [siblingChosenTest, dite_eq_right hj, measure_univ]
      let : IsEmpty {b : Bool // G.slot b = j} := ⟨fun b => hj ⟨b.val, b.property⟩⟩
      exact (Finset.prod_of_isEmpty _).symm
  · exact Finset.prod_congr rfl fun b _ => by simp [f, b.property]

theorem siblingReadout_eq_restore {m u : BMap} [Finite m.Dart] {l cutoff n : ℕ}
    {a : List Bool} (G : SiblingRestartGeometry m cutoff n a)
    (hu : HasFiniteApproximants u) (hs : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u n))
    (b : Bool) :
    retainedMarkedReadout l cutoff 0 0 (a ++ [b]) u =
      restoreRestartPrefix (G.height + 1) (fun h v => retainedLabelAt l cutoff h m ((a ++ [b]) ++ v))
        (retainedMarkedReadout l cutoff n (G.height + 1) (a ++ [b]) u) := by
  obtain ⟨f, hf⟩ := hs
  obtain ⟨hl, he⟩ := retainedSlotAddress_spec (G.address b)
  let d := (retainedAddresses layerAlgorithm m cutoff n)[(G.slot b).val].1
  have hd : (d, some (a ++ [b])) ∈ retainedAddresses layerAlgorithm m cutoff n := by
    rw [← he, Prod.mk.eta]
    exact List.getElem_mem hl
  have hc : (d.map (across f), some (a ++ [b])) ∈ retainedAddresses layerAlgorithm u cutoff n := by
    rw [retainedAddresses_map_of_history_iso layerAlgorithm cutoff hf n le_rfl]
    exact List.mem_map_of_mem hd
  exact retainedMarkedReadout_eq_restoreRestartPrefix hu G.settled ⟨f, hf⟩ hc

/-- At the selected infinite sibling cylinder the two restarted
binary readouts have their product law. The infinite law is used
only at the selected slot if that slot is one of the two siblings. -/
theorem measure_infiniteSibling_ambient_rectangle
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (U : ℕ → Measure BMap) (hU : ∀ l ≥ 1, IsInfiniteBoltzmann q l (U l))
    {l cutoff : ℕ} (hl : 0 < l) {a : List Bool}
    (E : MarkedStopCylinder layerAlgorithm l id
      (fun u n j => InfiniteLayerSupport u ∧ infiniteSlot layerAlgorithm u n j)
      (fun u n _ => ∃ k, SiblingContinuationStop cutoff a u n k)) :
    ∃ (p : Bool → ℕ) (tagged : Bool → Prop)
      (restore : Bool → RetainedMarkedReadout → RetainedMarkedReadout),
      (∀ b, 0 < p b) ∧ (∀ b, Measurable (restore b)) ∧
      (∀ u ∈ E.val, ∀ b, p b = siblingContinuationHalfPerim u cutoff a b) ∧
      ∀ (C : Bool → Set RetainedMarkedReadout), (∀ b, MeasurableSet (C b)) →
      U l {u | u ∈ E.val ∧ ∀ b, retainedMarkedReadout l cutoff 0 0 (a ++ [b]) u ∈ C b} =
        U l E.val * ∏ b, (if tagged b then (U (p b)).map (retainedMarkedReadout l cutoff 0 0 [])
          else (boltzmannLaw q (p b)).map (finiteRetainedMarkedReadout l cutoff))
            (restore b ⁻¹' C b) := by
  obtain ⟨m, hm, n, j, G, w, hp, ⟨k₀, hk₀⟩, hw, hwm, hE⟩ :=
    exists_siblingRestartGeometry_of_cylinder (fun h => h.2.1) E
  let : Finite m.Dart := hm
  let r := G.height + 1
  let L (i : Fin (layerAlgorithm.explore m n).holes.length) := (layerAlgorithm.explore m n).holes[i].length / 2
  have hL (i) : 0 < L i := hole_halfPerimeter_pos
    (frontier_of_reachable (perimeter_pos m) (explore_reachable layerAlgorithm m n))
    (List.getElem_mem i.isLt)
  let R (b : Bool) := restoreRestartPrefix r (fun h v => retainedLabelAt l cutoff h m ((a ++ [b]) ++ v))
  refine ⟨L ∘ G.slot, fun b => G.slot b = j, R, fun b => hL (G.slot b),
    fun b => measurable_restoreRestartPrefix _ _, ?_, ?_⟩
  · intro u hu b
    rw [hE] at hu
    exact (siblingContinuationHalfPerim_eq_of_geometry G hk₀ hu.1 b).symm
  intro C hC
  let D (b : Bool) := R b ⁻¹' C b
  have hD (b) : MeasurableSet (D b) := measurable_restoreRestartPrefix _ _ (hC b)
  let I := {b : Bool // G.slot b ≠ j}
  let k : I ↪ Fin (layerAlgorithm.explore m n).holes.length :=
    ⟨fun b => G.slot b.val, fun _ _ he => Subtype.ext (G.slot.injective he)⟩
  let A := siblingChosenAddress G
  let T := siblingChosenTest G D j
  have hslot (i : Fin (layerAlgorithm.explore m n).holes.length)
      (hi : (i = j ∧ T ≠ univ) ∨ i ∈ range k) : ∃ b, G.slot b = i := by
    rcases hi with ⟨rfl, hi⟩ | ⟨b, rfl⟩
    · by_contra hn
      exact hi (dite_eq_right hn)
    · exact ⟨b.val, rfl⟩
  have haddr (i) (hi : (i = j ∧ T ≠ univ) ∨ i ∈ range k) :
      retainedSlotAddress layerAlgorithm m cutoff n i.val = some (A i) := by
    obtain ⟨b, rfl⟩ := hslot i hi
    rw [show A (G.slot b) = _ from siblingChosenAddress_slot G b]
    exact G.address b
  have hlev (i) (hi : (i = j ∧ T ≠ univ) ∨ i ∈ range k) :
      ∀ d ∈ (layerAlgorithm.explore m n).holes[i], boundarySideHeight m d = r := by
    obtain ⟨b, rfl⟩ := hslot i hi
    exact G.level b
  let S := {u : BMap | u ∈ IndexedFillingEvent (m := m) layerAlgorithm n j (fun _ => univ) ∧
    MarkedDaughterStop (fun d => (u.inside d).Infinite) n j.val G.height n j.val}
  have hwstop := infinite_markedDaughterStop_of_settled hwm.1 hwm.2
    ((firstSettled_iff_of_same hw).mp G.settled).1
  have htest := measure_infinite_markedDaughter_readout_rectangle_optional_tag hq U hU hl hp j hw
    hwm hwstop k (fun b => b.property) A (fun _ => r) (measurableSet_siblingChosenTest G hD j)
    haddr hlev (fun _ _ => G.settled.2) (fun b => D b.val) (fun b => hD b.val)
  have hevent : E.val =ᵐ[U l] S := by
    filter_upwards [ae_infiniteLayerSupport hq hl (hU l hl)] with u hu
    apply propext
    rw [hE]
    constructor
    · rintro ⟨hs, _, hmark⟩
      have K := explore_cutGeometry layerAlgorithm n hs hu.1
      exact ⟨⟨hs, hmark.2, fun _ _ _ hd => ⟨K.filling (List.mem_of_getElem? hd), mem_univ _, K.isFilling _⟩⟩,
        infinite_markedDaughterStop_of_settled hu hmark ((firstSettled_iff_of_same hs).mp G.settled).1⟩
    · rintro ⟨⟨hs, hmark, _⟩, _⟩
      exact ⟨hs, hu, (same_hole_count hs) ▸ j.isLt, hmark⟩
  have hmass := measure_congr hevent
  have heq : U l {u | u ∈ E.val ∧ ∀ b, retainedMarkedReadout l cutoff 0 0 (a ++ [b]) u ∈ C b} =
      U l {u | u ∈ S ∧ retainedMarkedReadout l cutoff n r (A j) u ∈ T ∧
        ∀ b : I, retainedMarkedReadout l cutoff n r (A (k b)) u ∈ D b.val} := by
    apply measure_congr
    filter_upwards [hevent, ae_hasFiniteApproximants (hU l hl)] with u hu happ
    apply propext
    change (u ∈ E.val) = (u ∈ S) at hu
    change (u ∈ E.val ∧ _) ↔ (u ∈ S ∧ _)
    rw [hu]
    refine and_congr_right fun (hs : u ∈ S) => ?_
    have he (b : Bool) : retainedMarkedReadout l cutoff 0 0 (a ++ [b]) u ∈ C b ↔
        retainedMarkedReadout l cutoff n r (A (G.slot b)) u ∈ D b := by
      rw [show A (G.slot b) = _ from siblingChosenAddress_slot G b,
        siblingReadout_eq_restore (l := l) G happ hs.1.1 b]
      rfl
    exact (forall_congr' he).trans
      (siblingChosenTest_mem_iff G D j (fun i => retainedMarkedReadout l cutoff n r (A i) u)).symm
  have hpos := hL j
  let Q := (U (L j)).map (retainedMarkedReadout l cutoff 0 0 [])
  let : IsProbabilityMeasure (U (L j)) := (hU _ hpos).1
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
    (aemeasurable_retainedMarkedReadout ((ae_hasFiniteApproximants (hU _ hpos)).and
      (P66.ae_perimeter_infiniteBoltzmann hq layerAlgorithm hpos (hU _ hpos))) l cutoff 0 0 [])).2 inferInstance
  rw [heq, htest, hmass]
  apply congrArg (U l S * ·)
  refine (siblingChosenTest_prod G D j Q
    (fun b => (boltzmannLaw q (L (G.slot b))).map (finiteRetainedMarkedReadout l cutoff))).trans ?_
  apply Finset.prod_congr rfl
  intro b _
  have aux (hb : G.slot b = j) : Q = (U (L (G.slot b))).map (retainedMarkedReadout l cutoff 0 0 []) := by
    rw [hb]
  by_cases hb : G.slot b = j
  · simpa only [Function.comp_apply, ite_eq_left hb] using congrArg (fun M => M (D b)) (aux hb)
  · simp only [Function.comp_apply, ite_eq_right hb, D]

/-- At the selected pointed sibling cylinder the two restarted
binary readouts have their product law. The pointed law is used
only at the selected slot if that slot is one of the two siblings. -/
theorem measure_pointedSibling_ambient_rectangle_with_prefix
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {l cutoff : ℕ} {a : List Bool}
    (E : MarkedStopCylinder layerAlgorithm l PMap.map
      (fun u n j => Finite u.map.Dart ∧ pointedSlot layerAlgorithm u n j)
      (fun u n _ => ∃ k, SiblingContinuationStop cutoff a u.map n k)) :
    ∃ (p : Bool → ℕ) (tagged : Bool → Prop)
      (restore : Bool → RetainedMarkedReadout → RetainedMarkedReadout),
      ∃ (r n : ℕ) (prefixPath : Bool → ℕ → List Bool → ℝ),
      (∀ u ∈ E.val, FirstSettled u.map r n) ∧
      (∀ u ∈ E.val, ∀ b, tagged b ↔ ∃ i, pointedSlot layerAlgorithm u n i ∧
        retainedSlotAddress layerAlgorithm u.map cutoff n i = some (a ++ [b])) ∧
      (∀ b, restore b = restoreRestartPrefix r (prefixPath b)) ∧
      (∀ b, 0 < p b) ∧ (∀ b, Measurable (restore b)) ∧
      (∀ u ∈ E.val, ∀ b, p b = siblingContinuationHalfPerim u.map cutoff a b) ∧
      ∀ (C : Bool → Set RetainedMarkedReadout), (∀ b, MeasurableSet (C b)) →
      pointedBoltzmannLaw q l {u | u ∈ E.val ∧ ∀ b, retainedMarkedReadout l cutoff 0 0 (a ++ [b]) u.map ∈ C b} =
        pointedBoltzmannLaw q l E.val * ∏ b, (if tagged b then ((pointedBoltzmannLaw q (p b)).map (fun u => finiteRetainedMarkedReadout l cutoff u.map))
          else (boltzmannLaw q (p b)).map (finiteRetainedMarkedReadout l cutoff))
            (restore b ⁻¹' C b) := by
  obtain ⟨m, hm, n, j, G, w, hp, ⟨k₀, hk₀⟩, hw, hwm, hE⟩ :=
    exists_siblingRestartGeometry_of_cylinder (fun h => h.2.1) E
  let : Finite m.Dart := hm
  let r := G.height + 1
  let L (i : Fin (layerAlgorithm.explore m n).holes.length) := (layerAlgorithm.explore m n).holes[i].length / 2
  have hL (i) : 0 < L i := hole_halfPerimeter_pos
    (frontier_of_reachable (perimeter_pos m) (explore_reachable layerAlgorithm m n))
    (List.getElem_mem i.isLt)
  let R (b : Bool) := restoreRestartPrefix r (fun h v => retainedLabelAt l cutoff h m ((a ++ [b]) ++ v))
  refine ⟨L ∘ G.slot, fun b => G.slot b = j, R, r, n, (fun b h v => retainedLabelAt l cutoff h m ((a ++ [b]) ++ v)),
    ?_, ?_, fun _ => rfl, fun b => hL (G.slot b),
    fun b => measurable_restoreRestartPrefix _ _, ?_, ?_⟩
  · intro u hu
    rw [hE] at hu
    exact (firstSettled_iff_of_same hu.1).mp G.settled
  · intro u hu b
    rw [hE] at hu
    have H := (retainedSlotAddress_eq_of_finite_history hu.1).trans (G.address b)
    have hmark : pointedSlot layerAlgorithm u n j.val := hu.2.2
    let : Finite u.map.Dart := hu.2.1
    constructor
    · intro he
      exact ⟨j.val, hmark, congrArg (fun k : Fin (layerAlgorithm.explore m n).holes.length =>
        retainedSlotAddress layerAlgorithm u.map cutoff n k.val) he ▸ H⟩
    · rintro ⟨i, hi, haddr⟩
      let F := frontier_of_reachable (perimeter_pos u.map) (explore_reachable layerAlgorithm u.map n)
      let c := (layerAlgorithm.explore u.map n).holes[i]'hi.1
      let d := (layerAlgorithm.explore u.map n).holes[j.val]'hmark.1
      have hc : (layerAlgorithm.explore u.map n).holes[i]? = some c := List.getElem?_eq_getElem hi.1
      have hd : (layerAlgorithm.explore u.map n).holes[j.val]? = some d := List.getElem?_eq_getElem hmark.1
      have hcd : c = d := pointed_hole_unique layerAlgorithm u n (List.mem_of_getElem? hc)
        (List.mem_of_getElem? hd) (hi.2 c hc).1 (hmark.2 d hd).1
      obtain rfl : i = j.val := P66.frontier_slot_eq F hc (hcd.symm ▸ hd)
      obtain ⟨h₁, hh₁⟩ := retainedSlotAddress_spec H
      obtain ⟨h₂, hh₂⟩ := retainedSlotAddress_spec haddr
      have hi := retainedAddresses_index_unique layerAlgorithm u.map cutoff n
        ⟨(G.slot b).val, h₁⟩ ⟨j.val, h₂⟩ (a ++ [b]) hh₁ hh₂
      exact Fin.ext (congrArg (fun k : Fin (retainedAddresses layerAlgorithm u.map cutoff n).length => k.val) hi)
  · intro u hu b
    rw [hE] at hu
    exact (siblingContinuationHalfPerim_eq_of_geometry G hk₀ hu.1 b).symm
  intro C hC
  let D (b : Bool) := R b ⁻¹' C b
  have hD (b) : MeasurableSet (D b) := measurable_restoreRestartPrefix _ _ (hC b)
  let I := {b : Bool // G.slot b ≠ j}
  let k : I ↪ Fin (layerAlgorithm.explore m n).holes.length :=
    ⟨fun b => G.slot b.val, fun _ _ he => Subtype.ext (G.slot.injective he)⟩
  let A := siblingChosenAddress G
  let T := siblingChosenTest G D j
  have hslot (i : Fin (layerAlgorithm.explore m n).holes.length)
      (hi : (i = j ∧ T ≠ univ) ∨ i ∈ range k) : ∃ b, G.slot b = i := by
    rcases hi with ⟨rfl, hi⟩ | ⟨b, rfl⟩
    · by_contra hn
      exact hi (dite_eq_right hn)
    · exact ⟨b.val, rfl⟩
  have haddr (i) (hi : (i = j ∧ T ≠ univ) ∨ i ∈ range k) :
      retainedSlotAddress layerAlgorithm m cutoff n i.val = some (A i) := by
    obtain ⟨b, rfl⟩ := hslot i hi
    rw [show A (G.slot b) = _ from siblingChosenAddress_slot G b]
    exact G.address b
  have hlev (i) (hi : (i = j ∧ T ≠ univ) ∨ i ∈ range k) :
      ∀ d ∈ (layerAlgorithm.explore m n).holes[i], boundarySideHeight m d = r := by
    obtain ⟨b, rfl⟩ := hslot i hi
    exact G.level b
  let S := {u : PMap | (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u.map n) ∧
    PointedInHole layerAlgorithm n j.val univ u ∧
    MarkedDaughterStop (fun d => u.pt ∈ fillingVertices d) n j.val G.height n j.val}
  let : Finite w.map.Dart := hwm.1
  have hwstop := pointed_markedDaughterStop_of_settled hwm.2
    ((firstSettled_iff_of_same hw).mp G.settled).1
  have htest := measure_pointed_markedDaughter_readout_rectangle_optional_tag hq hp j hw
    hwm hwstop k (fun b => b.property) A (fun _ => r) (measurableSet_siblingChosenTest G hD j)
    haddr hlev (fun _ _ => G.settled.2) (fun b => D b.val) (fun b => hD b.val)
  have hevent : E.val =ᵐ[pointedBoltzmannLaw q l] S := by
    filter_upwards [ae_pointedBoltzmann_finiteDart q l] with u hu
    let : Finite u.map.Dart := hu
    apply propext
    rw [hE]
    constructor
    · rintro ⟨hs, _, hmark⟩
      exact ⟨hs, hmark.2, pointed_markedDaughterStop_of_settled hmark
        ((firstSettled_iff_of_same hs).mp G.settled).1⟩
    · rintro ⟨hs, hmark, _⟩
      exact ⟨hs, hu, (same_hole_count hs) ▸ j.isLt, hmark⟩
  have hmass := measure_congr hevent
  have heq : pointedBoltzmannLaw q l {u | u ∈ E.val ∧ ∀ b, retainedMarkedReadout l cutoff 0 0 (a ++ [b]) u.map ∈ C b} =
      pointedBoltzmannLaw q l {u | u ∈ S ∧ retainedMarkedReadout l cutoff n r (A j) u.map ∈ T ∧
        ∀ b : I, retainedMarkedReadout l cutoff n r (A (k b)) u.map ∈ D b.val} := by
    apply measure_congr
    filter_upwards [hevent, ae_pointedBoltzmann_finiteDart q l] with u hu hfin
    let : Finite u.map.Dart := hfin
    have happ := finite_hasFiniteApproximants u.map
    apply propext
    change (u ∈ E.val) = (u ∈ S) at hu
    change (u ∈ E.val ∧ _) ↔ (u ∈ S ∧ _)
    rw [hu]
    refine and_congr_right fun (hs : u ∈ S) => ?_
    have he (b : Bool) : retainedMarkedReadout l cutoff 0 0 (a ++ [b]) u.map ∈ C b ↔
        retainedMarkedReadout l cutoff n r (A (G.slot b)) u.map ∈ D b := by
      rw [show A (G.slot b) = _ from siblingChosenAddress_slot G b,
        siblingReadout_eq_restore (l := l) G happ hs.1 b]
      rfl
    exact (forall_congr' he).trans
      (siblingChosenTest_mem_iff G D j (fun i => retainedMarkedReadout l cutoff n r (A i) u.map)).symm
  have hpos := hL j
  let Q := (pointedBoltzmannLaw q (L j)).map (fun u => finiteRetainedMarkedReadout l cutoff u.map)
  let : IsProbabilityMeasure (pointedBoltzmannLaw q (L j)) :=
    N12.pointedBoltzmannLaw_prob q hpos (partWpt_pos hq hpos) (partWpt_ne_top hq hpos).lt_top
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
    (show Measurable (fun u : PMap => finiteRetainedMarkedReadout l cutoff u.map) from fun _ _ => trivial).aemeasurable).2 inferInstance
  rw [heq, htest, hmass]
  apply congrArg (pointedBoltzmannLaw q l S * ·)
  refine (siblingChosenTest_prod G D j Q
    (fun b => (boltzmannLaw q (L (G.slot b))).map (finiteRetainedMarkedReadout l cutoff))).trans ?_
  apply Finset.prod_congr rfl
  intro b _
  have aux (hb : G.slot b = j) : Q = (pointedBoltzmannLaw q (L (G.slot b))).map (fun u => finiteRetainedMarkedReadout l cutoff u.map) := by
    rw [hb]
  by_cases hb : G.slot b = j
  · simpa only [Function.comp_apply, ite_eq_left hb] using congrArg (fun M => M (D b)) (aux hb)
  · simp only [Function.comp_apply, ite_eq_right hb, D]

/-- The selected cylinder law with the prefix restoration recorded as a
measurable map of the local restart readout. -/
theorem measure_pointedSibling_ambient_rectangle
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {l cutoff : ℕ} {a : List Bool}
    (E : MarkedStopCylinder layerAlgorithm l PMap.map
      (fun u n j => Finite u.map.Dart ∧ pointedSlot layerAlgorithm u n j)
      (fun u n _ => ∃ k, SiblingContinuationStop cutoff a u.map n k)) :
    ∃ (p : Bool → ℕ) (tagged : Bool → Prop)
      (restore : Bool → RetainedMarkedReadout → RetainedMarkedReadout),
      (∀ b, 0 < p b) ∧ (∀ b, Measurable (restore b)) ∧
      (∀ u ∈ E.val, ∀ b, p b = siblingContinuationHalfPerim u.map cutoff a b) ∧
      ∀ (C : Bool → Set RetainedMarkedReadout), (∀ b, MeasurableSet (C b)) →
      pointedBoltzmannLaw q l {u | u ∈ E.val ∧ ∀ b, retainedMarkedReadout l cutoff 0 0 (a ++ [b]) u.map ∈ C b} =
        pointedBoltzmannLaw q l E.val * ∏ b, (if tagged b then ((pointedBoltzmannLaw q (p b)).map (fun u => finiteRetainedMarkedReadout l cutoff u.map))
          else (boltzmannLaw q (p b)).map (finiteRetainedMarkedReadout l cutoff))
            (restore b ⁻¹' C b) := by
  obtain ⟨p, tagged, restore, _, _, _, _, _, _, hp, hm, hperim, hrect⟩ :=
    measure_pointedSibling_ambient_rectangle_with_prefix hq E
  exact ⟨p, tagged, restore, hp, hm, hperim, hrect⟩

end GrowthFragmentationMartingales.T68W
