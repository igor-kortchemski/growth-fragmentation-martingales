/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.InfiniteMeshTurn
public import GrowthFragmentationMartingales.Proofs.P66.InfiniteWatchCover
public import GrowthFragmentationMartingales.Proofs.T68.LiveLayerClock

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 GrowthFragmentationMartingales.P66 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68

private theorem infinite_distSeq_live {u : BMap} {ℓ : ℕ}
    (hu : InfiniteWatchGood layerAlgorithm ℓ u) (k : ℕ) :
    (layerAlgorithm.distSeq u (EdgePeelingAlgorithm.pickInfinite u.toRootedMap) k).2 ≠ none := by
  obtain ⟨s,hs,_⟩ := infiniteWatch_attains layerAlgorithm layerAlgorithm_exhaustive hu k
  obtain ⟨v,_,hv,_⟩ := (infiniteFrontierMark layerAlgorithm hu.approx hu.frontier s).distSeq_at
    (s := s) le_rfl
  rw [hs] at hv
  change layerAlgorithm.distSeq u (EdgePeelingAlgorithm.pickInfinite u.toRootedMap) k = _ at hv
  rw [hv]
  simp

private theorem infinite_distSeq_strict {u : BMap} {ℓ : ℕ}
    (hu : InfiniteWatchGood layerAlgorithm ℓ u) :
    StrictMono (fun k => (layerAlgorithm.distSeq u (EdgePeelingAlgorithm.pickInfinite u.toRootedMap) k).1) := by
  apply strictMono_nat_of_lt_succ
  intro k
  obtain ⟨s,hs,b,hb,hn⟩ := infiniteWatch_attains layerAlgorithm layerAlgorithm_exhaustive hu k
  let T := infiniteFrontierMark layerAlgorithm hu.approx hu.frontier s
  obtain ⟨v,hvs,hv,hfirst⟩ := T.distSeq_at (s := s) le_rfl
  change T.peels s = k at hs
  rw [hs] at hv
  change layerAlgorithm.distSeq u (EdgePeelingAlgorithm.pickInfinite u.toRootedMap) k = _ at hv
  rw [distSeq_succ_of_first _ _ _ hv hvs hn hb hfirst,hv]
  exact hvs.trans_lt (Nat.lt_succ_self _)

private noncomputable def watchCylinder {ℓ : ℕ} (a : InfiniteWatchIndex layerAlgorithm ℓ) :=
  infiniteMarkedCylinder layerAlgorithm a.1 a.2.2

private theorem infinite_cylinder_slot {ℓ : ℕ} {a : InfiniteWatchIndex layerAlgorithm ℓ} {u : BMap}
    (h : u ∈ watchCylinder a) : infiniteSlot layerAlgorithm u a.1 a.2.2.val := by
  change u ∈ infiniteMarkedCylinder layerAlgorithm a.1 a.2.2 at h
  obtain ⟨f,hf⟩ := h.1
  refine ⟨?_,h.2⟩
  rw [hf.holes,List.length_map]
  exact a.2.2.isLt

private theorem infinite_layerStart_witness {ℓ : ℕ} {u : BMap}
    (hu : InfiniteWatchGood layerAlgorithm ℓ u) (r : ℕ) :
    ∃ a : InfiniteWatchIndex layerAlgorithm ℓ, u ∈ watchCylinder a ∧
      MarkedLayerStop (fun d => (u.inside d).Infinite) r a.1 a.2.2.val ∧
      (infiniteFrontierMark layerAlgorithm hu.approx hu.frontier a.1).peels a.1 =
        layerWatchStart u (EdgePeelingAlgorithm.pickInfinite u.toRootedMap) r := by
  let A := layerAlgorithm
  let pick := EdgePeelingAlgorithm.pickInfinite u.toRootedMap
  let k := layerWatchStart u pick r
  rcases hs : A.distSeq u pick k with ⟨n,_ | d⟩
  · exact (infinite_distSeq_live hu k (congrArg Prod.snd hs)).elim
  · have hmem := distSeq_mem_at_start A u pick (fun _ _ => List.mem_of_find?_eq_some) k hs
    let T := infiniteFrontierMark A hu.approx hu.frontier n
    have hroot : (u.inside u.boundary).Infinite := by
      have he : T.hole 0 = u.boundary := List.mem_singleton.mp (T.mem 0 (Nat.zero_le n))
      exact he ▸ T.marked 0 (Nat.zero_le n)
    have hmark : (u.inside d).Infinite := mark_of_live_watch hroot k hs
    have hT := T.unique n le_rfl _ hmem hmark
    obtain ⟨x,hx⟩ := exists_perimeter_class_explore_same A u hu.approx hu.perimeter n
    obtain ⟨j,hj,hjd⟩ := List.getElem_of_mem hmem
    let j' : Fin (A.explore (Quotient.out x.val) n).holes.length :=
      ⟨j, (same_hole_count hx).symm ▸ hj⟩
    let a : InfiniteWatchIndex A ℓ := ⟨n,x,j'⟩
    have hget : (A.explore u n).holes[j]? = some d := by rw [List.getElem?_eq_getElem hj,hjd]
    have stop := markedLayerStop_of_layerWatchStart hu.approx T (hT ▸ hget) (hT ▸ hs)
    have hbefore := (show MarkedLayerStop (fun b => (u.inside b).Infinite) r n j from stop)
    obtain ⟨T',hT',hunif,hbefore⟩ := hbefore
    have hh : T'.hole n = d := Option.some.inj (hT'.symm.trans hget)
    obtain ⟨v,hv,hseq,_⟩ := T'.distSeq_at (s := n) le_rfl
    have he : v = n := by
      by_contra hne
      have hlt : v < n := lt_of_le_of_ne hv hne
      have hn := distSeq_mem_at_start A u pick (fun _ _ => List.mem_of_find?_eq_some) (T'.peels n) hseq
      have hhe := T'.unique v hv _ hn (T'.marked n le_rfl)
      obtain ⟨b,hb,hb'⟩ := hbefore v hlt
      have H := (layerWatchStart_spec hu.approx pick (fun _ _ => List.mem_of_find?_eq_some) r).1 d
        (congrArg Prod.snd hs) b (hh ▸ hhe.symm ▸ hb)
      have hd' := T'.frontier v hv
      have heq := exploredHeight_eq (layerAlgorithm_exploredPath_of_approximants u hu.approx v _
        (hd'.valid.right_side _ (T'.mem v hv) _ hb))
      rw [heq] at hb'
      change (boundarySideHeight u b : WithTop ℕ) < _ at hb'
      rw [H] at hb'
      exact (lt_irrefl _ hb')
    have hpeels : T.peels n = T'.peels n := by
      have he (j : ℕ) (hj : j ≤ n) : T.hole j = T'.hole j :=
        T'.unique j hj _ (T.mem j hj) (T.marked j hj)
      suffices ∀ j ≤ n, T.peels j = T'.peels j from this n le_rfl
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [FrontierMark.peels, FrontierMark.peels, he j (by omega), ih (by omega)]
    have hk : T'.peels n = k := by
      apply (infinite_distSeq_strict hu).injective
      change (A.distSeq u pick (T'.peels n)).1 = (A.distSeq u pick k).1
      change A.distSeq u pick (T'.peels n) = _ at hseq
      rw [hseq,hs,he]
    refine ⟨a,?_,stop,hpeels.trans hk⟩
    change u ∈ infiniteMarkedCylinder A n j'
    refine ⟨hx,fun b hb => ?_⟩
    exact Option.some.inj (hget.symm.trans hb) ▸ hmark

/-- The layer-start index is observable from a countable union of marked
history cylinders under the infinite Boltzmann law. -/
theorem aemeasurable_infinite_layerWatchStart
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ) (r : ℕ) :
    AEMeasurable (fun u => layerWatchStart u (EdgePeelingAlgorithm.pickInfinite u.toRootedMap) r) μ := by
  let A := layerAlgorithm
  let I := InfiniteWatchIndex A ℓ
  let : Countable I := infiniteWatchIndex_countable A ℓ
  let S (u : BMap) (n j : ℕ) := MarkedLayerStop (fun d => (u.inside d).Infinite) r n j
  let M (u : BMap) := layerWatchStart u (EdgePeelingAlgorithm.pickInfinite u.toRootedMap) r
  let hGood := ae_infiniteWatchGood hq A hℓ hμ
  let stop := isMarkedHistoryStop_infiniteLayerAbove r 0
  have ht (a : I) {u v : BMap} (hu : InfiniteWatchGood A ℓ u) (hv : InfiniteWatchGood A ℓ v)
      (hU : u ∈ watchCylinder a) (hV : v ∈ watchCylinder a) (hS : S u a.1 a.2.2.val) :
      M u = M v := by
    let x := a.2.1
    let : Finite (Quotient.out x.val).Dart := allMapClasses_out_finite x
    have H (w : BMap) := valid_of_edgeReachable (perimeter_pos w) (explore_reachable A w a.1)
    change u ∈ infiniteMarkedCylinder A a.1 a.2.2 at hU
    change v ∈ infiniteMarkedCylinder A a.1 a.2.2 at hV
    have hsame := same_trans (H u)
      (same_symm (H (Quotient.out x.val)) (H u) hU.1) hV.1
    have hmu := infinite_cylinder_slot hU
    have hmv := infinite_cylinder_slot hV
    have hSu : S u a.1 a.2.2.val ∧ 0 ≤ slotHalfPerim A u a.1 a.2.2.val := ⟨hS,Nat.zero_le _⟩
    have hSv := stop.invariant hsame (⟨⟨hu.approx,hu.frontier⟩,hmu⟩ :
      InfiniteLayerSupport u ∧ infiniteSlot A u a.1 a.2.2.val)
      (⟨⟨hv.approx,hv.frontier⟩,hmv⟩ : InfiniteLayerSupport v ∧ infiniteSlot A v a.1 a.2.2.val) |>.mp hSu
    have hvEq (w : BMap) (hw : InfiniteWatchGood A ℓ w)
        (hh : w ∈ watchCylinder a) (hS' : S w a.1 a.2.2.val) :
        (infiniteFrontierMark A hw.approx hw.frontier a.1).peels a.1 = M w := by
      obtain ⟨b,hb,hbS,hbK⟩ := infinite_layerStart_witness hw r
      have hh' : InfiniteLayerSupport w := ⟨hw.approx,hw.frontier⟩
      have he := stop.unique ⟨hh',infinite_cylinder_slot hh⟩ ⟨hS',Nat.zero_le _⟩
        ⟨hh',infinite_cylinder_slot hb⟩ ⟨hbS,Nat.zero_le _⟩
      rw [he.1]
      exact hbK
    rw [← hvEq u hu hU hS, ← hvEq v hv hV hSv.1]
    exact (infiniteWatch_agreement a.2.2 hu hv hU hV).1
  apply aemeasurable_to_countable' fun z => ?_
  let J := {a : I // ∃ u ∈ watchCylinder a, InfiniteWatchGood A ℓ u ∧ S u a.1 a.2.2.val ∧ M u = z}
  have hm (a : J) : NullMeasurableSet (watchCylinder a.val) μ := by
    let x := a.val.2.1
    let : Finite (Quotient.out x.val).Dart := allMapClasses_out_finite x
    obtain ⟨v,hv⟩ := mem_iUnion.mp x.property
    have hp := (P61.mapClass_out_constraints (⟨x.val,hv⟩ : mapClasses ℓ v)).2.1
    exact nullMeasurableSet_infiniteMarkedCylinder A a.val.1 hq hp hμ a.val.2.2
  refine (NullMeasurableSet.iUnion hm).congr ?_
  filter_upwards [hGood] with u hu
  apply propext
  constructor
  · intro hm
    obtain ⟨a,ha⟩ := mem_iUnion.mp hm
    obtain ⟨v,hv,hG,hS,hz⟩ := a.property
    exact (ht a.val hG hu hv ha hS).symm.trans hz
  · intro hz
    obtain ⟨a,ha,hS,_⟩ := infinite_layerStart_witness hu r
    exact mem_iUnion.mpr ⟨⟨a,u,ha,hu,hS,hz⟩,ha⟩

/-- The infinite layer clock itself is an observable on the completed
infinite-map law. -/
theorem aemeasurable_infinite_layerWatchHeight
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ) (k : ℕ) :
    AEMeasurable (fun u => layerWatchHeight u (EdgePeelingAlgorithm.pickInfinite u.toRootedMap) k) μ := by
  let M (u : BMap) r := layerWatchStart u (EdgePeelingAlgorithm.pickInfinite u.toRootedMap) r
  let H (u : BMap) := layerWatchHeight u (EdgePeelingAlgorithm.pickInfinite u.toRootedMap) k
  apply aemeasurable_to_countable' fun z => ?_
  have hM (r : ℕ) : NullMeasurableSet {u | M u r ≤ k} μ :=
    (aemeasurable_infinite_layerWatchStart hq hℓ hμ r).nullMeasurableSet_preimage
      (measurableSet_le measurable_id measurable_const)
  refine ((hM z).inter (hM (z+1)).compl).congr ?_
  filter_upwards [ae_infiniteWatchGood hq layerAlgorithm hℓ hμ] with u hu
  have he (r : ℕ) : r ≤ H u ↔ M u r ≤ k :=
    layerWatchHeight_ge_iff_of_live hu.approx _ (fun _ _ => List.mem_of_find?_eq_some)
      (infinite_distSeq_live hu k) r
  change (M u z ≤ k ∧ ¬ M u (z+1) ≤ k) = (H u = z)
  rw [← he z, ← he (z+1)]
  exact propext (by omega)

end GrowthFragmentationMartingales.T68
