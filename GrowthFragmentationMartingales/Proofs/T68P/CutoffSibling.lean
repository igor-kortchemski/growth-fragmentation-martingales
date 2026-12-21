/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.CutoffReplay
public import GrowthFragmentationMartingales.Proofs.T68R.ContinuationScaling

/-!
Use cutoff sibling cylinders to expose the same live continuation as the
full layer while retaining the small holes. Read the parent and both
selected filling paths from the cylinder and its two marked slots.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68P

open T68 T68R P63

/-- The selected sibling stopping history is the common activation
layer, with both children still present in their retained slots. -/
@[expose] def CutoffSiblingStop (cutoff : ℕ) (a : List Bool) (m : BMap) (n j : ℕ) : Prop :=
  ∃ (t r : ℕ) (d : m.Dart) (slot I : Bool → ℕ),
    t + 1 ≤ n ∧ (cutoffLayerAlgorithm cutoff).next m ((cutoffLayerAlgorithm cutoff).explore m t) = some d ∧
    exploredHeight ((cutoffLayerAlgorithm cutoff).explore m t) (m.edge d) = (r : WithTop ℕ) ∧
    FirstActiveSettled m cutoff (r + 1) n ∧ I false = j ∧
    (∀ b, RetainedSplitSlot (cutoffLayerAlgorithm cutoff) cutoff a b m (t + 1) (slot b)) ∧
    ∀ b, retainedSlotAddress (cutoffLayerAlgorithm cutoff) m cutoff n (I b) = some (a ++ [b]) ∧
      ∃ c, ((cutoffLayerAlgorithm cutoff).explore m n).holes[I b]? = some c ∧
        ∀ x ∈ c, exploredHeight ((cutoffLayerAlgorithm cutoff).explore m n) (m.edge x) = ((r + 1 : ℕ) : WithTop ℕ)

private theorem cutoffSiblingStop_of_same
    {m u : BMap} [Finite m.Dart] [Finite u.Dart] {n j cutoff : ℕ} {a : List Bool}
    (h : ((cutoffLayerAlgorithm cutoff).explore m n).Same ((cutoffLayerAlgorithm cutoff).explore u n))
    (hs : CutoffSiblingStop cutoff a m n j) : CutoffSiblingStop cutoff a u n j := by
  obtain ⟨t, r, d, slot, I, htn, hd, hheight, hsettled, hI, hslot, hrows⟩ := hs
  obtain ⟨f, hf⟩ := h
  have hs' (i : ℕ) (hi : i ≤ n) :=
    activeLayerSettled_iff_of_iso (K := cutoff) (r := r + 1)
      (explore_reachable (cutoffLayerAlgorithm cutoff) m i)
      (finite_history_prefix_iso (cutoffLayerAlgorithm cutoff) hi hf)
  have hn : FirstActiveSettled u cutoff (r + 1) n :=
    ⟨(hs' n le_rfl).mp hsettled.1, fun i hi hu => hsettled.2 i hi ((hs' i hi.le).mpr hu)⟩
  have H := P66.peelHistoryMap_of_historyIso (cutoffLayerAlgorithm cutoff) hf
  have ht := Nat.le_of_succ_le htn
  have hdt : (cutoffLayerAlgorithm cutoff).next u ((cutoffLayerAlgorithm cutoff).explore u t) = some (across f d) := by
    rw [H.next t ht, hd, Option.map_some]
  have hheight' : exploredHeight ((cutoffLayerAlgorithm cutoff).explore u t) (u.edge (across f d)) =
      (r : WithTop ℕ) := by
    obtain ⟨c, hc, hdc⟩ := (cutoffLayerAlgorithm cutoff).mem_hole m _ _ hd
    exact (exploredHeight_across (finite_history_prefix_iso (cutoffLayerAlgorithm cutoff) ht hf)
      (H.sourceFrontier t ht).valid ((H.sourceFrontier t ht).valid.right_side c hc d hdc)).trans hheight
  refine ⟨t, r, across f d, slot, I, htn, hdt, hheight', hn, hI, fun b => ?_, fun b => ?_⟩
  · exact ((isHistoryStop_retainedSplitSlot (cutoffLayerAlgorithm cutoff) cutoff a b).invariant
      ⟨f, finite_history_prefix_iso (cutoffLayerAlgorithm cutoff) htn hf⟩).mp (hslot b)
  · obtain ⟨hlabel, c, hc, hr⟩ := hrows b
    have hlabel' : retainedSlotAddress (cutoffLayerAlgorithm cutoff) u cutoff n (I b) = some (a ++ [b]) := by
      rw [← hlabel, retainedSlotAddress, retainedSlotAddress,
        retainedAddresses_map_of_history_iso (cutoffLayerAlgorithm cutoff) cutoff hf n le_rfl, List.getElem?_map]
      cases (retainedAddresses (cutoffLayerAlgorithm cutoff) m cutoff n)[I b]? <;> rfl
    refine ⟨hlabel', c.map (across f), ?_, ?_⟩
    · rw [hf.holes, List.getElem?_map, hc, Option.map_some]
    · rintro _ hx
      obtain ⟨x, hxc, rfl⟩ := List.mem_map.mp hx
      exact (exploredHeight_across hf (H.sourceFrontier n le_rfl).valid
        ((H.sourceFrontier n le_rfl).valid.right_side c (List.mem_of_getElem? hc) x hxc)).trans (hr x hxc)

/-- The sibling continuation is a finite history stop. -/
theorem isFiniteHistoryStop_cutoffSiblingStop (cutoff : ℕ) (a : List Bool) :
    IsFiniteHistoryStop (cutoffLayerAlgorithm cutoff) (CutoffSiblingStop cutoff a) := by
  constructor
  · intro m u _ _ n j h
    exact ⟨cutoffSiblingStop_of_same h, cutoffSiblingStop_of_same
      (same_symm (valid_of_edgeReachable (perimeter_pos m) (explore_reachable (cutoffLayerAlgorithm cutoff) m n))
        (valid_of_edgeReachable (perimeter_pos u) (explore_reachable (cutoffLayerAlgorithm cutoff) u n)) h)⟩
  · intro m n j n' j' h h'
    obtain ⟨t, r, d, slot, I, _, hd, hr, hn, hI, hs, hrows⟩ := h
    obtain ⟨t', r', d', slot', I', _, hd', hr', hn', hI', hs', hrows'⟩ := h'
    have htime := (isHistoryStop_retainedSplitSlot (cutoffLayerAlgorithm cutoff) cutoff a false).unique (hs false) (hs' false)
    have ht : t = t' := Nat.succ.inj htime.1
    subst t'
    have hdd := Option.some.inj (hd.symm.trans hd')
    subst d'
    have hrr : r = r' := WithTop.coe_injective (hr.symm.trans hr')
    subst r'
    have hnn := firstActiveSettled_unique hn hn'
    subst n'
    obtain ⟨hi, hlabel⟩ := retainedSlotAddress_spec (hrows false).1
    obtain ⟨hi', hlabel'⟩ := retainedSlotAddress_spec (hrows' false).1
    have hev := retainedAddresses_index_unique (cutoffLayerAlgorithm cutoff) m cutoff n ⟨I false, hi⟩
      ⟨I' false, hi'⟩ (a ++ [false]) hlabel hlabel'
    exact ⟨rfl, hI.symm.trans ((congrArg Fin.val hev).trans hI')⟩
  · intro m n j h
    obtain ⟨_, _, _, _, I, _, _, _, _, hI, _, rows⟩ := h
    obtain ⟨c, hc, _⟩ := (rows false).2
    exact hI ▸ (List.getElem?_eq_some_iff.mp hc).1

private theorem retainedSlot_cycle {A : EdgePeelingAlgorithm} {m : BMap} {K n i : ℕ}
    {a : List Bool} (h : retainedSlotAddress A m K n i = some a) :
    ∃ c, (c, some a) ∈ retainedAddresses A m K n ∧ (A.explore m n).holes[i]? = some c := by
  obtain ⟨hi, ha⟩ := retainedSlotAddress_spec h
  let z := (retainedAddresses A m K n)[i]
  refine ⟨z.1, ?_, ?_⟩
  · have hm : z ∈ retainedAddresses A m K n := List.getElem_mem hi
    rwa [show (z.1, some a) = z from Prod.ext rfl ha.symm]
  · rw [← retainedAddresses_map_fst A m K n, List.getElem?_map, List.getElem?_eq_getElem hi]
    rfl

private theorem exists_retainedSlot_cycle {A : EdgePeelingAlgorithm} {m : BMap} {K n : ℕ}
    {a : List Bool} {c : List m.Dart} (h : (c, some a) ∈ retainedAddresses A m K n) :
    ∃ i, retainedSlotAddress A m K n i = some a ∧ (A.explore m n).holes[i]? = some c := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  refine ⟨i, retainedSlotAddress_of_getElem hi (congrArg Prod.snd he), ?_⟩
  rw [← retainedAddresses_map_fst A m K n, List.getElem?_map, List.getElem?_eq_getElem hi, he]
  rfl

private theorem peel_mem_retained_parent {A : EdgePeelingAlgorithm} {m : BMap} {K t i : ℕ}
    {a : List Bool} {b : Bool} {d : m.Dart} {cy : List m.Dart}
    (hd : A.next m (A.explore m t) = some d)
    (hp : (cy, some a) ∈ retainedAddresses A m K t)
    (hs : RetainedSplitSlot A K a b m (t + 1) i) : d ∈ cy := by
  by_contra hn
  obtain ⟨c, hc, _⟩ := retainedSlot_cycle hs.2
  have hp' : (cy, some a) ∈ retainedAddresses A m K (t + 1) := by
    simp only [retainedAddresses, hd, List.mem_flatMap]
    exact ⟨(cy, some a), hp, by simp [hn]⟩
  have hne : a ≠ a ++ [b] := by simp
  exact not_mem_retainedAddress_after_extension A m K le_rfl (List.prefix_append ..) hne hc cy hp'

private theorem exploredHeight_common_cycle {m : BMap} [Finite m.Dart]
    {K n j : ℕ} {c : List m.Dart} {d : m.Dart}
    (hG : c ∈ (layerAlgorithm.explore m n).holes)
    (hC : c ∈ ((cutoffLayerAlgorithm K).explore m j).holes) (hd : d ∈ c) :
    exploredHeight (layerAlgorithm.explore m n) (m.edge d) =
      exploredHeight ((cutoffLayerAlgorithm K).explore m j) (m.edge d) := by
  have VG := valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m n)
  have VC := valid_of_edgeReachable (perimeter_pos m) (explore_reachable (cutoffLayerAlgorithm K) m j)
  exact (exploredHeight_eq (layerAlgorithm_exploredPath m n _ (VG.right_side c hG d hd))).trans
    (exploredHeight_eq (T68W.cutoffLayerAlgorithm_exploredPath m K j _ (VC.right_side c hC d hd))).symm

private theorem hole_mem_of_retained_pair {A : EdgePeelingAlgorithm} {m : BMap} {K n : ℕ}
    {c : List m.Dart} {a : List Bool} (h : (c, some a) ∈ retainedAddresses A m K n) :
    c ∈ (A.explore m n).holes := by
  rw [← retainedAddresses_map_fst A m K n]
  exact List.mem_map_of_mem h

/-- A sibling continuation certified on the full layer has an actual
cutoff continuation on the same sampled map. -/
theorem exists_cutoffSiblingStop_of_full
    {m : BMap} [Finite m.Dart] {K n j : ℕ} {a : List Bool}
    (h : SiblingContinuationStop K a m n j) :
    ∃ j', CutoffSiblingStop K a m (cutoffReplayTime m K n) j' := by
  let C := cutoffLayerAlgorithm K
  obtain ⟨t, r, d, slot, I, htn, hd, hr, hset, _, hs, hI⟩ := h
  have hp : ∃ c, (c, some a) ∈ retainedAddresses layerAlgorithm m K t := by
    obtain ⟨k, hk, c, hc⟩ := (hs false).1
    exact ⟨c, Nat.succ.inj hk ▸ hc⟩
  obtain ⟨cy, hcy⟩ := hp
  have hdc := peel_mem_retained_parent hd hcy (hs false)
  have hcyC := (mem_retainedAddresses_cutoffReplayTime_iff K t).mpr hcy
  have hactive : ∃ z ∈ activeLabels layerAlgorithm m K t, d ∈ z.1 :=
    ⟨(cy, some a), List.mem_filter.mpr ⟨hcy, rfl⟩, hdc⟩
  obtain ⟨hdC, he⟩ := cutoff_next_at_replay hd hactive
  have hn : cutoffReplayTime m K t + 1 ≤ cutoffReplayTime m K n :=
    he ▸ monotone_cutoffReplayTime m K htn
  have H (b : Bool) : ∃ j, RetainedSplitSlot C K a b m (cutoffReplayTime m K t + 1) j := by
    obtain ⟨c, hc, _⟩ := retainedSlot_cycle (hs b).2
    have hC := (mem_retainedAddresses_cutoffReplayTime_iff K (t + 1)).mpr hc
    rw [he] at hC
    obtain ⟨j, hj, _⟩ := exists_retainedSlot_cycle hC
    exact ⟨j, ⟨⟨_, rfl, cy, hcyC⟩, hj⟩⟩
  choose slotC hslotC using H
  have H' (b : Bool) : ∃ j, retainedSlotAddress C m K (cutoffReplayTime m K n) j = some (a ++ [b]) ∧
      ∃ c, (C.explore m (cutoffReplayTime m K n)).holes[j]? = some c ∧
        ∀ x ∈ c, exploredHeight (C.explore m (cutoffReplayTime m K n)) (m.edge x) =
          ((r + 1 : ℕ) : WithTop ℕ) := by
    obtain ⟨c, hc, hc'⟩ := retainedSlot_cycle (hI b).1
    obtain ⟨v, hv, hh⟩ := (hI b).2
    have hev : c = v := Option.some.inj (hc'.symm.trans hv)
    subst v
    have hC := (mem_retainedAddresses_cutoffReplayTime_iff K n).mpr hc
    obtain ⟨j', hj', hj⟩ := exists_retainedSlot_cycle hC
    exact ⟨j', hj', c, hj, fun x hx => (exploredHeight_common_cycle (hole_mem_of_retained_pair hc)
      (hole_mem_of_retained_pair hC) hx).symm.trans (hh x hx)⟩
  choose IC hIC using H'
  exact ⟨IC false, _, r, d, slotC, IC, hn, hdC,
    (exploredHeight_common_cycle (hole_mem_of_retained_pair hcy) (hole_mem_of_retained_pair hcyC) hdc).symm.trans hr,
    firstActiveSettled_cutoffReplayTime hset K, rfl, hslotC, hIC⟩

private theorem exists_fullSplit_of_cutoff_marks
    {m : BMap} [Finite m.Dart] {K n r t : ℕ} {a : List Bool} {d : m.Dart} {slot : Bool → ℕ}
    (hset : FirstActiveSettled m K (r + 1) n) (htn : t + 1 ≤ n)
    (hd : (cutoffLayerAlgorithm K).next m ((cutoffLayerAlgorithm K).explore m t) = some d)
    (hr : exploredHeight ((cutoffLayerAlgorithm K).explore m t) (m.edge d) = (r : WithTop ℕ))
    (hs : ∀ b, RetainedSplitSlot (cutoffLayerAlgorithm K) K a b m (t + 1) (slot b)) :
    ∃ (s : ℕ) (e : m.Dart) (J : Bool → ℕ),
      layerAlgorithm.next m (layerAlgorithm.explore m s) = some e ∧ boundarySideHeight m e = r ∧
      ∀ b, RetainedSplitSlot layerAlgorithm K a b m (s + 1) (J b) := by
  let C := cutoffLayerAlgorithm K
  obtain ⟨k, hk⟩ := exists_firstSettled m (finite_hasFiniteApproximants m) (r + 1)
  have hkn := firstActiveSettled_unique (firstActiveSettled_cutoffReplayTime hk K) hset
  obtain ⟨s, _, hst, e, he, hactive⟩ := cutoffTime_crossing m K k t
    (hkn.symm ▸ Nat.lt_of_succ_le htn)
  obtain ⟨heC, hsucc⟩ := cutoff_next_at_replay he hactive
  rw [hst] at heC hsucc
  have hed := Option.some.inj (hd.symm.trans heC)
  subst e
  have hp : ∃ c, (c, some a) ∈ retainedAddresses C m K t := by
    obtain ⟨i, hi, c, hc⟩ := (hs false).1
    exact ⟨c, Nat.succ.inj hi ▸ hc⟩
  obtain ⟨cy, hcy⟩ := hp
  have hdc := peel_mem_retained_parent hd hcy (hs false)
  have hcyG : (cy, some a) ∈ retainedAddresses layerAlgorithm m K s :=
    (mem_retainedAddresses_cutoffReplayTime_iff K s).mp (hst.symm ▸ hcy)
  have hheight : boundarySideHeight m d = r := by
    have V := valid_of_edgeReachable (perimeter_pos m) (explore_reachable C m t)
    exact WithTop.coe_injective ((exploredHeight_eq (T68W.cutoffLayerAlgorithm_exploredPath m K t _
      (V.right_side cy (hole_mem_of_retained_pair hcy) d hdc))).symm.trans hr)
  have H (b : Bool) : ∃ i, RetainedSplitSlot layerAlgorithm K a b m (s + 1) i := by
    obtain ⟨c, hc, _⟩ := retainedSlot_cycle (hs b).2
    have hG := (mem_retainedAddresses_cutoffReplayTime_iff K (s + 1)).mp (hsucc.symm ▸ hc)
    obtain ⟨i, hi, _⟩ := exists_retainedSlot_cycle hG
    exact ⟨i, ⟨⟨_, rfl, cy, hcyG⟩, hi⟩⟩
  choose J hJ using H
  exact ⟨s, d, J, he, hheight, hJ⟩

/-- The actual full-layer split underlying a cutoff continuation.
This recovers the common activation layer and the chronological
gluing marks from any completion of the cutoff history. -/
theorem exists_fullSplit_of_cutoffSibling
    {m : BMap} [Finite m.Dart] {K n j : ℕ} {a : List Bool}
    (h : CutoffSiblingStop K a m n j) :
    ∃ r : ℕ, FirstActiveSettled m K (r + 1) n ∧
      (∀ b, ∃ i : Fin ((cutoffLayerAlgorithm K).explore m n).holes.length,
        (((cutoffLayerAlgorithm K).explore m n).holes[i.val], some (a ++ [b])) ∈
          retainedAddresses (cutoffLayerAlgorithm K) m K n ∧
        ∀ x ∈ ((cutoffLayerAlgorithm K).explore m n).holes[i.val],
          boundarySideHeight m x = r + 1) ∧
      ∃ (t : ℕ) (d : m.Dart) (J : Bool → ℕ),
        layerAlgorithm.next m (layerAlgorithm.explore m t) = some d ∧ boundarySideHeight m d = r ∧
        ∀ b, RetainedSplitSlot layerAlgorithm K a b m (t + 1) (J b) := by
  let C := cutoffLayerAlgorithm K
  obtain ⟨t, r, d, slot, I, htn, hd, hr, hset, _, hs, hI⟩ := h
  refine ⟨r, hset, fun b => ?_, ?_⟩
  · obtain ⟨c, hc, hc'⟩ := retainedSlot_cycle (hI b).1
    obtain ⟨v, hv, hh⟩ := (hI b).2
    have hev : c = v := Option.some.inj (hc'.symm.trans hv)
    subst v
    obtain ⟨hi, hcy⟩ := List.getElem?_eq_some_iff.mp hc'
    refine ⟨⟨I b, hi⟩, hcy.symm ▸ hc, fun x hx => ?_⟩
    change x ∈ (C.explore m n).holes[I b] at hx
    rw [hcy] at hx
    have V := valid_of_edgeReachable (perimeter_pos m) (explore_reachable C m n)
    exact WithTop.coe_injective ((exploredHeight_eq (T68W.cutoffLayerAlgorithm_exploredPath m K n _
      (V.right_side c (List.mem_of_getElem? hc') x hx))).symm.trans (hh x hx))
  · exact exists_fullSplit_of_cutoff_marks hset htn hd hr hs

/-- The selected cutoff-cylinder slots separate the two filling paths
from the actual chronological parent. The root prefix in this formula
is the same for every completion of the cylinder. -/
theorem exists_cutoffSibling_filling_readout_with_geometry
    {m : BMap} [Finite m.Dart] {K n j ℓ : ℕ} (hp : m.perimeter = 2 * ℓ)
    (h : CutoffSiblingStop K [] m n j) :
    let C := cutoffLayerAlgorithm K
    ∃ r : ℕ, ∃ I : Bool ↪ Fin (C.explore m n).holes.length,
      FirstActiveSettled m K (r + 1) n ∧
      (∀ b, (((C.explore m n).holes[(I b).val]), some [b]) ∈ retainedAddresses C m K n ∧
        ∀ x ∈ (C.explore m n).holes[(I b).val],
          exploredHeight (C.explore m n) (m.edge x) = ((r + 1 : ℕ) : WithTop ℕ)) ∧
      (∀ b, K < (C.explore m n).holes[(I b).val].length / 2) ∧
      ∀ (x : FiniteFibre (m := m) C n ℓ) (hgt : ℕ),
        let u := Quotient.out x.val.val
        let child (b : Bool) := Quotient.out ((fillingEquiv C n ℓ hp x) (I b)).val
        retainedLabelAt ℓ K hgt u [] = (if hgt < r + 1 then retainedLabelAt ℓ K hgt m [] else 0) ∧
        ∀ (b : Bool) (v : List Bool), retainedLabelAt ℓ K hgt u (b :: v) =
          if r + 1 ≤ hgt then retainedLabelAt ℓ K (hgt - (r + 1)) (child b) v else 0 := by
  intro C
  obtain ⟨t, r, d, slot, I, htn, hd, hr, hset, _, hs, hI⟩ := h
  have H (b : Bool) : ∃ i : Fin (C.explore m n).holes.length,
      retainedSlotAddress C m K n i.val = some [b] ∧
      ((C.explore m n).holes[i.val], some [b]) ∈ retainedAddresses C m K n ∧
      ∀ z ∈ (C.explore m n).holes[i.val], exploredHeight (C.explore m n) (m.edge z) =
        ((r + 1 : ℕ) : WithTop ℕ) := by
    obtain ⟨c, hc, hc'⟩ := retainedSlot_cycle (hI b).1
    obtain ⟨v, hv, hh⟩ := (hI b).2
    have hev : c = v := Option.some.inj (hc'.symm.trans hv)
    subst v
    obtain ⟨hi, hcy⟩ := List.getElem?_eq_some_iff.mp hc'
    exact ⟨⟨I b, hi⟩, (hI b).1, hcy.symm ▸ hc, fun z hz => hh z (hcy ▸ hz)⟩
  choose i hj hi hh using H
  have hinj : Function.Injective i := by
    intro b b' hbb
    have he := Option.some.inj ((hj b).symm.trans (hbb.symm ▸ hj b'))
    exact (List.cons.inj he).1
  refine ⟨r, ⟨i, hinj⟩, hset, fun b => ⟨hi b, hh b⟩,
    fun b => cutoff_lt_of_mem_retainedAddresses C m K n (hi b), ?_⟩
  intro x hgt u child
  let : Finite u.Dart := allMapClasses_out_finite x.val
  obtain ⟨f, hf, hfill⟩ := tupleOf_fits C n ℓ x
  have hH (s : ℕ) (hs : s ≤ n) :=
    activeLayerSettled_iff_of_iso (K := K) (r := r + 1) (explore_reachable C m s)
      (finite_history_prefix_iso C hs hf)
  have hset' : FirstActiveSettled u K (r + 1) n :=
    ⟨(hH n le_rfl).mp hset.1, fun s hs hS => hset.2 s hs ((hH s hs.le).mpr hS)⟩
  have Hmap := P66.peelHistoryMap_of_historyIso C hf
  have hdt : C.next u (C.explore u t) = some (across f d) := by
    rw [Hmap.next t (by omega), hd, Option.map_some]
  have hrt : exploredHeight (C.explore u t) (u.edge (across f d)) = (r : WithTop ℕ) := by
    obtain ⟨c, hc, hdc⟩ := C.mem_hole m _ _ hd
    have V := (Hmap.sourceFrontier t (by omega)).valid
    exact (exploredHeight_across (finite_history_prefix_iso C (by omega) hf) V
      (V.right_side c hc d hdc)).trans hr
  have hslot (b : Bool) : RetainedSplitSlot C K [] b u (t + 1) (slot b) :=
    ((isHistoryStop_retainedSplitSlot C K [] b).invariant
      ⟨f, finite_history_prefix_iso C htn hf⟩).mp (hs b)
  obtain ⟨k, e, J, he, her, hJ⟩ := exists_fullSplit_of_cutoff_marks hset' htn hdt hrt hslot
  constructor
  · by_cases hlt : hgt < r + 1
    · rw [ite_eq_left hlt]
      have hsmall : ActiveLayerSettled K hgt (C.explore m n) := fun c hc hK x hx =>
        (WithTop.coe_le_coe.mpr hlt.le).trans (hset.1 c hc hK x hx)
      exact (retainedLabelAt_eq_of_cutoff_history_same hsmall ⟨f, hf⟩ ℓ []).symm
    · rw [ite_eq_right hlt]
      exact retainedLabelAt_parent_after_activation he (by omega) (hJ false)
  · intro b v
    by_cases hle : r + 1 ≤ hgt
    · rw [ite_eq_left hle]
      have hcy : (((C.explore m n).holes[(i b).val]).map (across f), some [b]) ∈
          retainedAddresses C u K n := by
        rw [retainedAddresses_map_of_history_iso C K hf n le_rfl]
        exact List.mem_map_of_mem (hi b)
      have hheight (z : u.Dart) (hz : z ∈ ((C.explore m n).holes[(i b).val]).map (across f)) :
          faceHeight u.toRootedMap (u.leftFace (u.edge z)) = r + 1 := by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        have V := (Hmap.sourceFrontier n le_rfl).valid
        have V' := valid_of_edgeReachable (perimeter_pos u) (explore_reachable C u n)
        have hbm := V.right_side _ (List.getElem_mem (i b).isLt) y hy
        have hbu := V'.right_side _ (hole_mem_of_retained_pair hcy) _ (List.mem_map_of_mem hy)
        exact WithTop.coe_injective ((exploredHeight_eq (T68W.cutoffLayerAlgorithm_exploredPath u K n _
          hbu)).symm.trans ((exploredHeight_across hf V hbm).trans (hh b y hy)))
      have heq := congrFun (congrFun (retainedHeightReadout_eq_filling_of_firstActiveSettled
        (ℓ := ℓ) hset' hcy hheight (hfill (i b))) (hgt - (r + 1))) v
      rwa [Nat.add_sub_of_le hle] at heq
    · rw [ite_eq_right hle]
      exact retainedLabelAt_child_before_activation he (by omega) (hJ b) v


theorem exists_cutoffSibling_filling_readout
    {m : BMap} [Finite m.Dart] {K n j ℓ : ℕ} (hp : m.perimeter = 2 * ℓ)
    (h : CutoffSiblingStop K [] m n j) :
    let C := cutoffLayerAlgorithm K
    ∃ r : ℕ, ∃ I : Bool ↪ Fin (C.explore m n).holes.length,
      (∀ b, K < (C.explore m n).holes[(I b).val].length / 2) ∧
      ∀ (x : FiniteFibre (m := m) C n ℓ) (hgt : ℕ),
        let u := Quotient.out x.val.val
        let child (b : Bool) := Quotient.out ((fillingEquiv C n ℓ hp x) (I b)).val
        retainedLabelAt ℓ K hgt u [] = (if hgt < r + 1 then retainedLabelAt ℓ K hgt m [] else 0) ∧
        ∀ (b : Bool) (v : List Bool), retainedLabelAt ℓ K hgt u (b :: v) =
          if r + 1 ≤ hgt then retainedLabelAt ℓ K (hgt - (r + 1)) (child b) v else 0 := by
  intro C
  obtain ⟨r, I, _, _, hbig, hread⟩ := exists_cutoffSibling_filling_readout_with_geometry hp h
  exact ⟨r, I, hbig, hread⟩

/-- The selected cutoff history and the full layer select the same
two live continuations at the first settled activation level. -/
theorem exists_fullSiblingStop_of_cutoff {m : BMap} [Finite m.Dart] {K N j : ℕ}
    (hC : CutoffSiblingStop K [] m N j) :
    ∃ n k, SiblingContinuationStop K [] m n k := by
  let C := cutoffLayerAlgorithm K
  let G := layerAlgorithm
  have hm := finite_hasFiniteApproximants m
  obtain ⟨r, hr, hrows, t, d, slot, hd, hrd, hslot⟩ := exists_fullSplit_of_cutoffSibling hC
  obtain ⟨n, hn⟩ := exists_firstSettled m hm (r + 1)
  have he := firstActiveSettled_unique hr (firstActiveSettled_cutoffReplayTime hn K)
  obtain ⟨c, hc, hdc⟩ := G.mem_hole m _ _ hd
  have HH (n : ℕ) {c : List m.Dart} (hc : c ∈ (G.explore m n).holes)
      {d : m.Dart} (hdc : d ∈ c) :
      exploredHeight (G.explore m n) (m.edge d) = (boundarySideHeight m d : WithTop ℕ) :=
    exploredHeight_eq (layerAlgorithm_exploredPath m n _
      ((valid_of_edgeReachable (perimeter_pos m) (explore_reachable G m n)).right_side c hc d hdc))
  have htn : t + 1 ≤ n := by
    by_contra! hle
    have H := (layerSettled_mono_time hm (Nat.lt_succ_iff.mp hle) hn.1) c hc d hdc
    rw [HH t hc hdc, hrd] at H
    exact (Nat.not_succ_le_self r) (WithTop.coe_le_coe.mp H)
  have H (b : Bool) : ∃ k, retainedSlotAddress G m K n k = some [b] ∧
      ∃ c, (G.explore m n).holes[k]? = some c ∧
        ∀ x ∈ c, exploredHeight (G.explore m n) (m.edge x) = ((r + 1 : ℕ) : WithTop ℕ) := by
    obtain ⟨i, hi, hh⟩ := hrows b
    let cy := (C.explore m N).holes[i.val]
    have hcG : (cy, some [b]) ∈ retainedAddresses G m K n :=
      (mem_retainedAddresses_cutoffReplayTime_iff K n).mp (he ▸ hi)
    obtain ⟨k, hk, hcy⟩ := exists_retainedSlot_cycle hcG
    exact ⟨k, hk, cy, hcy, fun x hx => (HH n (List.mem_of_getElem? hcy) hx).trans
      (congrArg (fun r : ℕ => (r : WithTop ℕ)) (hh x hx))⟩
  choose I hI using H
  exact ⟨n, I false, t, r, d, slot, I, htn, hd, (HH t hc hdc).trans
    (congrArg (fun r : ℕ => (r : WithTop ℕ)) hrd), hn, rfl, hslot, hI⟩

private theorem retainedAddress_cycle_unique (A : EdgePeelingAlgorithm) {m : BMap} {K n : ℕ}
    {a : List Bool} {b c : List m.Dart}
    (hb : (b, some a) ∈ retainedAddresses A m K n)
    (hc : (c, some a) ∈ retainedAddresses A m K n) : b = c := by
  obtain ⟨i, hi, hbi⟩ := List.mem_iff_getElem.mp hb
  obtain ⟨j, hj, hci⟩ := List.mem_iff_getElem.mp hc
  have he := retainedAddresses_index_unique A m K n ⟨i, hi⟩ ⟨j, hj⟩ a
    (congrArg Prod.snd hbi) (congrArg Prod.snd hci)
  have he' : i = j := congrArg Fin.val he
  subst j
  exact congrArg Prod.fst (hbi.symm.trans hci)

/-- The cutoff continuation's recorded masses are the actual full-layer
continuation masses, including the activation layer. -/
theorem siblingContinuationReadout_of_cutoff_geometry
    {m : BMap} [Finite m.Dart] {K n j N J : ℕ}
    (hG : SiblingContinuationStop K [] m n j)
    (hC : CutoffSiblingStop K [] m N J) :
    let C := cutoffLayerAlgorithm K
    let e := C.explore m N
    ∀ (r : ℕ) (I : Bool ↪ Fin e.holes.length),
    (∀ b, (e.holes[(I b).val], some [b]) ∈ retainedAddresses C m K N ∧
      ∀ x ∈ e.holes[(I b).val], exploredHeight e (m.edge x) = (r : WithTop ℕ)) →
    SiblingContinuationReadout K [] m r fun b => e.holes[(I b).val].length / 2 := by
  intro C e r I hgeo
  obtain ⟨j', hC'⟩ := exists_cutoffSiblingStop_of_full hG
  have hN := ((isFiniteHistoryStop_cutoffSiblingStop K []).unique hC hC').1
  subst N
  obtain ⟨t, R, d, slot, I', htn, hd, hR, hset, hI, hs, hrows⟩ := hG
  have H (b : Bool) : ∃ J : Fin (layerAlgorithm.explore m n).holes.length,
      retainedSlotAddress layerAlgorithm m K n J.val = some [b] ∧
      (layerAlgorithm.explore m n).holes[J.val] = e.holes[(I b).val] ∧
      ∀ x ∈ (layerAlgorithm.explore m n).holes[J.val],
        exploredHeight (layerAlgorithm.explore m n) (m.edge x) = ((R + 1 : ℕ) : WithTop ℕ) := by
    obtain ⟨c, hc, hci⟩ := retainedSlot_cycle (hrows b).1
    obtain ⟨y, hy, hx⟩ := (hrows b).2
    have he := Option.some.inj (hci.symm.trans hy)
    subst y
    obtain ⟨hi, hI'⟩ := List.getElem?_eq_some_iff.mp hci
    have hc' := (mem_retainedAddresses_cutoffReplayTime_iff K n).mpr hc
    exact ⟨⟨I' b, hi⟩, (hrows b).1, hI'.trans (retainedAddress_cycle_unique C hc' (hgeo b).1),
      fun x h => hx x (hI' ▸ h)⟩
  choose L hL he hheight using H
  let c := (layerAlgorithm.explore m n).holes[(L false).val]
  have hc : c ∈ (layerAlgorithm.explore m n).holes := List.getElem_mem (L false).isLt
  have hcC : c ∈ e.holes := by
    change (layerAlgorithm.explore m n).holes[(L false).val] ∈ e.holes
    rw [he false]
    exact List.getElem_mem (I false).isLt
  have hne := (frontier_of_reachable (perimeter_pos m) (explore_reachable layerAlgorithm m n)).valid.nonempty c hc
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
  have hCC := exploredHeight_common_cycle hc hcC hx
  have hxc : x ∈ e.holes[(I false).val] := by
    rw [← he false]
    exact hx
  have hEq : r = R + 1 := WithTop.coe_injective
    (((hgeo false).2 x hxc).symm.trans (hCC.symm.trans (hheight false x hx)))
  subst r
  exact ⟨n, j, ⟨t, R, d, slot, I', htn, hd, hR, hset, hI, hs, hrows⟩, hset,
    fun b => ⟨L b, hL b, congrArg (fun c : List m.Dart => c.length / 2) (he b), hheight b⟩⟩

/-- The measured parent data and chosen child masses of a cutoff
cylinder transfer to any finite ambient map in that cylinder. -/
theorem cutoffSibling_geometry_of_same
    {m u : BMap} [Finite m.Dart] [Finite u.Dart] {K n r ℓ : ℕ} :
    let C := cutoffLayerAlgorithm K
    let em := C.explore m n
    let eu := C.explore u n
    em.Same eu → FirstActiveSettled m K r n →
    ∀ (I : Bool ↪ Fin em.holes.length),
    (∀ b, (em.holes[(I b).val], some [b]) ∈ retainedAddresses C m K n ∧
      ∀ x ∈ em.holes[(I b).val], exploredHeight em (m.edge x) = (r : WithTop ℕ)) →
    ∃ J : Bool ↪ Fin eu.holes.length,
      (∀ b, (J b).val = (I b).val) ∧
      (∀ b, (eu.holes[(J b).val], some [b]) ∈ retainedAddresses C u K n ∧
        (eu.holes[(J b).val]).length = (em.holes[(I b).val]).length ∧
        ∀ x ∈ eu.holes[(J b).val], exploredHeight eu (u.edge x) = (r : WithTop ℕ)) ∧
      ∀ h < r, retainedLabelAt ℓ K h u [] = retainedLabelAt ℓ K h m [] := by
  intro C em eu hsame hset I hgeo
  obtain ⟨f, hf⟩ := hsame
  have he : eu.holes = em.holes.map (List.map (across f)) := hf.holes
  have hlen : eu.holes.length = em.holes.length := by rw [he, List.length_map]
  let J : Bool ↪ Fin eu.holes.length :=
    ⟨fun b => ⟨(I b).val, hlen.symm ▸ (I b).isLt⟩,
      fun b b' h => I.injective (Fin.ext (congrArg (fun k : Fin eu.holes.length => k.val) h))⟩
  have hcy (b : Bool) : eu.holes[(J b).val] = (em.holes[(I b).val]).map (across f) := by
    have hv : (J b).val = (I b).val := rfl
    simpa only [List.getElem_map, hv] using List.getElem_of_eq he (J b).isLt
  refine ⟨J, fun _ => rfl, fun b => ⟨?_, by rw [hcy, List.length_map], ?_⟩, ?_⟩
  · rw [hcy, retainedAddresses_map_of_history_iso C K hf n le_rfl]
    exact List.mem_map_of_mem (hgeo b).1
  · intro x hx
    rw [hcy] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have V := valid_of_edgeReachable (perimeter_pos m) (explore_reachable C m n)
    exact (exploredHeight_across hf V (V.right_side _ (List.getElem_mem (I b).isLt) y hy)).trans
      ((hgeo b).2 y hy)
  · intro h hh
    have hsmall : ActiveLayerSettled K h em := fun c hc hK x hx =>
      (WithTop.coe_le_coe.mpr hh.le).trans (hset.1 c hc hK x hx)
    exact (retainedLabelAt_eq_of_cutoff_history_same hsmall ⟨f, hf⟩ ℓ []).symm

/-- After activation the actual parent address is retired. The mass
and the activation in this statement may be read from either replay. -/
theorem retainedLabelAt_parent_after_siblingContinuation
    {m : BMap} [Finite m.Dart] {K r ℓ h : ℕ} {p : Bool → ℕ}
    (hs : SiblingContinuationReadout K [] m r p) (hr : r ≤ h) :
    retainedLabelAt ℓ K h m [] = 0 := by
  have hcertificate := hs
  obtain ⟨n, j, hs', _, _⟩ := hs
  obtain ⟨t, R, d, slot, I, _, hd, _, _, _, hslot, _⟩ := hs'
  have H := (hcertificate.split_height_and_mass_error hd hslot).1
  exact retainedLabelAt_parent_after_activation hd (by omega) (hslot false)


end GrowthFragmentationMartingales.T68P
