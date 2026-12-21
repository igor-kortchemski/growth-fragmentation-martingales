/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.TaggedRows
public import GrowthFragmentationMartingales.Proofs.T68W.SettledTaggedRestart
public import GrowthFragmentationMartingales.Proofs.T68R.ContinuationCodes

public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open GrowthFragmentationMartingales.T68 GrowthFragmentationMartingales.T68R
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

/-- Distinct cylinders of a stopped marked history, indexed by their events. -/
abbrev MarkedStopCylinder {W : Type*} (A : EdgePeelingAlgorithm) (l : ℕ)
    (m : W → BMap) (mark stop : W → ℕ → ℕ → Prop) :=
  {E : Set W // ∃ (x : allMapClasses l) (n j : ℕ),
    (∃ w, (A.explore (Quotient.out x.val) n).Same (A.explore (m w) n) ∧ mark w n j ∧ stop w n j) ∧
    E = {w | (A.explore (Quotient.out x.val) n).Same (A.explore (m w) n) ∧ mark w n j}}

instance {W : Type*} (A : EdgePeelingAlgorithm) (l : ℕ)
    (m : W → BMap) (mark stop : W → ℕ → ℕ → Prop) :
    Countable (MarkedStopCylinder A l m mark stop) := by
  let : Countable (allMapClasses l) := countable_allMapClasses l
  let G (p : allMapClasses l × ℕ × ℕ) :=
    {w | (A.explore (Quotient.out p.1.val) p.2.1).Same (A.explore (m w) p.2.1) ∧ mark w p.2.1 p.2.2}
  refine ((countable_range G).mono ?_).to_subtype
  rintro E ⟨x, n, j, _, hE⟩
  exact ⟨(x, n, j), hE.symm⟩

instance {W : Type*} (A : EdgePeelingAlgorithm) (l : ℕ)
    (m : W → BMap) (mark stop : W → ℕ → ℕ → Prop) :
    MeasurableSpace (MarkedStopCylinder A l m mark stop) := ⊤

instance {W : Type*} (A : EdgePeelingAlgorithm) (l : ℕ)
    (m : W → BMap) (mark stop : W → ℕ → ℕ → Prop) :
    DiscreteMeasurableSpace (MarkedStopCylinder A l m mark stop) := ⟨fun _ => trivial⟩

/-- Every realization of a marked cylinder exhibits the selected stop. -/
theorem markedStopCylinder_recognizes {W : Type*} {A : EdgePeelingAlgorithm} {l : ℕ}
    {m : W → BMap} {mark stop : W → ℕ → ℕ → Prop} (hstop : IsMarkedHistoryStop A m mark stop)
    {x : allMapClasses l} {n j : ℕ} {u w : W}
    (hu : (A.explore (Quotient.out x.val) n).Same (A.explore (m u) n))
    (hw : (A.explore (Quotient.out x.val) n).Same (A.explore (m w) n))
    (hmu : mark u n j) (hmw : mark w n j) (hs : stop u n j) : stop w n j := by
  let valid (v : BMap) := valid_of_edgeReachable (perimeter_pos v) (explore_reachable A v n)
  have he := same_trans (valid _) (same_symm (valid _) (valid _) hu) hw
  exact (hstop.invariant he hmu hmw).mp hs

private theorem eq_of_mem_markedStopCylinder {W : Type*} {A : EdgePeelingAlgorithm} {l : ℕ}
    {m : W → BMap} {mark stop : W → ℕ → ℕ → Prop} (hstop : IsMarkedHistoryStop A m mark stop)
    {E F : MarkedStopCylinder A l m mark stop} {w : W}
    (hE : w ∈ E.val) (hF : w ∈ F.val) : E = F := by
  obtain ⟨x, n, j, ⟨u, hu, hm, hs⟩, hE'⟩ := E.property
  obtain ⟨y, n', j', ⟨v, hv, hm', hs'⟩, hF'⟩ := F.property
  rw [hE'] at hE
  rw [hF'] at hF
  have he := hstop.unique hE.2 (markedStopCylinder_recognizes hstop hu hE.1 hm hE.2 hs)
    hF.2 (markedStopCylinder_recognizes hstop hv hF.1 hm' hF.2 hs')
  obtain ⟨rfl, rfl⟩ := he
  let valid (v : BMap) := valid_of_edgeReachable (perimeter_pos v) (explore_reachable A v n)
  have hxy := same_trans (valid _) hE.1 (same_symm (valid _) (valid _) hF.1)
  apply Subtype.ext
  rw [hE', hF']
  ext z
  exact and_congr_left' ⟨same_trans (valid _) (same_symm (valid _) (valid _) hxy),
    same_trans (valid _) hxy⟩

/-- Select the actual cylinder of a marked history. Null-measurability
suffices, so the selector also works for the infinite map law. -/
theorem exists_measurable_markedStopCylinder_code
    {W : Type*} [MeasurableSpace W] {μ : Measure W}
    {A : EdgePeelingAlgorithm} {l : ℕ} {m : W → BMap}
    {mark stop : W → ℕ → ℕ → Prop} (hstop : IsMarkedHistoryStop A m mark stop)
    (hsupport : ∀ᵐ w ∂μ, HasFiniteApproximants (m w) ∧ (m w).perimeter = 2 * l)
    (hnull : ∀ (v : BMap) [Finite v.Dart], v.perimeter = 2*l → ∀ n j,
      j < (A.explore v n).holes.length →
      NullMeasurableSet {w | (A.explore v n).Same (A.explore (m w) n) ∧ mark w n j} μ) :
    ∃ H : W → Unit ⊕ MarkedStopCylinder A l m mark stop, Measurable H ∧
      ∀ᵐ w ∂μ, (∀ E, H w = Sum.inr E ↔ w ∈ E.val) ∧
        (H w ≠ Sum.inl () ↔ ∃ n j, mark w n j ∧ stop w n j) := by
  let C := MarkedStopCylinder A l m mark stop
  let raw (w : W) : Unit ⊕ C := if h : ∃ E : C, w ∈ E.val then Sum.inr h.choose else Sum.inl ()
  have hraw (w : W) (E : C) : raw w = Sum.inr E ↔ w ∈ E.val := by
    by_cases h : ∃ F : C, w ∈ F.val
    · simp only [raw, dite_eq_left h, Sum.inr.injEq]
      exact ⟨fun he => he ▸ h.choose_spec, fun he =>
        eq_of_mem_markedStopCylinder hstop h.choose_spec he⟩
    · simp only [raw, dite_eq_right h, Sum.inl_ne_inr, false_iff]
      exact fun he => h ⟨E, he⟩
  have hnull' (E : C) : NullMeasurableSet E.val μ := by
    obtain ⟨x, n, j, ⟨w, hw, hmark, _⟩, hE⟩ := E.property
    let v := Quotient.out x.val
    let : Finite v.Dart := allMapClasses_out_finite x
    have hp : v.perimeter = 2*l := by
      obtain ⟨k, hk⟩ := mem_iUnion.mp x.property
      exact (P61.mapClass_out_constraints (⟨x.val, hk⟩ : mapClasses l k)).2.1
    rw [hE]
    exact hnull v hp n j ((same_hole_count hw).symm ▸ hstop.present hmark)
  have ha : AEMeasurable raw μ := by
    apply aemeasurable_to_countable'
    intro z
    cases z with
    | inl z =>
      cases z
      have he : raw ⁻¹' {Sum.inl ()} = (⋃ E : C, E.val)ᶜ := by
        ext w
        by_cases h : ∃ E : C, w ∈ E.val
        · simp [raw, h]
        · simpa only [raw, dite_eq_right h, mem_preimage, mem_singleton_iff, mem_compl_iff,
            mem_iUnion, true_iff] using h
      rw [he]
      exact (NullMeasurableSet.iUnion hnull').compl
    | inr E =>
      rw [show raw ⁻¹' {Sum.inr E} = E.val from Set.ext fun w => hraw w E]
      exact hnull' E
  let H := ha.mk raw
  refine ⟨H, ha.measurable_mk, ?_⟩
  filter_upwards [hsupport, ha.ae_eq_mk] with w hw he
  have hselect (E : C) : H w = Sum.inr E ↔ w ∈ E.val := by
    change raw w = H w at he
    rw [← he]
    exact hraw w E
  refine ⟨hselect, ?_⟩
  constructor
  · intro hn
    obtain ⟨E, hE⟩ : ∃ E : C, H w = Sum.inr E := by
      cases hh : H w with
      | inl z => cases z; exact (hn hh).elim
      | inr E => exact ⟨E, rfl⟩
    have hw' := (hselect E).mp hE
    obtain ⟨x, n, j, ⟨u, hu, hmu, hsu⟩, hE'⟩ := E.property
    rw [hE'] at hw'
    exact ⟨n, j, hw'.2, markedStopCylinder_recognizes hstop hu hw'.1 hmu hw'.2 hsu⟩
  · rintro ⟨n, j, hmark, hhalt⟩
    obtain ⟨x, hx⟩ := P66.exists_perimeter_class_explore_same A (m w) hw.1 hw.2 n
    let E : C := ⟨{v | (A.explore (Quotient.out x.val) n).Same (A.explore (m v) n) ∧ mark v n j},
      x, n, j, ⟨w, hx, hmark, hhalt⟩, rfl⟩
    rw [(hselect E).mpr ⟨hx, hmark⟩]
    exact Sum.inr_ne_inl

/-- The address recorded in a slot is determined by the revealed
history, including on an infinite completion. -/
theorem retainedSlotAddress_eq_of_finite_history {m u : BMap} [Finite m.Dart]
    {cutoff n j : ℕ} (h : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u n)) :
    retainedSlotAddress layerAlgorithm u cutoff n j = retainedSlotAddress layerAlgorithm m cutoff n j := by
  obtain ⟨f, hf⟩ := h
  rw [retainedSlotAddress, retainedSlotAddress,
    retainedAddresses_map_of_history_iso layerAlgorithm cutoff hf n le_rfl, List.getElem?_map]
  cases (retainedAddresses layerAlgorithm m cutoff n)[j]? <;> rfl

/-- Recognition of the first retained split slot also works for
an arbitrary completion of a finite representative. -/
theorem retainedSplitSlot_iff_of_finite_history {m u : BMap} [Finite m.Dart]
    {cutoff n j : ℕ} {a : List Bool} {b : Bool}
    (h : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u n)) :
    RetainedSplitSlot layerAlgorithm cutoff a b m n j ↔
      RetainedSplitSlot layerAlgorithm cutoff a b u n j := by
  have hrs := retainedSlotAddress_eq_of_finite_history (cutoff := cutoff) (j := j) h
  obtain ⟨f, hf⟩ := h
  have hh (k : ℕ) (hk : k ≤ n) :
      (∃ c, (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff k) ↔
      (∃ c, (c, some a) ∈ retainedAddresses layerAlgorithm u cutoff k) := by
    rw [retainedAddresses_map_of_history_iso layerAlgorithm cutoff hf k hk]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨_, List.mem_map_of_mem hc⟩
    · rintro ⟨c, hc⟩
      obtain ⟨⟨d, o⟩, hd, he⟩ := List.mem_map.mp hc
      obtain ⟨_, rfl⟩ := Prod.mk.inj he
      exact ⟨d, hd⟩
  unfold RetainedSplitSlot
  rw [hrs]
  refine and_congr_left fun _ => ?_
  constructor <;> rintro ⟨k, rfl, h⟩
  · exact ⟨k, rfl, (hh k (Nat.le_succ k)).mp h⟩
  · exact ⟨k, rfl, (hh k (Nat.le_succ k)).mpr h⟩

/-- The selected common continuation layer is determined by the
revealed history. The left slot gives the stop index independently of
which frontier component bears the tag. -/
theorem siblingContinuationStop_iff_of_finite_history {m u : BMap} [Finite m.Dart]
    {cutoff n j : ℕ} {a : List Bool}
    (h : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u n)) :
    SiblingContinuationStop cutoff a m n j ↔ SiblingContinuationStop cutoff a u n j := by
  have hsettled (r : ℕ) := firstSettled_iff_of_same (r := r + 1) h
  obtain ⟨f, hf⟩ := h
  have H := P66.peelHistoryMap_of_historyIso layerAlgorithm hf
  have hmheight {k : ℕ} (hk : k ≤ n) {c : List m.Dart}
      (hc : c ∈ (layerAlgorithm.explore m k).holes) {d : m.Dart} (hd : d ∈ c) :=
    exploredHeight_across (finite_history_prefix_iso layerAlgorithm hk hf)
      (H.sourceFrontier k hk).valid ((H.sourceFrontier k hk).valid.right_side c hc d hd)
  have hrs (j : ℕ) := retainedSlotAddress_eq_of_finite_history (cutoff := cutoff) (j := j) ⟨f, hf⟩
  have hsplit {t : ℕ} (ht : t + 1 ≤ n) (b : Bool) (slot : ℕ) :=
    retainedSplitSlot_iff_of_finite_history (cutoff := cutoff) (a := a) (b := b) (j := slot)
      ⟨f, finite_history_prefix_iso layerAlgorithm ht hf⟩
  have hrows (k r : ℕ) :
      (∃ c, (layerAlgorithm.explore m n).holes[k]? = some c ∧
        ∀ x ∈ c, exploredHeight (layerAlgorithm.explore m n) (m.edge x) = (r : WithTop ℕ)) ↔
      (∃ c, (layerAlgorithm.explore u n).holes[k]? = some c ∧
        ∀ x ∈ c, exploredHeight (layerAlgorithm.explore u n) (u.edge x) = (r : WithTop ℕ)) := by
    have hh := congrArg (fun l : List (List u.Dart) => l[k]?) (hf.holes)
    simp only [List.getElem?_map] at hh
    cases he : (layerAlgorithm.explore m n).holes[k]? with
    | none => simp [he, hh]
    | some c =>
      have hc := List.mem_of_getElem? he
      simp only [he, Option.map_some] at hh
      simp only [hh, Option.some.injEq, exists_eq_left']
      constructor
      · intro h d hd
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
        exact (hmheight le_rfl hc he).trans (h e he)
      · intro h d hd
        exact (hmheight le_rfl hc hd).symm.trans (h _ (List.mem_map_of_mem hd))
  constructor
  · rintro ⟨t, r, d, slot, I, ht, hd, hr, hn, hj, hs, hb⟩
    obtain ⟨c, hc, hdc⟩ := layerAlgorithm.mem_hole m _ _ hd
    refine ⟨t, r, across f d, slot, I, ht, ?_, (hmheight (Nat.le_of_succ_le ht) hc hdc).trans hr,
      (hsettled r).mp hn, hj, fun b => (hsplit ht b (slot b)).mp (hs b), fun b => ?_⟩
    · rw [H.next t (Nat.le_of_succ_le ht), hd, Option.map_some]
    · exact ⟨(hrs (I b)).trans (hb b).1, (hrows (I b) (r+1)).mp (hb b).2⟩
  · rintro ⟨t, r, d, slot, I, ht, hd, hr, hn, hj, hs, hb⟩
    have hdt := H.next t (Nat.le_of_succ_le ht)
    rw [hd] at hdt
    cases he : layerAlgorithm.next m (layerAlgorithm.explore m t) with
    | none => simp [he] at hdt
    | some e =>
      rw [he, Option.map_some, Option.some.injEq] at hdt
      subst d
      obtain ⟨c, hc, hdc⟩ := layerAlgorithm.mem_hole m _ _ he
      exact ⟨t, r, e, slot, I, ht, he, (hmheight (Nat.le_of_succ_le ht) hc hdc).symm.trans hr,
        (hsettled r).mpr hn, hj, fun b => (hsplit ht b (slot b)).mpr (hs b),
        fun b => ⟨(hrs (I b)).symm.trans (hb b).1, (hrows (I b) (r+1)).mpr (hb b).2⟩⟩

theorem siblingContinuationStop_time_unique {m : BMap} {cutoff n j n' j' : ℕ}
    {a : List Bool} (h : SiblingContinuationStop cutoff a m n j)
    (h' : SiblingContinuationStop cutoff a m n' j') : n = n' := by
  obtain ⟨t, r, d, slot, _, _, hd, hr, hn, _, hs, _⟩ := h
  obtain ⟨t', r', d', slot', _, _, hd', hr', hn', _, hs', _⟩ := h'
  have ht := Nat.succ.inj
    ((isHistoryStop_retainedSplitSlot layerAlgorithm cutoff a false).unique (hs false) (hs' false)).1
  subst t'
  have hd'' := Option.some.inj (hd.symm.trans hd')
  subst d'
  have he : r = r' := WithTop.coe_injective (hr.symm.trans hr')
  subst r'
  exact firstSettled_unique hn hn'

/-- The restarted mass is read at the actual selected continuation.
An unoccupied coordinate has zero mass. -/
@[expose] noncomputable def siblingContinuationHalfPerim (m : BMap)
    (cutoff : ℕ) (a : List Bool) (b : Bool) : ℕ :=
  if h : ∃ n k, SiblingContinuationStop cutoff a m n k then
    let n := h.choose
    if hi : ∃ i : Fin (layerAlgorithm.explore m n).holes.length,
      retainedSlotAddress layerAlgorithm m cutoff n i.val = some (a ++ [b])
    then (layerAlgorithm.explore m n).holes[hi.choose.val].length / 2 else 0
  else 0

/-- All representatives of the actual continuation give the same
half-perimeter at the given address. -/
theorem siblingContinuationHalfPerim_eq_of_stop {m : BMap} {cutoff n k : ℕ} {a : List Bool}
    (h : SiblingContinuationStop cutoff a m n k) {b : Bool}
    (i : Fin (layerAlgorithm.explore m n).holes.length)
    (hi : retainedSlotAddress layerAlgorithm m cutoff n i.val = some (a ++ [b])) :
    siblingContinuationHalfPerim m cutoff a b = (layerAlgorithm.explore m n).holes[i.val].length / 2 := by
  let hs : ∃ n k, SiblingContinuationStop cutoff a m n k := ⟨n,k,h⟩
  have hn : hs.choose = n := by
    obtain ⟨k', hk'⟩ := hs.choose_spec
    exact siblingContinuationStop_time_unique hk' h
  let p (r : ℕ) :=
    if h : ∃ j : Fin (layerAlgorithm.explore m r).holes.length,
      retainedSlotAddress layerAlgorithm m cutoff r j.val = some (a ++ [b])
    then (layerAlgorithm.explore m r).holes[h.choose.val].length / 2 else 0
  unfold siblingContinuationHalfPerim
  rw [dite_eq_left hs]
  change p hs.choose = _
  rw [congrArg p hn]
  unfold p
  let H : ∃ j : Fin (layerAlgorithm.explore m n).holes.length,
      retainedSlotAddress layerAlgorithm m cutoff n j.val = some (a ++ [b]) := ⟨i, hi⟩
  rw [dite_eq_left H]
  obtain ⟨hI, he⟩ := retainedSlotAddress_spec H.choose_spec
  obtain ⟨hi', he'⟩ := retainedSlotAddress_spec hi
  have heq : H.choose.val = i.val := congrArg (fun j : Fin (retainedAddresses layerAlgorithm m cutoff n).length => j.val)
    (retainedAddresses_index_unique layerAlgorithm m cutoff n ⟨H.choose.val, hI⟩ ⟨i.val, hi'⟩ _ he he')
  exact congrArg (fun j : Fin (layerAlgorithm.explore m n).holes.length =>
    (layerAlgorithm.explore m n).holes[j.val].length / 2) (Fin.ext heq)

private theorem isMarkedHistoryStop_sibling {W : Type*} (m : W → BMap)
    (mark : W → ℕ → ℕ → Prop) (cutoff : ℕ) (a : List Bool)
    (hs : ∀ {w n j}, mark w n j → HasFiniteApproximants (m w))
    (hi : ∀ {w n j}, mark w n j → j < (layerAlgorithm.explore (m w) n).holes.length)
    (hu : ∀ {w n j j'}, mark w n j → mark w n j' → j = j') :
    IsMarkedHistoryStop layerAlgorithm m mark
      (fun w n _ => ∃ k, SiblingContinuationStop cutoff a (m w) n k) := by
  refine ⟨?_, ?_, hi⟩
  · intro w v n j h hw _
    obtain ⟨u, hfin, he⟩ := exists_finite_explore_same layerAlgorithm (m w) (hs hw) n
    let : Finite u.Dart := hfin
    have he' := same_trans (valid_of_edgeReachable (perimeter_pos u)
      (explore_reachable layerAlgorithm u n)) he h
    exact exists_congr fun k =>
      (siblingContinuationStop_iff_of_finite_history (j := k) he).symm.trans
        (siblingContinuationStop_iff_of_finite_history (j := k) he')
  · rintro w n j n' j' hw ⟨k, hk⟩ hv ⟨k', hk'⟩
    obtain rfl := siblingContinuationStop_time_unique hk hk'
    exact ⟨rfl, hu hw hv⟩

theorem isMarkedHistoryStop_infiniteSibling (cutoff : ℕ) (a : List Bool) :
    IsMarkedHistoryStop layerAlgorithm id
      (fun u n j => InfiniteLayerSupport u ∧ infiniteSlot layerAlgorithm u n j)
      (fun u n _ => ∃ k, SiblingContinuationStop cutoff a u n k) := by
  apply isMarkedHistoryStop_sibling _ _ _ _ (fun h => h.1.1) (fun h => h.2.1)
  intro u n j j' h h'
  obtain ⟨c, hc, hfin⟩ := h.1.2 n
  let d := (layerAlgorithm.explore u n).holes[j]'h.2.1
  let d' := (layerAlgorithm.explore u n).holes[j']'h'.2.1
  have hd : (layerAlgorithm.explore u n).holes[j]? = some d := List.getElem?_eq_getElem h.2.1
  have hd' : (layerAlgorithm.explore u n).holes[j']? = some d' := List.getElem?_eq_getElem h'.2.1
  have hdc : d = c := by
    by_contra he
    exact (h.2.2 d hd).not_finite (hfin.2 d (List.mem_of_getElem? hd) he)
  have hd'c : d' = c := by
    by_contra he
    exact (h'.2.2 d' hd').not_finite (hfin.2 d' (List.mem_of_getElem? hd') he)
  exact slot_unique_of_frontier
    ((P66.infiniteFrontierMark layerAlgorithm h.1.1 h.1.2 n).frontier n le_rfl)
    (hdc ▸ hd) (hd'c ▸ hd')

theorem isMarkedHistoryStop_pointedSibling (cutoff : ℕ) (a : List Bool) :
    IsMarkedHistoryStop layerAlgorithm PMap.map
      (fun u n j => Finite u.map.Dart ∧ pointedSlot layerAlgorithm u n j)
      (fun u n _ => ∃ k, SiblingContinuationStop cutoff a u.map n k) := by
  apply isMarkedHistoryStop_sibling _ _ _ _ (fun {w _ _} h => by
    let : Finite w.map.Dart := h.1
    exact finite_hasFiniteApproximants w.map) (fun h => h.2.1)
  intro u n j j' h h'
  let : Finite u.map.Dart := h.1
  let d := (layerAlgorithm.explore u.map n).holes[j]'h.2.1
  let d' := (layerAlgorithm.explore u.map n).holes[j']'h'.2.1
  have hd : (layerAlgorithm.explore u.map n).holes[j]? = some d := List.getElem?_eq_getElem h.2.1
  have hd' : (layerAlgorithm.explore u.map n).holes[j']? = some d' := List.getElem?_eq_getElem h'.2.1
  have he := pointed_hole_unique layerAlgorithm u n (List.mem_of_getElem? hd)
    (List.mem_of_getElem? hd') (h.2.2 d hd).1 (h'.2.2 d' hd').1
  exact slot_unique_of_frontier
    (frontier_of_reachable (perimeter_pos u.map) (explore_reachable layerAlgorithm u.map n))
    (he ▸ hd) hd'

/-- The marked cylinder of the actual sibling continuation, under the
infinite Boltzmann law. -/
theorem exists_measurable_infiniteSibling_code {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {l : ℕ} (hl : 0 < l) {μ : Measure BMap}
    (hμ : IsInfiniteBoltzmann q l μ) (cutoff : ℕ) (a : List Bool) :
    let M := fun u n j => InfiniteLayerSupport u ∧ infiniteSlot layerAlgorithm u n j
    let S := fun u n (_ : ℕ) => ∃ k, SiblingContinuationStop cutoff a u n k
    ∃ H : BMap → Unit ⊕ MarkedStopCylinder layerAlgorithm l id M S, Measurable H ∧
      ∀ᵐ u ∂μ, (∀ E, H u = Sum.inr E ↔ u ∈ E.val) ∧
        (H u ≠ Sum.inl () ↔ ∃ n j, M u n j ∧ S u n j) := by
  intro M S
  have hsupport := ae_infiniteLayerSupport hq hl hμ
  apply exists_measurable_markedStopCylinder_code (isMarkedHistoryStop_infiniteSibling cutoff a)
  · exact (hsupport.mono fun _ hw => hw.1).and
      (P66.ae_perimeter_infiniteBoltzmann hq layerAlgorithm hl hμ)
  · intro v _ hp n j hj
    have H := nullMeasurableSet_infiniteMarkedCylinder layerAlgorithm n hq hp hμ ⟨j, hj⟩
    refine H.congr (hsupport.mono fun u hu => propext ?_)
    exact ⟨fun h => ⟨h.1, hu, (same_hole_count h.1) ▸ hj, h.2⟩,
      fun h => ⟨h.1, h.2.2.2⟩⟩

/-- The marked cylinder of the actual sibling continuation, under the
pointed Boltzmann law. A frontier without the point has no live code. -/
theorem exists_measurable_pointedSibling_code (q : ℕ → NNReal) (l cutoff : ℕ) (a : List Bool) :
    let M := fun u n j => Finite u.map.Dart ∧ pointedSlot layerAlgorithm u n j
    let S := fun u n (_ : ℕ) => ∃ k, SiblingContinuationStop cutoff a u.map n k
    ∃ H : PMap → Unit ⊕ MarkedStopCylinder layerAlgorithm l PMap.map M S, Measurable H ∧
      ∀ᵐ u ∂pointedBoltzmannLaw q l, (∀ E, H u = Sum.inr E ↔ u ∈ E.val) ∧
        (H u ≠ Sum.inl () ↔ ∃ n j, M u n j ∧ S u n j) := by
  intro M S
  apply exists_measurable_markedStopCylinder_code (isMarkedHistoryStop_pointedSibling cutoff a)
  · filter_upwards [ae_pointedBoltzmann_finiteDart q l, ae_pointedBoltzmann_perimeter q l] with u hu hp
    let : Finite u.map.Dart := hu
    exact ⟨finite_hasFiniteApproximants u.map, hp⟩
  · intros
    exact MeasurableSet.nullMeasurableSet (by trivial)

end GrowthFragmentationMartingales.T68W
