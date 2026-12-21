/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.LiveContinuation

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.T68R

open T68 T68W

/-- Distinct cylinders of a finite stopped history. A cylinder is
identified by its event, so duplicate representatives have the same code. -/
abbrev FiniteStopCylinder (A : EdgePeelingAlgorithm) (ℓ : ℕ) (S : BMap → ℕ → ℕ → Prop) :=
  {E : Set BMap // ∃ (m : BMap) (_ : Finite m.Dart) (n j : ℕ),
    m.perimeter = 2 * ℓ ∧ S m n j ∧ E = {u | (A.explore m n).Same (A.explore u n)}}

instance (A : EdgePeelingAlgorithm) (ℓ : ℕ) (S : BMap → ℕ → ℕ → Prop) :
    Countable (FiniteStopCylinder A ℓ S) := by
  let G (h : Σ n : ℕ, InfBoltzmann.History A n ℓ) := h.2.val
  refine ((countable_range G).mono ?_).to_subtype
  rintro E ⟨m, hm, n, j, hp, _, hE⟩
  let : Finite m.Dart := hm
  exact ⟨⟨n, InfBoltzmann.finiteHistory A n m hp⟩, hE.symm⟩

instance (A : EdgePeelingAlgorithm) (ℓ : ℕ) (S : BMap → ℕ → ℕ → Prop) :
    MeasurableSpace (FiniteStopCylinder A ℓ S) := ⊤

instance (A : EdgePeelingAlgorithm) (ℓ : ℕ) (S : BMap → ℕ → ℕ → Prop) :
    DiscreteMeasurableSpace (FiniteStopCylinder A ℓ S) := ⟨fun _ => trivial⟩

theorem FiniteStopCylinder.measurableSet {A : EdgePeelingAlgorithm} {ℓ : ℕ}
    {S : BMap → ℕ → ℕ → Prop} (E : FiniteStopCylinder A ℓ S) : MeasurableSet E.val := by
  obtain ⟨m, hm, n, j, hp, _, he⟩ := E.property
  let : Finite m.Dart := hm
  rw [he]
  exact InfBoltzmann.measurableSet_history A n ℓ (InfBoltzmann.finiteHistory A n m hp)

private theorem eq_of_mem_finiteStopCylinder {A : EdgePeelingAlgorithm} {ℓ : ℕ}
    {S : BMap → ℕ → ℕ → Prop} (hS : IsFiniteHistoryStop A S) {u : BMap} [Finite u.Dart]
    {E F : FiniteStopCylinder A ℓ S} (hE : u ∈ E.val) (hF : u ∈ F.val) : E = F := by
  obtain ⟨m, hm, n, j, _, hstop, hE'⟩ := E.property
  obtain ⟨v, hv, n', j', _, hstop', hF'⟩ := F.property
  let : Finite m.Dart := hm
  let : Finite v.Dart := hv
  rw [hE'] at hE
  rw [hF'] at hF
  have hn := (hS.unique ((hS.invariant hE).mp hstop) ((hS.invariant hF).mp hstop')).1
  subst n'
  let valid (w : BMap) := valid_of_edgeReachable (perimeter_pos w) (explore_reachable A w n)
  have he := same_trans (valid _) hE (same_symm (valid _) (valid _) hF)
  apply Subtype.ext
  rw [hE', hF']
  ext w
  exact ⟨fun hw => same_trans (valid _) (same_symm (valid _) (valid _) he) hw,
    fun hw => same_trans (valid _) he hw⟩

/-- A measurable optional code for the stopped history. The empty
case covers maps on which the selected stop does not exist. -/
theorem exists_measurable_finiteStopCylinder_code
    {A : EdgePeelingAlgorithm} {ℓ : ℕ} {S : BMap → ℕ → ℕ → Prop} (hS : IsFiniteHistoryStop A S) :
    ∃ H : BMap → Unit ⊕ FiniteStopCylinder A ℓ S, Measurable H ∧
      (∀ u [Finite u.Dart] (E : FiniteStopCylinder A ℓ S), H u = Sum.inr E ↔ u ∈ E.val) ∧
      ∀ u [Finite u.Dart], u.perimeter = 2 * ℓ → (H u ≠ Sum.inl () ↔ ∃ n j, S u n j) := by
  classical
  let C := FiniteStopCylinder A ℓ S
  let D (E : C) := E.val ∩ ⋂ F : C, if F = E then univ else F.valᶜ
  let H : BMap → Unit ⊕ C := fun u =>
    if h : ∃ E : C, u ∈ D E then Sum.inr h.choose else Sum.inl ()
  have hd (E : C) : MeasurableSet (D E) := E.measurableSet.inter
    (MeasurableSet.iInter fun F => by split <;> first | exact MeasurableSet.univ | exact F.measurableSet.compl)
  have hD (u : BMap) (E F : C) (he : u ∈ D E) (hf : u ∈ D F) : E = F := by
    by_contra hn
    have H := mem_iInter.mp he.2 F
    rw [ite_eq_right (Ne.symm hn)] at H
    exact H hf.1
  have hsome (u : BMap) (E : C) : H u = Sum.inr E ↔ u ∈ D E := by
    by_cases h : ∃ F : C, u ∈ D F
    · simp only [H, dite_eq_left h, Sum.inr.injEq]
      exact ⟨fun he => he ▸ h.choose_spec, fun he => hD u _ _ h.choose_spec he⟩
    · simp only [H, dite_eq_right h, Sum.inl_ne_inr, false_iff]
      intro he
      exact h ⟨E, he⟩

  have hnone : {u | H u = Sum.inl ()} = (⋃ E : C, D E)ᶜ := by
    ext u
    by_cases h : ∃ E : C, u ∈ D E
    · simp [H]
    · simp [H]
  have hH : Measurable H := by
    apply measurable_to_countable'
    intro E
    cases E with
    | inl z =>
      cases z
      change MeasurableSet {u | H u = Sum.inl ()}
      rw [hnone]
      exact (MeasurableSet.iUnion hd).compl
    | inr E =>
      have he : H ⁻¹' {Sum.inr E} = D E := Set.ext fun u => hsome u E
      rw [he]
      exact hd E
  have hfinite (u : BMap) [Finite u.Dart] (E : C) : H u = Sum.inr E ↔ u ∈ E.val := by
    rw [hsome]
    exact ⟨And.left, fun he => ⟨he, mem_iInter.mpr fun F => by
      by_cases hfe : F = E
      · simp only [ite_eq_left hfe, mem_univ]
      · rw [ite_eq_right hfe]
        exact fun hf => hfe (eq_of_mem_finiteStopCylinder hS hf he)⟩⟩
  refine ⟨H, hH, hfinite, ?_⟩
  intro u hu hp
  let : Finite u.Dart := hu
  constructor
  · intro hn
    obtain ⟨E, hE⟩ : ∃ E, H u = Sum.inr E := by
      cases he : H u with
      | inl z => cases z; exact (hn he).elim
      | inr E => exact ⟨E, rfl⟩
    have he := (hfinite u E).mp hE
    obtain ⟨m, hm, n, j, _, hs, hc⟩ := E.property
    let : Finite m.Dart := hm
    rw [hc] at he
    exact ⟨n, j, (hS.invariant he).mp hs⟩
  · rintro ⟨n, j, hj⟩
    let E : C := ⟨{v | (A.explore u n).Same (A.explore v n)}, u, hu, n, j, hp, hj, rfl⟩
    have he := (hfinite u E).mpr (same_refl _)
    rw [he]
    exact Sum.inr_ne_inl

/-- The selected sibling stopping history is the common activation
layer, with both children still present in their retained slots. -/
@[expose] def SiblingContinuationStop (cutoff : ℕ) (a : List Bool) (m : BMap) (n j : ℕ) : Prop :=
  ∃ (t r : ℕ) (d : m.Dart) (slot I : Bool → ℕ),
    t + 1 ≤ n ∧ layerAlgorithm.next m (layerAlgorithm.explore m t) = some d ∧
    exploredHeight (layerAlgorithm.explore m t) (m.edge d) = (r : WithTop ℕ) ∧
    FirstSettled m (r + 1) n ∧ I false = j ∧
    (∀ b, RetainedSplitSlot layerAlgorithm cutoff a b m (t + 1) (slot b)) ∧
    ∀ b, retainedSlotAddress layerAlgorithm m cutoff n (I b) = some (a ++ [b]) ∧
      ∃ c, (layerAlgorithm.explore m n).holes[I b]? = some c ∧
        ∀ x ∈ c, exploredHeight (layerAlgorithm.explore m n) (m.edge x) = ((r + 1 : ℕ) : WithTop ℕ)

private theorem siblingContinuationStop_of_same
    {m u : BMap} [Finite m.Dart] [Finite u.Dart] {n j cutoff : ℕ} {a : List Bool}
    (h : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u n))
    (hs : SiblingContinuationStop cutoff a m n j) : SiblingContinuationStop cutoff a u n j := by
  obtain ⟨t, r, d, slot, I, htn, hd, hheight, hsettled, hI, hslot, hrows⟩ := hs
  have hn := (firstSettled_iff_of_same h).mp hsettled
  obtain ⟨f, hf⟩ := h
  have H := P66.peelHistoryMap_of_historyIso layerAlgorithm hf
  have ht := Nat.le_of_succ_le htn
  have hdt : layerAlgorithm.next u (layerAlgorithm.explore u t) = some (across f d) := by
    rw [H.next t ht, hd, Option.map_some]
  have hheight' : exploredHeight (layerAlgorithm.explore u t) (u.edge (across f d)) =
      (r : WithTop ℕ) := by
    obtain ⟨c, hc, hdc⟩ := layerAlgorithm.mem_hole m _ _ hd
    exact (exploredHeight_across (finite_history_prefix_iso layerAlgorithm ht hf)
      (H.sourceFrontier t ht).valid ((H.sourceFrontier t ht).valid.right_side c hc d hdc)).trans hheight
  refine ⟨t, r, across f d, slot, I, htn, hdt, hheight', hn, hI, fun b => ?_, fun b => ?_⟩
  · exact ((isHistoryStop_retainedSplitSlot layerAlgorithm cutoff a b).invariant
      ⟨f, finite_history_prefix_iso layerAlgorithm htn hf⟩).mp (hslot b)
  · obtain ⟨hlabel, c, hc, hr⟩ := hrows b
    have hlabel' : retainedSlotAddress layerAlgorithm u cutoff n (I b) = some (a ++ [b]) := by
      rw [← hlabel, retainedSlotAddress, retainedSlotAddress,
        retainedAddresses_map_of_history_iso layerAlgorithm cutoff hf n le_rfl, List.getElem?_map]
      cases (retainedAddresses layerAlgorithm m cutoff n)[I b]? <;> rfl
    refine ⟨hlabel', c.map (across f), ?_, ?_⟩
    · rw [hf.holes, List.getElem?_map, hc, Option.map_some]
    · rintro _ hx
      obtain ⟨x, hxc, rfl⟩ := List.mem_map.mp hx
      exact (exploredHeight_across hf (H.sourceFrontier n le_rfl).valid
        ((H.sourceFrontier n le_rfl).valid.right_side c (List.mem_of_getElem? hc) x hxc)).trans (hr x hxc)

/-- The sibling continuation is a finite history stop. -/
theorem isFiniteHistoryStop_siblingContinuationStop (cutoff : ℕ) (a : List Bool) :
    IsFiniteHistoryStop layerAlgorithm (SiblingContinuationStop cutoff a) := by
  constructor
  · intro m u _ _ n j h
    exact ⟨siblingContinuationStop_of_same h, siblingContinuationStop_of_same
      (same_symm (valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m n))
        (valid_of_edgeReachable (perimeter_pos u) (explore_reachable layerAlgorithm u n)) h)⟩
  · intro m n j n' j' h h'
    obtain ⟨t, r, d, slot, I, _, hd, hr, hn, hI, hs, hrows⟩ := h
    obtain ⟨t', r', d', slot', I', _, hd', hr', hn', hI', hs', hrows'⟩ := h'
    have htime := (isHistoryStop_retainedSplitSlot layerAlgorithm cutoff a false).unique (hs false) (hs' false)
    have ht : t = t' := Nat.succ.inj htime.1
    subst t'
    have hdd := Option.some.inj (hd.symm.trans hd')
    subst d'
    have hrr : r = r' := WithTop.coe_injective (hr.symm.trans hr')
    subst r'
    have hnn := firstSettled_unique hn hn'
    subst n'
    obtain ⟨hi, hlabel⟩ := retainedSlotAddress_spec (hrows false).1
    obtain ⟨hi', hlabel'⟩ := retainedSlotAddress_spec (hrows' false).1
    have hev := retainedAddresses_index_unique layerAlgorithm m cutoff n ⟨I false, hi⟩
      ⟨I' false, hi'⟩ (a ++ [false]) hlabel hlabel'
    exact ⟨rfl, hI.symm.trans ((congrArg Fin.val hev).trans hI')⟩
  · intro m n j h
    obtain ⟨_, _, _, _, I, _, _, _, _, hI, _, rows⟩ := h
    obtain ⟨c, hc, _⟩ := (rows false).2
    exact hI ▸ (List.getElem?_eq_some_iff.mp hc).1

/-- Good own-peel windows produce the actual sibling stop on any
finite representative of the ambient map. -/
theorem exists_siblingContinuationStop_of_good_windows
    {m : BMap} [Finite m.Dart] {t cutoff : ℕ} {a : List Bool} {d : m.Dart}
    (hd : layerAlgorithm.next m (layerAlgorithm.explore m t) = some d)
    (slot : Bool → ℕ)
    (ha : ∀ b, RetainedSplitSlot layerAlgorithm cutoff a b m (t + 1) (slot b))
    {s : ℝ} (hs : s ≤ (cutoff : ℝ) + 1)
    (hgap : ∀ b, (cutoff : ℝ) + s ≤ daughterHalfPerim m (t + 1) (slot b) 0)
    (hwin : ∀ b, ¬ DaughterWindowBad m (t + 1) (slot b) s) :
    ∃ n j, SiblingContinuationStop cutoff a m n j := by
  let r := boundarySideHeight m d
  obtain ⟨n, hn⟩ := exists_firstSettled m (finite_hasFiniteApproximants m) (r + 1)
  have he (k : ℕ) {c : List m.Dart} (hc : c ∈ (layerAlgorithm.explore m k).holes)
      {z : m.Dart} (hz : z ∈ c) :
      exploredHeight (layerAlgorithm.explore m k) (m.edge z) = (boundarySideHeight m z : WithTop ℕ) :=
    exploredHeight_eq (layerAlgorithm_exploredPath m k _
      ((valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m k)).right_side c hc z hz))
  have H (b : Bool) := exists_continuationSlot_of_good_window hd hn (ha b).2 hs (hgap b) (hwin b)
  choose I hI hh using H
  have htn : t + 1 ≤ n := by
    by_contra! hle
    obtain ⟨c, hc, hdc⟩ := layerAlgorithm.mem_hole m _ _ hd
    have H := (layerSettled_mono_time (finite_hasFiniteApproximants m) (Nat.lt_succ_iff.mp hle) hn.1) c hc d hdc
    rw [he t hc hdc] at H
    exact (Nat.not_succ_le_self r) (WithTop.coe_le_coe.mp H)
  obtain ⟨c, hc, hdc⟩ := layerAlgorithm.mem_hole m _ _ hd
  refine ⟨n, (I false).val, t, r, d, slot, (fun b => (I b).val), htn, hd, he t hc hdc, hn, rfl, ha, fun b => ?_⟩
  let c' := (layerAlgorithm.explore m n).holes[(I b).val]
  refine ⟨hI b, c', List.getElem?_eq_getElem (I b).isLt, fun z hz => ?_⟩
  have hc' : c' ∈ (layerAlgorithm.explore m n).holes := List.getElem_mem (I b).isLt
  rw [he n hc' hz, (hh b).1 z hz]

/-- The measured continuation level and half-perimeters in an ambient
map carrying a sibling continuation stop. -/
@[expose] def SiblingContinuationReadout (cutoff : ℕ) (a : List Bool) (m : BMap)
    (r : ℕ) (p : Bool → ℕ) : Prop :=
  ∃ n j, SiblingContinuationStop cutoff a m n j ∧ FirstSettled m r n ∧
    ∀ b, ∃ I : Fin (layerAlgorithm.explore m n).holes.length,
      retainedSlotAddress layerAlgorithm m cutoff n I.val = some (a ++ [b]) ∧
      (layerAlgorithm.explore m n).holes[I.val].length / 2 = p b ∧
      ∀ x ∈ (layerAlgorithm.explore m n).holes[I.val],
        exploredHeight (layerAlgorithm.explore m n) (m.edge x) = (r : WithTop ℕ)

/-- The selected continuation history determines the parent's entire
settled path. At later radii its children have already retired its
binary address. -/
theorem siblingContinuation_parent_eq_of_same
    {m u : BMap} [Finite m.Dart] [Finite u.Dart] {n j cutoff ℓ : ℕ} {a : List Bool}
    (hs : SiblingContinuationStop cutoff a m n j)
    (H : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u n)) :
    ∀ h, retainedLabelAt ℓ cutoff h m a = retainedLabelAt ℓ cutoff h u a := by
  obtain ⟨t, r, d, slot, _, htn, hd, hr, hn, _, hslot, _⟩ := hs
  obtain ⟨f, hf⟩ := H
  have Ht := P66.peelHistoryMap_of_historyIso layerAlgorithm hf
  have ht := Nat.le_of_succ_le htn
  have hdu : layerAlgorithm.next u (layerAlgorithm.explore u t) = some (across f d) := by
    rw [Ht.next t ht, hd, Option.map_some]
  obtain ⟨cy, hc, hdc⟩ := layerAlgorithm.mem_hole m _ _ hd
  have hhc := (Ht.sourceFrontier t ht).valid.right_side cy hc d hdc
  have hrd : boundarySideHeight m d = r := WithTop.coe_injective
    ((exploredHeight_eq (layerAlgorithm_exploredPath m t _ hhc)).symm.trans hr)
  have hu' := ((isHistoryStop_retainedSplitSlot layerAlgorithm cutoff a false).invariant
    ⟨f, finite_history_prefix_iso layerAlgorithm htn hf⟩).mp (hslot false)
  obtain ⟨cu, hcu, hcu'⟩ := layerAlgorithm.mem_hole u _ _ hdu
  have hru : boundarySideHeight u (across f d) = r := WithTop.coe_injective
    ((exploredHeight_eq (layerAlgorithm_exploredPath u t _
      ((valid_of_edgeReachable (perimeter_pos u) (explore_reachable layerAlgorithm u t)).right_side cu hcu _ hcu'))).symm.trans
      ((exploredHeight_across (finite_history_prefix_iso layerAlgorithm ht hf) (Ht.sourceFrontier t ht).valid hhc).trans hr))
  intro h
  rcases le_or_gt h r with hle | hgt
  · obtain ⟨k, hk⟩ := exists_firstSettled m (finite_hasFiniteApproximants m) h
    have hkn : k ≤ n := by
      by_contra! hnk
      exact hk.2 n hnk fun c hc d hd =>
        (WithTop.coe_le_coe.mpr (hle.trans (Nat.le_succ r))).trans (hn.1 c hc d hd)
    exact retainedLabelAt_eq_of_same hk ⟨f, finite_history_prefix_iso layerAlgorithm hkn hf⟩ ℓ cutoff a
  · rw [retainedLabelAt_parent_after_activation hd (hrd ▸ hgt) (hslot false),
      retainedLabelAt_parent_after_activation hdu (hru ▸ hgt) hu']

/-- The complete parent path is constant on a sibling continuation
cylinder. Its measurable finite-map version agrees almost surely. -/
theorem exists_parent_path_of_sibling_continuationCode {ℓ cutoff : ℕ} {a : List Bool}
    (E : FiniteStopCylinder layerAlgorithm ℓ (SiblingContinuationStop cutoff a)) :
    ∃ P : ℕ → ℝ, ∀ u [Finite u.Dart], u ∈ E.val →
      (fun h => (finiteRetainedMarkedReadoutAt ℓ cutoff 0 0 a u).1 h []) = P := by
  obtain ⟨m, hm, n, j, _, hs, he⟩ := E.property
  let : Finite m.Dart := hm
  refine ⟨fun h => retainedLabelAt ℓ cutoff h m a, fun u hu huv => ?_⟩
  let : Finite u.Dart := hu
  rw [he] at huv
  funext h
  simpa only [finiteRetainedMarkedReadoutAt, ite_eq_left hu, retainedMarkedReadout, zero_add,
    List.append_nil] using (siblingContinuation_parent_eq_of_same (ℓ := ℓ) hs huv h).symm

/-- The selected sibling stop also determines the original split marks.
These marks record the sizes at birth, before the partial prefix. -/
theorem siblingContinuation_birthMark_iff_of_same
    {m u : BMap} [Finite m.Dart] [Finite u.Dart] {n j cutoff : ℕ} {a : List Bool}
    (hs : SiblingContinuationStop cutoff a m n j)
    (H : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u n))
    (bit : Bool) (height size : ℕ) :
    RetainedBirthMark m cutoff 0 a bit height size ↔ RetainedBirthMark u cutoff 0 a bit height size := by
  have transfer {m u : BMap} [Finite m.Dart] [Finite u.Dart]
      (hs : SiblingContinuationStop cutoff a m n j)
      (H : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u n))
      (hb : RetainedBirthMark m cutoff 0 a bit height size) :
      RetainedBirthMark u cutoff 0 a bit height size := by
    obtain ⟨k, hk, d, hd, hh, ⟨b, hb⟩, c, hc, hp⟩ := hb
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hc
    have hslot : RetainedSplitSlot layerAlgorithm cutoff a bit m (k + 1) i.val :=
      ⟨⟨k, rfl, b, hb⟩, retainedSlotAddress_of_getElem i.isLt
        (by simpa only [List.get_eq_getElem] using congrArg Prod.snd hi)⟩
    obtain ⟨t, _, _, slot, _, ht, _, _, _, _, hslots, _⟩ := hs
    have hkt := ((isHistoryStop_retainedSplitSlot layerAlgorithm cutoff a bit).unique hslot (hslots bit)).1
    exact RetainedBirthMark.of_historySame H (hkt ▸ ht) hk hd hh hb hc hp
  exact ⟨transfer hs H, transfer (siblingContinuationStop_of_same H hs)
    (same_symm (valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m n))
      (valid_of_edgeReachable (perimeter_pos u) (explore_reachable layerAlgorithm u n)) H)⟩

/-- The marked parent coordinate of the full retained observation. -/
@[expose] noncomputable def finiteMarkedParent (ℓ cutoff : ℕ) (a : List Bool) (u : BMap) :
    (ℕ → ℝ) × (Bool → ℕ → ℕ → Bool) :=
  ((fun h => (finiteRetainedMarkedReadoutAt ℓ cutoff 0 0 a u).1 h []),
    (finiteRetainedMarkedReadoutAt ℓ cutoff 0 0 a u).2 [])

theorem measurable_finiteMarkedParent (ℓ cutoff : ℕ) (a : List Bool) :
    Measurable (finiteMarkedParent ℓ cutoff a) := by
  have H := measurable_finiteRetainedMarkedReadoutAt ℓ cutoff 0 0 a
  exact (Measurable.of_eval (fun h => (measurable_pi_apply []).comp
    ((measurable_pi_apply h).comp (measurable_fst.comp H)))).prodMk
    ((measurable_pi_apply []).comp (measurable_snd.comp H))

/-- Both the settled parent path and its own split marks are determined
by the stopped history, including on histories used for seeded updates. -/
theorem exists_markedParent_of_sibling_continuationCode {ℓ cutoff : ℕ} {a : List Bool}
    (E : FiniteStopCylinder layerAlgorithm ℓ (SiblingContinuationStop cutoff a)) :
    ∃ P, ∀ u [Finite u.Dart], u ∈ E.val → finiteMarkedParent ℓ cutoff a u = P := by
  obtain ⟨m, hm, n, j, _, hs, he⟩ := E.property
  let : Finite m.Dart := hm
  refine ⟨finiteMarkedParent ℓ cutoff a m, fun u hu huv => ?_⟩
  let : Finite u.Dart := hu
  rw [he] at huv
  apply Prod.ext
  · funext h
    simpa only [finiteMarkedParent, finiteRetainedMarkedReadoutAt, ite_eq_left hm, ite_eq_left hu,
      retainedMarkedReadout, zero_add, List.append_nil] using
      (siblingContinuation_parent_eq_of_same (ℓ := ℓ) hs huv h).symm
  · funext bit h p
    have H := siblingContinuation_birthMark_iff_of_same hs huv bit h p
    simp only [finiteMarkedParent, finiteRetainedMarkedReadoutAt, ite_eq_left hm, ite_eq_left hu,
      retainedMarkedReadout, zero_add, List.append_nil]
    by_cases hmark : RetainedBirthMark m cutoff 0 a bit h p
    · simp [hmark, H.mp hmark]
    · simp [hmark, H.not.mp hmark]

/-- Conditional on a coded sibling continuation history, every
measurable test of the full ambient row is reproduced by independently
sampled readouts at the two continuation perimeters. -/
theorem lintegral_sibling_readout_product_on_continuationCode
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ cutoff : ℕ} {a : List Bool}
    (E : FiniteStopCylinder layerAlgorithm ℓ (SiblingContinuationStop cutoff a))
    (hmass : boltzmannLaw q ℓ E.val ≠ 0) :
    ∃ (r : ℕ) (p : Bool → ℕ), 0 < r ∧ (∀ b, 0 < p b) ∧
      (∀ u [Finite u.Dart], u ∈ E.val → SiblingContinuationReadout cutoff a u r p) ∧
      ∀ f : (Bool → RetainedMarkedReadout) → ℝ≥0∞, Measurable f →
        (∫⁻ u in E.val, f (fun b => finiteRetainedMarkedReadoutAt ℓ cutoff 0 0 (a ++ [b]) u)
          ∂boltzmannLaw q ℓ) =
        boltzmannLaw q ℓ E.val *
          ∫⁻ z, f (fun b => ambientizeMarkedReadout r (z b))
            ∂Measure.pi (fun b => (boltzmannLaw q (p b)).map (finiteRetainedMarkedReadout ℓ cutoff)) := by
  obtain ⟨m, hm, n, j, hp, hstop, hE⟩ := E.property
  let : Finite m.Dart := hm
  have hℓ : 0 < ℓ := by have H := perimeter_pos m; omega
  let : IsProbabilityMeasure (boltzmannLaw q ℓ) := P64.isProbabilityMeasure_boltzmannLaw hq hℓ
  have hstop₀ := hstop
  obtain ⟨t, r, d, slot, I, _, hd, hr, hn, _, hslot, hrows⟩ := hstop
  have hrd : boundarySideHeight m d = r := by
    obtain ⟨c, hc, hdc⟩ := layerAlgorithm.mem_hole m _ _ hd
    have H := exploredHeight_eq (layerAlgorithm_exploredPath m t _
      ((valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m t)).right_side c hc d hdc))
    exact WithTop.coe_injective (H.symm.trans hr)
  have hI (b : Bool) : I b < (layerAlgorithm.explore m n).holes.length := by
    obtain ⟨_, c, hc, _⟩ := hrows b
    exact (List.getElem?_eq_some_iff.mp hc).1
  let J (b : Bool) : Fin (layerAlgorithm.explore m n).holes.length := ⟨I b, hI b⟩
  have hj : Function.Injective J := by
    intro b b' he
    have h := congrArg (fun k : Fin (layerAlgorithm.explore m n).holes.length =>
      retainedSlotAddress layerAlgorithm m cutoff n k.val) he
    change retainedSlotAddress layerAlgorithm m cutoff n (I b) =
      retainedSlotAddress layerAlgorithm m cutoff n (I b') at h
    rw [(hrows b).1, (hrows b').1] at h
    simpa only [Option.some.injEq, List.append_right_inj, List.cons.injEq, and_true] using h
  let j' : Bool ↪ Fin (layerAlgorithm.explore m n).holes.length := ⟨J, hj⟩
  let p (b : Bool) := (layerAlgorithm.explore m n).holes[(j' b).val].length / 2
  have hpos (b : Bool) : 0 < p b := hole_halfPerimeter_pos
    (frontier_of_reachable (perimeter_pos m) (explore_reachable layerAlgorithm m n))
    (List.getElem_mem (J b).isLt)
  have hheight (b : Bool) (x : m.Dart) (hx : x ∈ (layerAlgorithm.explore m n).holes[(j' b).val]) :
      boundarySideHeight m x = r + 1 := by
    obtain ⟨_, c, hc, hheight⟩ := hrows b
    have H := Option.some.inj ((List.getElem?_eq_getElem (hI b)).symm.trans hc)
    have H' := exploredHeight_eq (layerAlgorithm_exploredPath m n _
      ((valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m n)).right_side
        _ (List.getElem_mem (J b).isLt) x hx))
    exact WithTop.coe_injective (H'.symm.trans (hheight x (H ▸ hx)))
  have hz (b : Bool) (h : ℕ) (hh : h < r + 1) (v : List Bool) :
      retainedLabelAt ℓ cutoff h m ((a ++ [b]) ++ v) = 0 :=
    retainedLabelAt_child_before_activation hd (hrd ▸ Nat.lt_succ_iff.mp hh) (hslot b) v
  have hmass' : boltzmannLaw q ℓ {u | (layerAlgorithm.explore m n).Same
      (layerAlgorithm.explore u n)} ≠ 0 := hE ▸ hmass
  let Y (u : BMap) (b : Bool) := finiteRetainedMarkedReadoutAt ℓ cutoff 0 0 (a ++ [b]) u
  let F (z : Bool → RetainedMarkedReadout) (b : Bool) := ambientizeMarkedReadout (r + 1) (z b)
  let Q (b : Bool) := (boltzmannLaw q (p b)).map (finiteRetainedMarkedReadout ℓ cutoff)
  let (b : Bool) : IsProbabilityMeasure (boltzmannLaw q (p b)) :=
    P64.isProbabilityMeasure_boltzmannLaw hq (hpos b)
  let (b : Bool) : IsProbabilityMeasure (Q b) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_finiteRetainedMarkedReadout ℓ cutoff).aemeasurable).mpr
      inferInstance
  have hF : Measurable F := Measurable.of_eval fun b =>
    (measurable_ambientizeMarkedReadout (r + 1)).comp (measurable_pi_apply b)
  have hY : Measurable Y := Measurable.of_eval fun b =>
    measurable_finiteRetainedMarkedReadoutAt ℓ cutoff 0 0 (a ++ [b])
  have hrow := daughterConditionalLaw_map_full_sibling_observations hq hp hn j' (fun b => a ++ [b])
    (fun b => (hrows b).1) hheight hz hmass'
  have htest := Measurable.measurePreserving hF (Measure.pi Q)
  rw [← hrow] at htest
  have hphysical (u : BMap) [Finite u.Dart] (hu : u ∈ E.val) :
      SiblingContinuationReadout cutoff a u (r + 1) p := by
    rw [hE] at hu
    have H : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u n) := hu
    refine ⟨n, j, siblingContinuationStop_of_same H hstop₀, (firstSettled_iff_of_same H).mp hn, ?_⟩
    obtain ⟨f, hf⟩ := H
    intro b
    have hlen : (layerAlgorithm.explore u n).holes.length =
        (layerAlgorithm.explore m n).holes.length := by rw [hf.holes, List.length_map]
    let K : Fin (layerAlgorithm.explore u n).holes.length := ⟨I b, hlen ▸ hI b⟩
    have hk : (layerAlgorithm.explore u n).holes[K.val] =
        (layerAlgorithm.explore m n).holes[(j' b).val].map (across f) := by
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem K.isLt]
      change (layerAlgorithm.explore u n).holes[I b]? = _
      rw [hf.holes, List.getElem?_map, List.getElem?_eq_getElem (J b).isLt, Option.map_some]
      rfl
    have hl : retainedSlotAddress layerAlgorithm u cutoff n K.val = some (a ++ [b]) := by
      rw [← (hrows b).1, retainedSlotAddress, retainedSlotAddress,
        retainedAddresses_map_of_history_iso layerAlgorithm cutoff hf n le_rfl, List.getElem?_map]
      cases (retainedAddresses layerAlgorithm m cutoff n)[I b]? <;> rfl
    refine ⟨K, hl, by rw [hk, List.length_map], fun x hx => ?_⟩
    rw [hk] at hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    have hfront := (P66.peelHistoryMap_of_historyIso layerAlgorithm hf).sourceFrontier n le_rfl
    rw [exploredHeight_across hf hfront.valid (hfront.valid.right_side _
      (List.getElem_mem (J b).isLt) z hz)]
    obtain ⟨_, row, hrow, hheight⟩ := hrows b
    have hr : (layerAlgorithm.explore m n).holes[(j' b).val] = row :=
      Option.some.inj ((List.getElem?_eq_getElem (hI b)).symm.trans hrow)
    exact hheight z (hr ▸ hz)
  refine ⟨r + 1, p, Nat.succ_pos _, hpos, hphysical, fun f hf => ?_⟩
  have hL : (∫⁻ u in E.val, f (Y u) ∂boltzmannLaw q ℓ) =
      boltzmannLaw q ℓ E.val * ∫⁻ u, f (Y u) ∂daughterConditionalLaw q ℓ m n := by
    change _ = _ * ∫⁻ u, f (Y u) ∂((boltzmannLaw q ℓ {u | (layerAlgorithm.explore m n).Same
      (layerAlgorithm.explore u n)})⁻¹ • (boltzmannLaw q ℓ).restrict
        {u | (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u n)})
    rw [← hE, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hmass (measure_ne_top _ _), one_mul]
  rw [hL, ← lintegral_map hf hY, ← htest.lintegral_comp hf]

/-- Conditional on a coded sibling continuation history, every
measurable test of the full ambient row is reproduced by independently
sampled readouts at the two continuation perimeters. -/
theorem lintegral_restarted_readouts_on_continuationCode
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ cutoff : ℕ} {a : List Bool}
    (E : FiniteStopCylinder layerAlgorithm ℓ (SiblingContinuationStop cutoff a))
    (hmass : boltzmannLaw q ℓ E.val ≠ 0)
    {V : Type*} [MeasurableSpace V] {σ : Measure V} [IsProbabilityMeasure σ]
    {X : ℕ → V → RetainedMarkedReadout}
    (hX : ∀ p > 0, MeasurePreserving (X p) σ
      ((boltzmannLaw q p).map (finiteRetainedMarkedReadout ℓ cutoff))) :
    ∃ (r : ℕ) (p : Bool → ℕ), (∀ b, 0 < p b) ∧
      (∀ u [Finite u.Dart], u ∈ E.val → SiblingContinuationReadout cutoff a u r p) ∧
      ∀ f : (Bool → RetainedMarkedReadout) → ℝ≥0∞, Measurable f →
        (∫⁻ u in E.val, f (fun b => finiteRetainedMarkedReadoutAt ℓ cutoff 0 0 (a ++ [b]) u)
          ∂boltzmannLaw q ℓ) =
        boltzmannLaw q ℓ E.val *
          ∫⁻ w, f (fun b => ambientizeMarkedReadout r (X (p b) (w b)))
            ∂Measure.pi (fun _ : Bool => σ) := by
  obtain ⟨r, p, _, hp, hphysical, hrow⟩ := lintegral_sibling_readout_product_on_continuationCode hq E hmass
  let Q (b : Bool) := (boltzmannLaw q (p b)).map (finiteRetainedMarkedReadout ℓ cutoff)
  let (b : Bool) : IsProbabilityMeasure (boltzmannLaw q (p b)) :=
    P64.isProbabilityMeasure_boltzmannLaw hq (hp b)
  let (b : Bool) : IsProbabilityMeasure (Q b) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_finiteRetainedMarkedReadout ℓ cutoff).aemeasurable).2 inferInstance
  have hseed : MeasurePreserving (fun w : Bool → V => fun b => X (p b) (w b))
      (Measure.pi (fun _ : Bool => σ)) (Measure.pi Q) :=
    measurePreserving_pi (fun _ => σ) Q fun b => hX _ (hp b)
  refine ⟨r, p, hp, hphysical, fun f hf => ?_⟩
  have hF : Measurable (fun z : Bool → RetainedMarkedReadout => fun b => ambientizeMarkedReadout r (z b)) :=
    Measurable.of_eval fun b => (measurable_ambientizeMarkedReadout r).comp (measurable_pi_apply b)
  rw [hrow f hf]
  congr 1
  exact (hseed.lintegral_comp (hf.comp hF)).symm

/-- Conditional on a coded sibling continuation history, every
measurable test of the full ambient row is reproduced by fresh seeds
drawn at the two continuation perimeters. -/
theorem lintegral_seeded_siblings_on_continuationCode
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ cutoff : ℕ} {a : List Bool}
    (E : FiniteStopCylinder layerAlgorithm ℓ (SiblingContinuationStop cutoff a))
    (hmass : boltzmannLaw q ℓ E.val ≠ 0)
    {V : Type*} [MeasurableSpace V] {σ : Measure V} [IsProbabilityMeasure σ]
    {X : ℕ → V → BMap} (hX : ∀ p > 0, MeasurePreserving (X p) σ (boltzmannLaw q p)) :
    ∃ (r : ℕ) (p : Bool → ℕ), (∀ b, 0 < p b) ∧
      ∀ f : (Bool → RetainedMarkedReadout) → ℝ≥0∞, Measurable f →
        (∫⁻ u in E.val, f (fun b => finiteRetainedMarkedReadoutAt ℓ cutoff 0 0 (a ++ [b]) u)
          ∂boltzmannLaw q ℓ) =
        boltzmannLaw q ℓ E.val *
          ∫⁻ w, f (fun b => ambientizeMarkedReadout r (finiteRetainedMarkedReadout ℓ cutoff (X (p b) (w b))))
            ∂Measure.pi (fun _ : Bool => σ) := by
  have H (p : ℕ) (hp : 0 < p) := (Measurable.measurePreserving
    (measurable_finiteRetainedMarkedReadout ℓ cutoff) _).comp (hX p hp)
  obtain ⟨r, p, hp, _, hrow⟩ := lintegral_restarted_readouts_on_continuationCode hq E hmass
    (σ := σ) (X := fun p v => finiteRetainedMarkedReadout ℓ cutoff (X p v)) H
  exact ⟨r, p, hp, hrow⟩

/-- On one coupled subsequence all matched siblings with a positive
cutoff margin and a compact birth-size bound have a live coded
continuation. The starting subsequence can already carry calibrated
clocks or other almost-sure convergences. -/
theorem exists_subseq_ordinary_matched_sibling_codes_at_perimeters
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {p : ℕ → ℕ} (hp : Tendsto p atTop atTop)
    (K : ℕ → ℕ) {W : Type*} [MeasurableSpace W] {μ : Measure W}
    {X : ℕ → W → BMap} (hX : ∀ n, MeasurePreserving (X n) μ (boltzmannLaw q (p n)))
    {I : Type*} [Countable I] (ε M δ : I → ℝ)
    (hε : ∀ i, 0 < ε i) (hM : ∀ i, 0 < M i) (hδ : ∀ i, 0 < δ i)
    (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
    ∃ (φ : ℕ → ℕ) (H : ∀ (n : ℕ) (a : List Bool), BMap →
        Unit ⊕ FiniteStopCylinder layerAlgorithm (p n) (SiblingContinuationStop (K n) a)),
      StrictMono φ ∧ (∀ n a, Measurable (H n a)) ∧
      (∀ n a u [Finite u.Dart] E, H n a u = Sum.inr E ↔ u ∈ E.val) ∧
      ∀ᵐ w ∂μ, ∀ (i : I) (a : List Bool), ∀ᶠ n in atTop,
        let k := ψ (φ n)
        let u := X k w
        let s := δ i * (p k : ℝ)
        ∀ (t : ℕ) (slot : Bool → ℕ) (d : u.Dart),
          layerAlgorithm.next u (layerAlgorithm.explore u t) = some d →
          s ≤ (K k : ℝ) + 1 →
          (∀ b, RetainedSplitSlot layerAlgorithm (K k) a b u (t + 1) (slot b) ∧
            ε i * (p k : ℝ) ≤ daughterHalfPerim u (t + 1) (slot b) 0 ∧
            (daughterHalfPerim u (t + 1) (slot b) 0 : ℝ) ≤ M i * (p k : ℝ) ∧
            (K k : ℝ) + s ≤ daughterHalfPerim u (t + 1) (slot b) 0) →
          H k a u ≠ Sum.inl () := by
  choose H hH hE hstop using fun n a => exists_measurable_finiteStopCylinder_code
    (ℓ := p n) (isFiniteHistoryStop_siblingContinuationStop (K n) a)
  obtain ⟨φ, hφ, hwin⟩ :=
    exists_subseq_ordinary_retainedSplit_good_windows_at_perimeters hq hθ hp K hX ε M δ hε hM hδ ψ hψ
  have hfin (k : ℕ) : ∀ᵐ w ∂μ, Finite (X k w).Dart ∧ (X k w).perimeter = 2 * p k := by
    have Hk : ∀ᵐ u : BMap ∂μ.map (X k), Finite u.Dart ∧ u.perimeter = 2 * p k := by
      rw [(hX k).map_eq]
      exact P64.ae_finiteDart_perimeter_boltzmannLaw q (p k)
    exact ae_of_ae_map (hX k).measurable.aemeasurable Hk
  refine ⟨φ, H, hφ, hH, fun n a u _ E => hE n a u E, ?_⟩
  filter_upwards [hwin, ae_all_iff.mpr hfin] with w hw hf i a
  filter_upwards [hw i a false, hw i a true] with n h₀ h₁
  dsimp only
  intro t slot d hd hs hmatch
  let k := ψ (φ n)
  let u := X k w
  let : Finite u.Dart := (hf k).1
  have hgood (b : Bool) : ¬ DaughterWindowBad u (t + 1) (slot b) (δ i * (p k : ℝ)) := by
    have H (b : Bool) := hmatch b
    cases b
    · simpa only [k, u] using
        h₀ t (slot false) (H false).1
          (by simpa only [k, Nat.cast_add, Nat.cast_one] using (H false).2.1)
          (by simpa only [k, Nat.cast_add, Nat.cast_one] using (H false).2.2.1)
    · simpa only [k, u] using
        h₁ t (slot true) (H true).1
          (by simpa only [k, Nat.cast_add, Nat.cast_one] using (H true).2.1)
          (by simpa only [k, Nat.cast_add, Nat.cast_one] using (H true).2.2.1)
  exact (hstop k a u (hf k).2).2
    (exists_siblingContinuationStop_of_good_windows hd slot (fun b => (hmatch b).1)
      hs (fun b => (hmatch b).2.2.2) hgood)

theorem exists_subseq_ordinary_matched_sibling_codes
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    (K : ℕ → ℕ) {W : Type*} [MeasurableSpace W] {μ : Measure W}
    {X : ℕ → W → BMap} (hX : ∀ n, MeasurePreserving (X n) μ (boltzmannLaw q (n + 1)))
    {I : Type*} [Countable I] (ε M δ : I → ℝ)
    (hε : ∀ i, 0 < ε i) (hM : ∀ i, 0 < M i) (hδ : ∀ i, 0 < δ i)
    (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
    ∃ (φ : ℕ → ℕ) (H : ∀ (n : ℕ) (a : List Bool), BMap →
        Unit ⊕ FiniteStopCylinder layerAlgorithm (n + 1) (SiblingContinuationStop (K (n + 1)) a)),
      StrictMono φ ∧ (∀ n a, Measurable (H n a)) ∧
      (∀ n a u [Finite u.Dart] E, H n a u = Sum.inr E ↔ u ∈ E.val) ∧
      ∀ᵐ w ∂μ, ∀ (i : I) (a : List Bool), ∀ᶠ n in atTop,
        let k := ψ (φ n)
        let u := X k w
        let s := δ i * ((k + 1 : ℕ) : ℝ)
        ∀ (t : ℕ) (slot : Bool → ℕ) (d : u.Dart),
          layerAlgorithm.next u (layerAlgorithm.explore u t) = some d →
          s ≤ (K (k + 1) : ℝ) + 1 →
          (∀ b, RetainedSplitSlot layerAlgorithm (K (k + 1)) a b u (t + 1) (slot b) ∧
            ε i * ((k + 1 : ℕ) : ℝ) ≤ daughterHalfPerim u (t + 1) (slot b) 0 ∧
            (daughterHalfPerim u (t + 1) (slot b) 0 : ℝ) ≤ M i * ((k + 1 : ℕ) : ℝ) ∧
            (K (k + 1) : ℝ) + s ≤ daughterHalfPerim u (t + 1) (slot b) 0) →
          H k a u ≠ Sum.inl () := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    exists_subseq_ordinary_matched_sibling_codes_at_perimeters hq hθ
      (p := fun n => n + 1) (tendsto_add_atTop_nat 1) (fun n => K (n + 1))
      hX ε M δ hε hM hδ ψ hψ

end GrowthFragmentationMartingales.T68R
