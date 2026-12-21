/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.CutReadoutLaw
public import GrowthFragmentationMartingales.Proofs.T68W.DaughterPathLaw

public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical ENNReal NNReal

namespace GrowthFragmentationMartingales.T68R

open T68

/-- Every actual peel of the filling is replayed by an ambient peel. -/
theorem exists_cutReplayIndex_peel {m : BMap} [Finite m.Dart] {start cutoff : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) [Finite (H.filling hc).Dart]
    {a : List Bool} (ha : (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff start)
    {r : ℕ} (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    (hbefore : ∀ n < start, ¬ LayerSettled r (layerAlgorithm.explore m n))
    {j : ℕ} {d : (H.filling hc).Dart}
    (hd : layerAlgorithm.next (H.filling hc) (layerAlgorithm.explore (H.filling hc) j) = some d) :
    ∃ k, cutReplayIndex H hc k = j ∧ cutReplayIndex H hc (k + 1) = j + 1 ∧
      layerAlgorithm.next m (layerAlgorithm.explore m (start + k)) = some (H.incl hc d) ∧
      boundarySideHeight m (H.incl hc d) = r + boundarySideHeight (H.filling hc) d := by
  let u := H.filling hc
  let A := layerAlgorithm
  let J := cutReplayIndex H hc
  let h := boundarySideHeight u d + 1
  obtain ⟨n, hn⟩ := exists_firstSettled m (finite_hasFiniteApproximants m) (r + h)
  have hle : start ≤ n := by
    by_contra! hlt
    exact hbefore n hlt (fun b hb x hx =>
      (WithTop.coe_le_coe.mpr (Nat.le_add_right r h)).trans (hn.1 b hb x hx))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  have HJ := firstSettled_cutReplayIndex H hc ha hh hn
  have hlt : j < J k := by
    by_contra! hh'
    have hsettled := layerSettled_mono_time (finite_hasFiniteApproximants u) hh' HJ.1
    obtain ⟨b, hb, hdb⟩ := A.mem_hole u _ d hd
    have V := valid_of_edgeReachable (perimeter_pos u) (explore_reachable A u j)
    have hlow := hsettled b hb d hdb
    rw [exploredHeight_eq (layerAlgorithm_exploredPath u j _ (V.right_side b hb d hdb))] at hlow
    exact (Nat.not_succ_le_self (boundarySideHeight u d)) (WithTop.coe_le_coe.mp hlow)
  let hex : ∃ v, j < J v := ⟨k, hlt⟩
  let v := Nat.find hex
  have hv : j < J v := Nat.find_spec hex
  have hv0 : v ≠ 0 := by
    intro hzero
    rw [hzero] at hv
    exact Nat.not_lt_zero _ hv
  obtain ⟨w, hw⟩ := Nat.exists_eq_succ_of_ne_zero hv0
  have hwle : J w ≤ j := le_of_not_gt (Nat.find_min hex (show w < Nat.find hex by omega))
  rw [hw] at hv
  rcases cutReplayIndex_step H hc ha hh w with he | ⟨he, d', hd', hdm, hheight⟩
  · change J (w + 1) = J w at he
    change j < J (w + 1) at hv
    omega
  · change J (w + 1) = J w + 1 at he
    change j < J (w + 1) at hv
    have hj : J w = j := by omega
    have hd'' : A.next u (A.explore u (J w)) = some d := by rw [hj]; exact hd
    have hdd : d' = d := Option.some.inj (hd'.symm.trans hd'')
    subst d'
    exact ⟨w, hj, he.trans (congrArg (· + 1) hj), hdm, hheight⟩

private theorem not_child_present_with_parent {m : BMap} {cutoff n : ℕ} {a : List Bool} {bit : Bool}
    {b c : List m.Dart}
    (hb : (b, some a) ∈ retainedAddresses layerAlgorithm m cutoff n)
    (hc : (c, some (a ++ [bit])) ∈ retainedAddresses layerAlgorithm m cutoff n) : False := by
  let L := retainedAddresses layerAlgorithm m cutoff n
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hb
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hc
  have hi' : L[i.val] = (b, some a) := by simpa only [List.get_eq_getElem] using hi
  have hj' : L[j.val] = (c, some (a ++ [bit])) := by simpa only [List.get_eq_getElem] using hj
  have H := List.pairwise_iff_getElem.mp (retainedAddresses_incomparable layerAlgorithm m cutoff n)
  rcases lt_trichotomy i.val j.val with h | h | h
  · have HH := H i j i.isLt j.isLt h
    rw [hi', hj'] at HH
    exact (HH _ _ rfl rfl).1 (List.prefix_append ..)
  · have he : i = j := Fin.ext h
    subst j
    rw [hi'] at hj'
    have hv := congrArg (fun x : List m.Dart × Option (List Bool) => x.2.map List.length) hj'
    simp only [Option.map_some, Option.some.injEq, List.length_append, List.length_singleton] at hv
    omega
  · have HH := H j i j.isLt i.isLt h
    rw [hi', hj'] at HH
    exact (HH _ _ rfl rfl).2 (List.prefix_append ..)

/-- A split mark records a retained child's birth cycle length and the
height of the peel creating that child. -/
@[expose] def RetainedBirthMark (m : BMap) (cutoff start : ℕ) (a : List Bool) (bit : Bool)
    (height size : ℕ) : Prop :=
  ∃ n ≥ start, ∃ d : m.Dart, layerAlgorithm.next m (layerAlgorithm.explore m n) = some d ∧
    boundarySideHeight m d = height ∧
    (∃ b, (b, some a) ∈ retainedAddresses layerAlgorithm m cutoff n) ∧
    ∃ b : List m.Dart, (b, some (a ++ [bit])) ∈ retainedAddresses layerAlgorithm m cutoff (n + 1) ∧
      b.length = size

/-- The ambient birth marks after a uniform cut agree with the
filling's birth marks after translating addresses and heights. -/
theorem retainedBirthMark_iff_cut {m : BMap} [Finite m.Dart] {start cutoff : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) [Finite (H.filling hc).Dart]
    {a : List Bool} (ha : (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff start)
    {r : ℕ} (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    (hbefore : ∀ n < start, ¬ LayerSettled r (layerAlgorithm.explore m n))
    (v : List Bool) (bit : Bool) (height size : ℕ) :
    RetainedBirthMark m cutoff start (a ++ v) bit (r + height) size ↔
      RetainedBirthMark (H.filling hc) cutoff 0 v bit height size := by
  let u := H.filling hc
  let J := cutReplayIndex H hc
  constructor
  · rintro ⟨n, hn, d, hd, hheight, ⟨b, hb⟩, b', hb', hp⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hparent := (cut_retainedAddresses_length_mem_iff H hc ha hh k v b.length).mp ⟨b, hb, rfl⟩
    have hchild := (cut_retainedAddresses_length_mem_iff H hc ha hh (k + 1) (v ++ [bit]) size).mp
      ⟨b', by simpa only [← Nat.add_assoc, ← List.append_assoc] using hb', hp⟩
    obtain ⟨x, hx, _⟩ := hparent
    obtain ⟨y, hy, hlen⟩ := hchild
    rcases cutReplayIndex_step H hc ha hh k with he | ⟨he, e, hf, hm, hshift⟩
    · exact (not_child_present_with_parent hx (he ▸ hy)).elim
    · have hde : d = H.incl hc e := Option.some.inj (hd.symm.trans hm)
      subst d
      have hh' : boundarySideHeight u e = height := Nat.add_left_cancel (hshift.symm.trans hheight)
      exact ⟨J k, Nat.zero_le _, e, hf, hh', ⟨x, hx⟩, y, he ▸ hy, hlen⟩
  · rintro ⟨j, _, d, hd, hheight, ⟨b, hb⟩, b', hb', hp⟩
    obtain ⟨k, hk, hk', hnext, hshift⟩ := exists_cutReplayIndex_peel H hc ha hh hbefore hd
    obtain ⟨x, hx, _⟩ := (cut_retainedAddresses_length_mem_iff H hc ha hh k v b.length).mpr
      ⟨b, hk.symm ▸ hb, rfl⟩
    obtain ⟨y, hy, hlen⟩ := (cut_retainedAddresses_length_mem_iff H hc ha hh (k + 1) (v ++ [bit]) size).mpr
      ⟨b', hk'.symm ▸ hb', hp⟩
    exact ⟨start + k, Nat.le_add_right .., _, hnext, hshift.trans (congrArg (r + ·) hheight),
      ⟨x, hx⟩, y, by simpa only [← Nat.add_assoc, ← List.append_assoc] using hy, hlen⟩

/-- A birth already observed in a finite history transfers across the
history isomorphism. -/
theorem RetainedBirthMark.of_historySame {m u : BMap} [Finite m.Dart] [Finite u.Dart]
    {k : ℕ} (hi : (layerAlgorithm.explore m k).Same (layerAlgorithm.explore u k))
    {cutoff start n : ℕ} (hkn : n + 1 ≤ k) {a : List Bool} {bit : Bool} {height size : ℕ}
    (hn : start ≤ n) {d : m.Dart} (hd : layerAlgorithm.next m (layerAlgorithm.explore m n) = some d)
    (hh : boundarySideHeight m d = height)
    {b c : List m.Dart} (hb : (b, some a) ∈ retainedAddresses layerAlgorithm m cutoff n)
    (hc : (c, some (a ++ [bit])) ∈ retainedAddresses layerAlgorithm m cutoff (n + 1))
    (hp : c.length = size) :
    RetainedBirthMark u cutoff start a bit height size := by
  let A := layerAlgorithm
  obtain ⟨f, hf⟩ := hi
  have hprefix := finite_history_prefix_iso A ((Nat.le_succ n).trans hkn) hf
  let g := across f
  have hd' : A.next u (A.explore u n) = some (g d) := by
    have H := A.next_eq m u _ _ f (explore_reachable A m n) (explore_reachable A u n) hprefix
    simpa only [A, hd, Option.map_some] using H
  have hheight : boundarySideHeight u (g d) = height := by
    obtain ⟨b, hb, hdb⟩ := A.mem_hole m _ d hd
    have vm := valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m n)
    have vu := valid_of_edgeReachable (perimeter_pos u) (explore_reachable A u n)
    have hub := hprefix.holes.symm ▸ List.mem_map_of_mem hb
    have H := exploredHeight_across hprefix vm (vm.right_side b hb d hdb)
    rw [exploredHeight_eq (layerAlgorithm_exploredPath m n _ (vm.right_side b hb d hdb)),
      exploredHeight_eq (layerAlgorithm_exploredPath u n _
        (vu.right_side (b.map g) hub (g d) (List.mem_map_of_mem hdb)))] at H
    exact (WithTop.coe_injective H).trans hh
  refine ⟨n, hn, g d, hd', hheight, ⟨b.map g, ?_⟩, c.map g, ?_, by simpa only [List.length_map] using hp⟩
  · rw [retainedAddresses_map_of_history_iso A cutoff hf n ((Nat.le_succ n).trans hkn)]
    exact List.mem_map_of_mem hb
  · rw [retainedAddresses_map_of_history_iso A cutoff hf (n + 1) hkn]
    exact List.mem_map_of_mem hc

private theorem RetainedBirthMark.of_finiteIso {m u : BMap} [Finite m.Dart] [Finite u.Dart]
    (hi : m.Iso u) {cutoff start : ℕ} {a : List Bool} {bit : Bool} {height size : ℕ}
    (h : RetainedBirthMark m cutoff start a bit height size) :
    RetainedBirthMark u cutoff start a bit height size := by
  obtain ⟨n, hn, d, hd, hh, ⟨b, hb⟩, c, hc, hp⟩ := h
  exact RetainedBirthMark.of_historySame (explore_same_of_finiteIso layerAlgorithm hi (n + 1))
    le_rfl hn hd hh hb hc hp

theorem retainedBirthMark_iff_of_finiteIso {m u : BMap} [Finite m.Dart] (hi : m.Iso u)
    (cutoff start : ℕ) (a : List Bool) (bit : Bool) (height size : ℕ) :
    RetainedBirthMark m cutoff start a bit height size ↔ RetainedBirthMark u cutoff start a bit height size := by
  let : Finite u.Dart := by
    obtain ⟨f, _⟩ := hi
    exact Finite.of_equiv _ f
  exact ⟨RetainedBirthMark.of_finiteIso hi,
    RetainedBirthMark.of_finiteIso (@Setoid.symm BMap BMap.isoSetoid _ _ hi)⟩

/-- All future settled-height coordinates together with the retained
birth marks, indexed by relative address, bit, height and length. -/
abbrev RetainedMarkedReadout := (ℕ → List Bool → ℝ) × (List Bool → Bool → ℕ → ℕ → Bool)

/-- Joint marked observation of the continuation after a specified cut. -/
@[expose] noncomputable def retainedMarkedReadout (ℓ cutoff start r : ℕ) (a : List Bool) (u : BMap) :
    RetainedMarkedReadout :=
  (fun h v => retainedLabelAt ℓ cutoff (r + h) u (a ++ v),
    fun v bit h p => decide (RetainedBirthMark u cutoff start (a ++ v) bit (r + h) p))

private theorem same_decision {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    decide P = decide Q := by
  by_cases hp : P
  · simp [hp, h.mp hp]
  · simp [hp, h.not.mp hp]

/-- Use a constant value off the finite-map support to obtain a
globally measurable version of the marked observation. -/
@[expose] noncomputable def finiteRetainedMarkedReadoutAt (ℓ cutoff start r : ℕ) (a : List Bool) (u : BMap) :
    RetainedMarkedReadout :=
  if Finite u.Dart then retainedMarkedReadout ℓ cutoff start r a u else (0, fun _ _ _ _ => false)

theorem measurable_finiteRetainedMarkedReadoutAt (ℓ cutoff start r : ℕ) (a : List Bool) :
    Measurable (finiteRetainedMarkedReadoutAt ℓ cutoff start r a) := by
  apply measurable_finite_readout
  intro m u hm hi
  let : Finite m.Dart := hm
  refine Prod.ext (funext fun h => funext fun v => retainedHeightReadout_eq_of_finiteIso hi _ _ _ _) ?_
  funext v bit h p
  exact same_decision (retainedBirthMark_iff_of_finiteIso hi _ _ _ _ _ _)

/-- Joint marked observation of a fresh filling, extended measurably
off the finite-map support of the ordinary law. -/
@[expose] noncomputable def finiteRetainedMarkedReadout (ℓ cutoff : ℕ) (u : BMap) :
    RetainedMarkedReadout :=
  finiteRetainedMarkedReadoutAt ℓ cutoff 0 0 [] u

theorem measurable_finiteRetainedMarkedReadout (ℓ cutoff : ℕ) :
    Measurable (finiteRetainedMarkedReadout ℓ cutoff) :=
  measurable_finiteRetainedMarkedReadoutAt ℓ cutoff 0 0 []

/-- The filling determines the joint ambient readout of all settled
coordinates and post-cut birth marks. -/
theorem retainedMarkedReadout_eq_cut {m : BMap} [Finite m.Dart] {start cutoff ℓ : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) [Finite (H.filling hc).Dart]
    {a : List Bool} (ha : (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff start)
    {r : ℕ} (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    (hbefore : ∀ n < start, ¬ LayerSettled r (layerAlgorithm.explore m n)) :
    retainedMarkedReadout ℓ cutoff start r a m = finiteRetainedMarkedReadout ℓ cutoff (H.filling hc) := by
  rw [finiteRetainedMarkedReadout, finiteRetainedMarkedReadoutAt, ite_eq_left ‹Finite (H.filling hc).Dart›]
  apply Prod.ext
  · simpa only [retainedMarkedReadout, Nat.zero_add, List.nil_append] using
      (retainedHeightReadout_eq_cut (ℓ := ℓ) H hc ha hh hbefore)
  · funext v bit h p
    simp only [retainedMarkedReadout, Nat.zero_add, List.nil_append]
    exact same_decision (retainedBirthMark_iff_cut H hc ha hh hbefore v bit h p)

/-- The ordinary restart law pushed forward to the joint marked
ambient readout at a uniform continuation slot. -/
theorem measure_ordinary_uniformCut_marked_readout
    {q : ℕ → NNReal} {c₀ γ θ : ℝ} (hq : IsWeightClass q c₀ γ θ)
    {m : BMap} [Finite m.Dart] {ℓ start cutoff r : ℕ} (hp : m.perimeter = 2 * ℓ)
    {a : List Bool} (j : Fin (layerAlgorithm.explore m start).holes.length)
    (hlabel : retainedSlotAddress layerAlgorithm m cutoff start j.val = some a)
    (hr : ∀ d ∈ (layerAlgorithm.explore m start).holes[j.val], boundarySideHeight m d = r)
    (hbefore : ∀ n < start, ¬ LayerSettled r (layerAlgorithm.explore m n))
    {B : Set RetainedMarkedReadout} (hB : MeasurableSet B) :
    let E := {u | (layerAlgorithm.explore m start).Same (layerAlgorithm.explore u start)}
    boltzmannLaw q ℓ {u | u ∈ E ∧ retainedMarkedReadout ℓ cutoff start r a u ∈ B} =
      boltzmannLaw q ℓ E *
        ((boltzmannLaw q ((layerAlgorithm.explore m start).holes[j.val].length / 2)).map
          (finiteRetainedMarkedReadout ℓ cutoff)) B := by
  refine measure_ordinary_restart_observation hq hp j (measurable_finiteRetainedMarkedReadout ℓ cutoff)
    (retainedMarkedReadout ℓ cutoff start r a) ?_ hB
  intro u _ hs d hd H
  obtain ⟨c, hc, haddr, hh, hb⟩ := cutReadout_conditions_of_same j hlabel hr hbefore hs
  have he := Option.some.inj (hd.symm.trans hc)
  subst c
  let hm := List.mem_of_getElem? hd
  let : Finite (H.filling hm).Dart := inferInstanceAs (Finite (cutDartSet u.toRootedMap d))
  exact retainedMarkedReadout_eq_cut H hm haddr hh hb

/-- Specialize the marked observation law to the daughter's own
first uniform continuation slot. -/
theorem measure_ordinary_daughterLayer_marked_readout
    {q : ℕ → NNReal} {c₀ γ θ : ℝ} (hq : IsWeightClass q c₀ γ θ)
    {m : BMap} [Finite m.Dart] {ℓ t slot k cutoff : ℕ} (hp : m.perimeter = 2 * ℓ)
    {d : m.Dart} (hd : layerAlgorithm.next m (layerAlgorithm.explore m t) = some d)
    {a : List Bool} (j : Fin (layerAlgorithm.explore m (t + 1 + k)).holes.length)
    (hs : T68W.DaughterLayerStop (t + 1) slot (boundarySideHeight m d) m k j.val)
    (hlabel : retainedSlotAddress layerAlgorithm m cutoff (t + 1 + k) j.val = some a)
    {B : Set RetainedMarkedReadout} (hB : MeasurableSet B) :
    let start := t + 1 + k
    let E := {u | (layerAlgorithm.explore m start).Same (layerAlgorithm.explore u start)}
    boltzmannLaw q ℓ {u | u ∈ E ∧ retainedMarkedReadout ℓ cutoff start (boundarySideHeight m d + 1) a u ∈ B} =
      boltzmannLaw q ℓ E *
        ((boltzmannLaw q ((layerAlgorithm.explore m start).holes[j.val].length / 2)).map
          (finiteRetainedMarkedReadout ℓ cutoff)) B :=
  measure_ordinary_uniformCut_marked_readout hq hp j hlabel
    (T68W.daughterLayerStop_height (finite_hasFiniteApproximants m) hd hs
      (List.getElem?_eq_getElem j.isLt)) (daughterLayerStop_not_settled_before hd hs) hB

/-- The probability law of the whole marked continuation, conditional
on a positive-mass uniform history cylinder. -/
theorem daughterConditionalLaw_map_marked_readout
    {q : ℕ → NNReal} {c₀ γ θ : ℝ} (hq : IsWeightClass q c₀ γ θ)
    {m : BMap} [Finite m.Dart] {ℓ start cutoff r : ℕ} (hp : m.perimeter = 2 * ℓ)
    {a : List Bool} (j : Fin (layerAlgorithm.explore m start).holes.length)
    (hlabel : retainedSlotAddress layerAlgorithm m cutoff start j.val = some a)
    (hr : ∀ d ∈ (layerAlgorithm.explore m start).holes[j.val], boundarySideHeight m d = r)
    (hbefore : ∀ n < start, ¬ LayerSettled r (layerAlgorithm.explore m n))
    (hmass : boltzmannLaw q ℓ {u | (layerAlgorithm.explore m start).Same (layerAlgorithm.explore u start)} ≠ 0) :
    (T68W.daughterConditionalLaw q ℓ m start).map (finiteRetainedMarkedReadoutAt ℓ cutoff start r a) =
      (boltzmannLaw q ((layerAlgorithm.explore m start).holes[j.val].length / 2)).map
        (finiteRetainedMarkedReadout ℓ cutoff) := by
  let E := {u | (layerAlgorithm.explore m start).Same (layerAlgorithm.explore u start)}
  let F := finiteRetainedMarkedReadoutAt ℓ cutoff start r a
  let μ := boltzmannLaw q ℓ
  have hE : MeasurableSet E := by
    obtain ⟨R, hR⟩ := exploreEvent_ball_invariant layerAlgorithm m start
    exact measurableSet_of_ball_invariant R hR
  change μ E ≠ 0 at hmass
  have htop : μ E ≠ ⊤ := by
    have hℓ : 0 < ℓ := by have := perimeter_pos m; omega
    let : IsProbabilityMeasure μ :=
      N12.boltzmannLaw_prob q hℓ (partWfull_pos hq hℓ) (partWfull_ne_top hq hℓ).lt_top
    exact measure_ne_top _ _
  ext B hB
  have hF := measurable_finiteRetainedMarkedReadoutAt ℓ cutoff start r a
  rw [Measure.map_apply hF hB, T68W.daughterConditionalLaw, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply' hE]
  have he : μ (F ⁻¹' B ∩ E) =
      μ {u | u ∈ E ∧ retainedMarkedReadout ℓ cutoff start r a u ∈ B} := by
    apply measure_congr
    filter_upwards [P64.ae_finiteDart_boltzmannLaw q ℓ] with u hu
    apply propext
    simp only [mem_inter_iff, mem_preimage, F, finiteRetainedMarkedReadoutAt, ite_eq_left hu]
    exact and_comm
  change (μ E)⁻¹ * μ (F ⁻¹' B ∩ E) = _
  rw [he, measure_ordinary_uniformCut_marked_readout hq hp j hlabel hr hbefore hB,
    ← mul_assoc, ENNReal.inv_mul_cancel hmass htop, one_mul]

end GrowthFragmentationMartingales.T68R
