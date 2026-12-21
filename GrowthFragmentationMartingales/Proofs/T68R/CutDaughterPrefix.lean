/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.CutRestartRow
public import GrowthFragmentationMartingales.Proofs.T68R.SplitActivation
public import GrowthFragmentationMartingales.Proofs.T68W.DaughterPrefixEstimate
public import GrowthFragmentationMartingales.Proofs.P66.MarkedSlots

public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical NNReal

namespace GrowthFragmentationMartingales.T68R

open T68 T68W Corollary19Node

private theorem mem_labelCutoffDaughters_of_unique_large {m : BMap} {cutoff : ℕ} {a : List Bool}
    {L : List (List m.Dart)} (hn : L.Nodup) {c : List m.Dart} (hc : c ∈ L)
    (hlarge : cutoff < c.length / 2) (hsmall : ∀ b ∈ L, b ≠ c → b.length / 2 ≤ cutoff) :
    (c, some a) ∈ labelCutoffDaughters cutoff (some a) L := by
  cases L with
  | nil => simp at hc
  | cons b L =>
    cases L with
    | nil =>
      have he := List.mem_singleton.mp hc
      subst b
      simp [labelCutoffDaughters, hlarge]
    | cons d L =>
      cases L with
      | nil =>
        have hne : b ≠ d := by simpa using hn
        rcases List.mem_cons.mp hc with rfl | hc
        · have hs := hsmall d (by simp) hne.symm
          simp [labelCutoffDaughters, hlarge, Nat.not_lt_of_ge hs]
        · have he := List.mem_singleton.mp hc
          subst d
          have hs := hsmall b (by simp) hne
          simp [labelCutoffDaughters, hlarge, Nat.not_lt_of_ge hs]
      | cons e L =>
        exact List.mem_map.mpr ⟨c, hc, by simp only [ite_eq_left hlarge]⟩

private theorem peelHole_nodup_of_next {m : BMap} [Finite m.Dart] {n : ℕ} {b : List m.Dart} {d : m.Dart}
    (hd : layerAlgorithm.next m (layerAlgorithm.explore m n) = some d)
    (hb : b ∈ (layerAlgorithm.explore m n).holes) (hdb : d ∈ b) :
    (peelHole (layerAlgorithm.explore m n).faces d (after d b)).Nodup := by
  let e := layerAlgorithm.explore m n
  let U (v : List m.Dart) := if d ∈ v then peelHole e.faces d (after d v) else [v]
  obtain ⟨l, s, hs⟩ := List.append_of_mem hb
  have H := P66.frontier_holes_nodup
    (frontier_of_reachable (perimeter_pos m) (explore_reachable layerAlgorithm m (n + 1)))
  rw [EdgePeelingAlgorithm.explore, hd] at H
  change (e.holes.flatMap U).Nodup at H
  rw [show e.holes = l ++ b :: s from hs, List.flatMap_append, List.flatMap_cons] at H
  simpa only [U, ite_eq_left hdb] using
    (List.nodup_append'.mp ((List.nodup_append'.mp H).2.1)).1

/-- A daughter keeps its birth address during the partial prefix when
the continuing cycle stays above the cutoff and all other births
stay below it. -/
theorem daughterAt_retained_of_prefix {m : BMap} [Finite m.Dart] {birth slot cutoff k : ℕ} {a : List Bool}
    (hslot : retainedSlotAddress layerAlgorithm m cutoff birth slot = some a)
    (hsize : ∀ i ≤ k, cutoff < daughterHalfPerim m birth slot i)
    (hside : ∀ i < k, ∀ {b c w : List m.Dart} {d : m.Dart},
      daughterAt layerAlgorithm m birth slot i = some b →
      layerAlgorithm.next m (layerAlgorithm.explore m (birth + i)) = some d → d ∈ b →
      daughterAt layerAlgorithm m birth slot (i + 1) = some c →
      w ∈ peelHole (layerAlgorithm.explore m (birth + i)).faces d (after d b) →
      w ≠ c → w.length / 2 ≤ cutoff)
    {c : List m.Dart} (hc : daughterAt layerAlgorithm m birth slot k = some c) :
    (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff (birth + k) := by
  let A := layerAlgorithm
  let L := retainedAddresses A m cutoff
  have H (i : ℕ) (hi : i ≤ k) :
      ∀ c, daughterAt A m birth slot i = some c → (c, some a) ∈ L (birth + i) := by
    induction i with
    | zero =>
      intro c hc
      obtain ⟨hj, he⟩ := retainedSlotAddress_spec hslot
      change (A.explore m birth).holes[slot]? = some c at hc
      have hh := congrArg (fun l : List (List m.Dart) => l[slot]?)
        (retainedAddresses_map_fst A m cutoff birth)
      rw [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, hc] at hh
      rw [Nat.add_zero, ← Option.some.inj hh, ← he, Prod.mk.eta]
      exact List.getElem_mem hj
    | succ i ih =>
      intro c hc
      cases hb : daughterAt A m birth slot i with
      | none => simp only [daughterAt, hb, Option.bind_none, reduceCtorEq] at hc
      | some b =>
        have hm := ih (Nat.le_of_succ_le hi) b hb
        have hmem := daughterAt_mem A m birth slot i hb
        have hcut : cutoff < c.length / 2 := by
          have ht := hsize (i + 1) hi
          change cutoff < ((daughterAt A m birth slot (i + 1)).map List.length).getD 0 / 2 at ht
          simpa only [hc, Option.map_some, Option.getD_some] using ht
        rw [← Nat.add_assoc]
        cases hd : layerAlgorithm.next m (layerAlgorithm.explore m (birth + i)) with
        | none =>
          have he : b = c := by
            simpa only [A, daughterAt, hb, Option.bind_some, hd, Option.some.injEq] using hc
          subst c
          simpa only [L, A, retainedAddresses, hd] using hm
        | some d =>
          change (c, some a) ∈ retainedAddresses A m cutoff (birth + i + 1)
          rw [retainedAddresses, hd]
          refine List.mem_flatMap.mpr ⟨(b, some a), hm, ?_⟩
          change (c, some a) ∈ (if d ∈ b then labelCutoffDaughters cutoff (some a)
            (peelHole (A.explore m (birth + i)).faces d (after d b)) else [(b, some a)])
          by_cases hdb : d ∈ b
          · rw [ite_eq_left hdb]
            have Hpick : EdgePeelingAlgorithm.pickLargest
                (peelHole (A.explore m (birth + i)).faces d (after d b)) = some c := by
              simpa only [A, daughterAt, hb, Option.bind_some, hd, ite_eq_left hdb] using hc
            apply mem_labelCutoffDaughters_of_unique_large (peelHole_nodup_of_next hd hmem hdb)
              (List.mem_of_find?_eq_some Hpick) hcut
            exact fun w hw he => hside i (Nat.lt_of_succ_le hi) hb hd hdb hc hw he
          · rw [ite_eq_right hdb, List.mem_singleton]
            have he : b = c := by
              simpa only [A, daughterAt, hb, Option.bind_some, hd, ite_eq_right hdb, Option.some.injEq] using hc
            exact congrArg (fun x => (x, some a)) he.symm
  exact H k le_rfl c hc

/-- On the good skipped-prefix event and with a strict birth-size
margin, the daughter's uniform continuation slot carries the same
retained address as its birth slot. -/
theorem retainedSlotAddress_daughterLayerStop_of_not_skippedBad {m : BMap} [Finite m.Dart]
    {t slot k j cutoff : ℕ} {d : m.Dart}
    (hd : layerAlgorithm.next m (layerAlgorithm.explore m t) = some d)
    (hs : DaughterLayerStop (t + 1) slot (boundarySideHeight m d) m k j)
    {a : List Bool} (ha : retainedSlotAddress layerAlgorithm m cutoff (t + 1) slot = some a)
    {ε : ℝ} (hε : ε ≤ (cutoff : ℝ) + 1)
    (hgap : (cutoff : ℝ) + ε ≤ daughterHalfPerim m (t + 1) slot 0)
    (hgood : ¬ DaughterSkippedBad m t slot ε) :
    retainedSlotAddress layerAlgorithm m cutoff (t + 1 + k) j = some a := by
  have hstop := hs
  obtain ⟨c, hc, hj, _, _⟩ := hstop
  have hsize (i : ℕ) (hi : i ≤ k) : cutoff < daughterHalfPerim m (t + 1) slot i := by
    have H : |(daughterHalfPerim m (t + 1) slot i : ℝ) - daughterHalfPerim m (t + 1) slot 0| < ε :=
      lt_of_not_ge (fun h => hgood ⟨d, k, j, hd, hs, Or.inl ⟨i, hi, h⟩⟩)
    have h := (abs_lt.mp H).1
    exact_mod_cast (show (cutoff : ℝ) < daughterHalfPerim m (t + 1) slot i by linarith)
  have hside (i : ℕ) (hi : i < k) {b c w : List m.Dart} {x : m.Dart}
      (hb : daughterAt layerAlgorithm m (t + 1) slot i = some b)
      (hx : layerAlgorithm.next m (layerAlgorithm.explore m (t + 1 + i)) = some x) (hxb : x ∈ b)
      (hc : daughterAt layerAlgorithm m (t + 1) slot (i + 1) = some c)
      (hw : w ∈ peelHole (layerAlgorithm.explore m (t + 1 + i)).faces x (after x b)) (hn : w ≠ c) :
      w.length / 2 ≤ cutoff := by
    by_contra! h
    have h' : (cutoff : ℝ) + 1 ≤ (w.length / 2 : ℕ) := by exact_mod_cast h
    exact hgood ⟨d, k, j, hd, hs, Or.inr ⟨i, hi, b, c, w, x, hb, hx, hxb, hc, hw, hn, hε.trans h'⟩⟩
  have hret := daughterAt_retained_of_prefix ha hsize hside hc
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hret
  have he : (retainedAddresses layerAlgorithm m cutoff (t + 1 + k))[i.val] = (c, some a) :=
    by simpa only [List.get_eq_getElem] using hi
  have hji : (layerAlgorithm.explore m (t + 1 + k)).holes[i.val]? = some c := by
    rw [← retainedAddresses_map_fst layerAlgorithm m cutoff (t + 1 + k), List.getElem?_map,
      List.getElem?_eq_getElem i.isLt, he, Option.map_some]
  have F := frontier_of_reachable (perimeter_pos m) (explore_reachable layerAlgorithm m (t + 1 + k))
  have hij := P66.frontier_slot_eq F hji hj
  subst j
  exact retainedSlotAddress_of_getElem i.isLt (congrArg Prod.snd he)

/-- A uniform continuation cycle waits, with its address unchanged,
until the global exploration first settles at its height. -/
theorem retainedAddress_mem_firstSettled_of_uniform {m : BMap} [Finite m.Dart]
    {start n cutoff r : ℕ} {a : List Bool} {c : List m.Dart}
    (hstart : start ≤ n) (hn : FirstSettled m r n)
    (hc : (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff start)
    (hh : ∀ d ∈ c, r ≤ boundarySideHeight m d) :
    (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff n := by
  let A := layerAlgorithm
  have H (j : ℕ) (hj : start ≤ j) (hjn : j ≤ n) :
      (c, some a) ∈ retainedAddresses A m cutoff j := by
    induction j, hj using Nat.le_induction with
    | base => exact hc
    | succ j hs ih =>
      have hm := ih (Nat.le_of_succ_le hjn)
      cases hd : layerAlgorithm.next m (layerAlgorithm.explore m j) with
      | none => simpa only [A, retainedAddresses, hd] using hm
      | some d =>
        have hdc : d ∉ c := by
          intro hdc
          have hmin := layerAlgorithm_next_min_height m j hd
          have hsettled : LayerSettled r (A.explore m j) := by
            intro b hb x hx
            have V := valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m j)
            rw [exploredHeight_eq (layerAlgorithm_exploredPath m j _ (V.right_side b hb x hx))]
            exact WithTop.coe_le_coe.mpr ((hh d hdc).trans (hmin b hb x hx))
          exact hn.2 j (Nat.lt_of_succ_le hjn) hsettled
        change (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff (j + 1)
        rw [retainedAddresses, hd]
        exact List.mem_flatMap.mpr ⟨(c, some a), hm, by simp only [ite_eq_right hdc, List.mem_singleton]⟩
  exact H n hstart le_rfl

/-- Under the good prefix event, the actual slot at the daughter's
own continuation also occurs at the first common settled layer. -/
theorem exists_retainedSlotAddress_firstSettled_daughter_with_cycle
    {m : BMap} [Finite m.Dart] {t slot k j n cutoff : ℕ} {d : m.Dart}
    (hd : layerAlgorithm.next m (layerAlgorithm.explore m t) = some d)
    (hs : DaughterLayerStop (t + 1) slot (boundarySideHeight m d) m k j)
    (hn : FirstSettled m (boundarySideHeight m d + 1) n)
    {a : List Bool} (ha : retainedSlotAddress layerAlgorithm m cutoff (t + 1) slot = some a)
    {ε : ℝ} (hε : ε ≤ (cutoff : ℝ) + 1)
    (hgap : (cutoff : ℝ) + ε ≤ daughterHalfPerim m (t + 1) slot 0)
    (hgood : ¬ DaughterSkippedBad m t slot ε) :
    ∃ i : Fin (layerAlgorithm.explore m n).holes.length,
      retainedSlotAddress layerAlgorithm m cutoff n i.val = some a ∧
        (∀ x ∈ (layerAlgorithm.explore m n).holes[i.val], boundarySideHeight m x = boundarySideHeight m d + 1) ∧
        daughterAt layerAlgorithm m (t + 1) slot k = some (layerAlgorithm.explore m n).holes[i.val] := by
  have hlabel := retainedSlotAddress_daughterLayerStop_of_not_skippedBad hd hs ha hε hgap hgood
  have hstart : t + 1 + k ≤ n := le_of_not_gt fun h =>
    daughterLayerStop_not_settled_before hd hs n h hn.1
  have hstop := hs
  obtain ⟨c, hdaughter, hc, _, _⟩ := hstop
  have hh := daughterLayerStop_height (finite_hasFiniteApproximants m) hd hs hc
  obtain ⟨hj, he⟩ := retainedSlotAddress_spec hlabel
  have hec := congrArg (fun l : List (List m.Dart) => l[j]?)
    (retainedAddresses_map_fst layerAlgorithm m cutoff (t + 1 + k))
  rw [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, hc] at hec
  have hlabelc : (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff (t + 1 + k) := by
    rw [← Option.some.inj hec, ← he, Prod.mk.eta]
    exact List.getElem_mem hj
  have hb := retainedAddress_mem_firstSettled_of_uniform hstart hn hlabelc (fun x hx => (hh x hx).ge)
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hb
  have ht : (retainedAddresses layerAlgorithm m cutoff n)[i.val] = (c, some a) :=
    by simpa only [List.get_eq_getElem] using hi
  have hlt : i.val < (layerAlgorithm.explore m n).holes.length := by
    simpa only [← retainedAddresses_map_fst layerAlgorithm m cutoff n, List.length_map] using i.isLt
  have heq : (layerAlgorithm.explore m n).holes[i.val] = c := by
    have H := congrArg (fun l : List (List m.Dart) => l[i.val]?)
      (retainedAddresses_map_fst layerAlgorithm m cutoff n)
    rw [List.getElem?_map, List.getElem?_eq_getElem i.isLt, ht, Option.map_some,
      List.getElem?_eq_getElem hlt] at H
    exact (Option.some.inj H).symm
  exact ⟨⟨i.val, hlt⟩, retainedSlotAddress_of_getElem i.isLt (congrArg Prod.snd ht), heq.symm ▸ hh, heq.symm ▸ hdaughter⟩

/-- Under the good prefix event, the actual slot at the daughter's
own continuation also occurs at the first common settled layer. -/
theorem exists_retainedSlotAddress_firstSettled_daughter
    {m : BMap} [Finite m.Dart] {t slot k j n cutoff : ℕ} {d : m.Dart}
    (hd : layerAlgorithm.next m (layerAlgorithm.explore m t) = some d)
    (hs : DaughterLayerStop (t + 1) slot (boundarySideHeight m d) m k j)
    (hn : FirstSettled m (boundarySideHeight m d + 1) n)
    {a : List Bool} (ha : retainedSlotAddress layerAlgorithm m cutoff (t + 1) slot = some a)
    {ε : ℝ} (hε : ε ≤ (cutoff : ℝ) + 1)
    (hgap : (cutoff : ℝ) + ε ≤ daughterHalfPerim m (t + 1) slot 0)
    (hgood : ¬ DaughterSkippedBad m t slot ε) :
    ∃ i : Fin (layerAlgorithm.explore m n).holes.length,
      retainedSlotAddress layerAlgorithm m cutoff n i.val = some a ∧
        ∀ x ∈ (layerAlgorithm.explore m n).holes[i.val], boundarySideHeight m x = boundarySideHeight m d + 1 := by
  obtain ⟨i, hi, hh, _⟩ :=
    exists_retainedSlotAddress_firstSettled_daughter_with_cycle hd hs hn ha hε hgap hgood
  exact ⟨i, hi, hh⟩

/-- On the common settled history, both retained siblings have the
joint product of their entire marked continuation laws. Their own
uniform continuation slots may have been reached at different times. -/
theorem daughterConditionalLaw_map_sibling_marked_row
    {q : ℕ → NNReal} {c₀ γ θ : ℝ} (hq : IsWeightClass q c₀ γ θ)
    {m : BMap} [Finite m.Dart] {ℓ t n cutoff : ℕ} (hp : m.perimeter = 2 * ℓ)
    {d : m.Dart} (hd : layerAlgorithm.next m (layerAlgorithm.explore m t) = some d)
    (hn : FirstSettled m (boundarySideHeight m d + 1) n)
    {a : List Bool} (slot k j : Bool → ℕ)
    (hs : ∀ b, DaughterLayerStop (t + 1) (slot b) (boundarySideHeight m d) m (k b) (j b))
    (ha : ∀ b, RetainedSplitSlot layerAlgorithm cutoff a b m (t + 1) (slot b))
    {ε : ℝ} (hε : ε ≤ (cutoff : ℝ) + 1)
    (hgap : ∀ b, (cutoff : ℝ) + ε ≤ daughterHalfPerim m (t + 1) (slot b) 0)
    (hgood : ∀ b, ¬ DaughterSkippedBad m t (slot b) ε)
    (hmass : boltzmannLaw q ℓ {u | (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u n)} ≠ 0) :
    ∃ i : Bool ↪ Fin (layerAlgorithm.explore m n).holes.length,
      (∀ b, retainedSlotAddress layerAlgorithm m cutoff n (i b).val = some (a ++ [b])) ∧
      (daughterConditionalLaw q ℓ m n).map
        (fun u b => finiteRetainedMarkedReadoutAt ℓ cutoff n (boundarySideHeight m d + 1) (a ++ [b]) u) =
      MeasureTheory.Measure.pi (fun b =>
        (boltzmannLaw q ((layerAlgorithm.explore m n).holes[(i b).val].length / 2)).map
          (finiteRetainedMarkedReadout ℓ cutoff)) := by
  have H b := exists_retainedSlotAddress_firstSettled_daughter hd (hs b) hn (ha b).2 hε (hgap b) (hgood b)
  choose i hil hih using H
  have hinj : Function.Injective i := by
    intro b b' he
    have he' := congrArg (fun k : Fin (layerAlgorithm.explore m n).holes.length =>
      retainedSlotAddress layerAlgorithm m cutoff n k.val) he
    rw [hil, hil] at he'
    simpa only [Option.some.injEq, List.append_right_inj, List.cons.injEq, and_true] using he'
  let I : Bool ↪ Fin (layerAlgorithm.explore m n).holes.length := ⟨i, hinj⟩
  exact ⟨I, hil, daughterConditionalLaw_map_marked_row hq hp I (fun b => a ++ [b])
    (fun _ => boundarySideHeight m d + 1) hil hih (fun _ => hn.2) hmass⟩

/-- The selected peel has the minimum frontier height, so every
first-settled observation at or below its height precedes that peel. -/
theorem firstSettled_le_peel_of_height_le {m : BMap} [Finite m.Dart] {t n h : ℕ} {d : m.Dart}
    (hd : layerAlgorithm.next m (layerAlgorithm.explore m t) = some d)
    (hh : h ≤ boundarySideHeight m d) (hn : FirstSettled m h n) : n ≤ t := by
  by_contra! hlt
  apply hn.2 t hlt
  intro b hb x hx
  have V := valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m t)
  rw [exploredHeight_eq (layerAlgorithm_exploredPath m t _ (V.right_side b hb x hx))]
  exact WithTop.coe_le_coe.mpr (hh.trans (layerAlgorithm_next_min_height m t hd b hb x hx))

/-- The height readout of a new child and its descendants vanishes
before the common activation layer. -/
theorem retainedLabelAt_child_before_activation {m : BMap} [Finite m.Dart] {t h ℓ cutoff : ℕ}
    {a : List Bool} {bit : Bool} {d : m.Dart} {slot : ℕ}
    (hd : layerAlgorithm.next m (layerAlgorithm.explore m t) = some d)
    (hh : h ≤ boundarySideHeight m d)
    (hs : RetainedSplitSlot layerAlgorithm cutoff a bit m (t + 1) slot) (v : List Bool) :
    retainedLabelAt ℓ cutoff h m (a ++ [bit] ++ v) = 0 := by
  obtain ⟨n, hn⟩ := exists_firstSettled m (finite_hasFiniteApproximants m) h
  have hnt := firstSettled_le_peel_of_height_le hd hh hn
  obtain ⟨k, hk, c, hc⟩ := hs.1
  have he : k = t := Nat.succ.inj hk.symm
  subst k
  apply retainedLabelAt_of_not_mem hn
  rintro ⟨b, hb⟩
  have hp : a <+: a ++ [bit] ++ v := (List.prefix_append ..).trans (List.prefix_append ..)
  have hne : a ≠ a ++ [bit] ++ v := by
    intro he
    have H := congrArg List.length he
    simp only [List.length_append, List.length_singleton] at H
    omega
  exact not_mem_retainedAddress_after_extension layerAlgorithm m cutoff hnt hp hne hb c hc

/-- At the common first settled layer, the whole addressed descendant
path is the shifted filling path with zero before activation. -/
theorem retainedLabelAt_child_eq_from_cut {m : BMap} [Finite m.Dart] {t n ℓ cutoff : ℕ}
    {a : List Bool} {bit : Bool} {d : m.Dart} {slot : ℕ}
    (hd : layerAlgorithm.next m (layerAlgorithm.explore m t) = some d)
    (hs : RetainedSplitSlot layerAlgorithm cutoff a bit m (t + 1) slot)
    (hn : FirstSettled m (boundarySideHeight m d + 1) n)
    (H : CutGeometry (layerAlgorithm.explore m n)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m n).holes) [Finite (H.filling hc).Dart]
    (ha : (c, some (a ++ [bit])) ∈ retainedAddresses layerAlgorithm m cutoff n)
    (hh : ∀ x ∈ c, boundarySideHeight m x = boundarySideHeight m d + 1)
    (h : ℕ) (v : List Bool) :
    retainedLabelAt ℓ cutoff h m (a ++ [bit] ++ v) =
      if boundarySideHeight m d + 1 ≤ h then
        retainedLabelAt ℓ cutoff (h - (boundarySideHeight m d + 1)) (H.filling hc) v
      else 0 := by
  by_cases hle : boundarySideHeight m d + 1 ≤ h
  · rw [ite_eq_left hle]
    have hr := congrFun (congrFun (retainedHeightReadout_eq_cut (ℓ := ℓ) H hc ha hh hn.2)
      (h - (boundarySideHeight m d + 1))) v
    rwa [Nat.add_comm (boundarySideHeight m d + 1), Nat.sub_add_cancel hle] at hr
  · rw [ite_eq_right hle]
    exact retainedLabelAt_child_before_activation hd (by omega) hs v

/-- Changing the mass normalization multiplies each retained
coordinate by the ratio of the two perimeters. -/
theorem retainedLabelAt_change_normalization {p : ℕ} (hp : 0 < p) (ℓ cutoff r : ℕ)
    (u : BMap) (a : List Bool) :
    retainedLabelAt ℓ cutoff r u a = ((p : ℝ) / ℓ) * retainedLabelAt p cutoff r u a := by
  unfold retainedLabelAt
  split
  · dsimp only
    split
    · have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
      rw [div_mul_div_comm, mul_comm (p : ℝ), mul_div_mul_right _ _ hp']
    · rw [mul_zero]
  · rw [mul_zero]

/-- The height path of the child is a birth shift of a fresh filling
path, with its time and size in the parent's units. -/
theorem retainedLabelPathAt_child_eq_fromBirth {m : BMap} [Finite m.Dart] {t n ℓ p cutoff : ℕ}
    (hℓ : 0 < ℓ) (hp : 0 < p) {θ : ℝ} {a : List Bool} {bit : Bool} {d : m.Dart} {slot : ℕ}
    (hd : layerAlgorithm.next m (layerAlgorithm.explore m t) = some d)
    (hs : RetainedSplitSlot layerAlgorithm cutoff a bit m (t + 1) slot)
    (hn : FirstSettled m (boundarySideHeight m d + 1) n)
    (H : CutGeometry (layerAlgorithm.explore m n)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m n).holes) [Finite (H.filling hc).Dart]
    (ha : (c, some (a ++ [bit])) ∈ retainedAddresses layerAlgorithm m cutoff n)
    (hh : ∀ x ∈ c, boundarySideHeight m x = boundarySideHeight m d + 1)
    (v : List Bool) :
    let birth := Real.toNNReal ((boundarySideHeight m d + 1 : ℕ) / (ℓ : ℝ) ^ (θ - 1))
    let scale := Real.toNNReal (((ℓ : ℝ) ^ (θ - 1)) / ((p : ℝ) ^ (θ - 1)))
    (fun s => retainedLabelPathAt θ cutoff ℓ m s (a ++ [bit] ++ v)) =
      fromBirth birth (fun s =>
        ((p : ℝ) / ℓ) * retainedLabelPathAt θ cutoff p (H.filling hc) (scale * s) v) := by
  intro birth scale
  let r := boundarySideHeight m d + 1
  let L := (ℓ : ℝ) ^ (θ - 1)
  let P := (p : ℝ) ^ (θ - 1)
  have hL : 0 < L := Real.rpow_pos_of_pos (by exact_mod_cast hℓ) _
  have hP : 0 < P := Real.rpow_pos_of_pos (by exact_mod_cast hp) _
  have hr : r ≠ 0 := Nat.succ_ne_zero _
  have hb : (birth : ℝ) = r / L := by
    exact Real.coe_toNNReal _ (div_nonneg (Nat.cast_nonneg _) hL.le)
  have hs' : (scale : ℝ) = L / P := Real.coe_toNNReal _ (div_nonneg hL.le hP.le)
  funext s
  rw [retainedLabelPathAt, retainedLabelAt_child_eq_from_cut hd hs hn H hc ha hh, fromBirth]
  have hcondition : r ≤ ⌊L * (s : ℝ)⌋₊ ↔ birth ≤ s := by
    rw [Nat.le_floor_iff' hr, ← NNReal.coe_le_coe, hb, div_le_iff₀ hL, mul_comm (s : ℝ)]
  by_cases h : birth ≤ s
  · rw [ite_eq_left (hcondition.mpr h)]
    rw [ite_eq_left h]
    rw [retainedLabelAt_change_normalization hp, retainedLabelPathAt]
    have he : P * (((scale * (s - birth) : ℝ≥0) : ℝ)) = L * (s : ℝ) - r := by
      rw [NNReal.coe_mul, NNReal.coe_sub h, hb, hs']
      field_simp
    rw [he, Nat.floor_sub_natCast]
  · rw [ite_eq_right (hcondition.not.mpr h), ite_eq_right h]

/-- The parent address is retired from the global height readout
at the same layer that activates its retained children. -/
theorem retainedLabelAt_parent_after_activation {m : BMap} [Finite m.Dart] {t h ℓ cutoff : ℕ}
    {a : List Bool} {bit : Bool} {d : m.Dart} {slot : ℕ}
    (hd : layerAlgorithm.next m (layerAlgorithm.explore m t) = some d)
    (hh : boundarySideHeight m d < h)
    (hs : RetainedSplitSlot layerAlgorithm cutoff a bit m (t + 1) slot) :
    retainedLabelAt ℓ cutoff h m a = 0 := by
  obtain ⟨n, hn⟩ := exists_firstSettled m (finite_hasFiniteApproximants m) h
  have htn : t + 1 ≤ n := by
    by_contra! h
    obtain ⟨b, hb, hdb⟩ := layerAlgorithm.mem_hole m _ d hd
    have V := valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m t)
    have H := layerSettled_mono_time (finite_hasFiniteApproximants m) (show n ≤ t by omega)
      hn.1 b hb d hdb
    rw [exploredHeight_eq (layerAlgorithm_exploredPath m t _ (V.right_side b hb d hdb))] at H
    exact (not_le_of_gt hh) (WithTop.coe_le_coe.mp H)
  obtain ⟨hl, he⟩ := retainedSlotAddress_spec hs.2
  have hb : ((retainedAddresses layerAlgorithm m cutoff (t + 1))[slot].1, some (a ++ [bit])) ∈
      retainedAddresses layerAlgorithm m cutoff (t + 1) := by
    rw [← he, Prod.mk.eta]
    exact List.getElem_mem hl
  have hn' : a ≠ a ++ [bit] := by
    intro he
    have H := congrArg List.length he
    simp only [List.length_append, List.length_singleton] at H
    omega
  exact retainedLabelAt_of_not_mem hn fun ⟨c, hc⟩ =>
    not_mem_retainedAddress_after_extension layerAlgorithm m cutoff htn (List.prefix_append ..) hn' hb c hc

end GrowthFragmentationMartingales.T68R
