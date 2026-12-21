/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.CutoffProjection
public import GrowthFragmentationMartingales.Proofs.T68R.RetainedLabels
public import GrowthFragmentationMartingales.Proofs.T68R.RetainedBranchReplay
public import GrowthFragmentationMartingales.Proofs.T68R.CutHeightReadout

/-!
Replay the entire retained frontier by skipping the full layer peels
in frozen branches. The relative order of active sides is preserved
by the layer rule. This allows volume tests to keep the discarded
holes frozen while using the original binary labels.
-/

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.T68P

open T68 T68R P63 T68W

private theorem candidates_filter_holes {D : Type*} (h : D → WithTop ℕ)
    (keep : List D → Bool) (l : List (List D)) (hdis : l.Pairwise List.Disjoint) :
    layerCandidates h (l.filter keep) =
      (layerCandidates h l).filter (fun d => decide (d ∈ (l.filter keep).flatten)) := by
  let f (d : D) : Bool := decide (d ∈ (l.filter keep).flatten)
  have he (c : List D) (hc : c ∈ l) (d : D) (hd : d ∈ c) : f d = keep c := by
    cases hk : keep c
    · apply decide_eq_false
      intro hm
      obtain ⟨b, hb, hdb⟩ := List.mem_flatten.mp hm
      obtain ⟨hb, hkeep⟩ := List.mem_filter.mp hb
      have hne : c ≠ b := fun he => by simp [← he, hk] at hkeep
      have H : l.Pairwise (fun a b => a = b ∨ List.Disjoint a b) := hdis.imp fun h => Or.inr h
      have H' : l.Pairwise (fun a b => b = a ∨ List.Disjoint b a) := hdis.imp fun h => Or.inr h.symm
      have hd' := List.Pairwise.forall_of_forall_of_flip
        (R := fun a b : List D => a = b ∨ List.Disjoint a b) (fun _ _ => Or.inl rfl) H H' hc hb
      exact (hd'.resolve_left hne) hd hdb
    · apply decide_eq_true
      exact List.mem_flatten.mpr ⟨c, List.mem_filter.mpr ⟨hc, hk⟩, hd⟩
  have H (F : List D → List D) (hF : ∀ c, F c ⊆ c) :
      (l.filter keep).flatMap F = (l.flatMap F).filter f := by
    rw [List.filter_flatMap]
    suffices ∀ L : List (List D), L ⊆ l →
        (L.filter keep).flatMap F = L.flatMap (fun c => (F c).filter f) from this l Subset.rfl
    intro L hsub
    induction L with
    | nil => rfl
    | cons c L ih =>
      have hc := hsub (List.mem_cons_self ..)
      have ht := ih (fun z hz => hsub (List.mem_cons_of_mem _ hz))
      cases hk : keep c
      · have hnil : (F c).filter f = [] := List.filter_eq_nil_iff.mpr fun d hd => by
          rw [he c hc d (hF c hd), hk]
          decide
        simp only [List.filter_cons, hk, Bool.false_eq_true, ite_false, List.flatMap_cons,
          hnil, List.nil_append, ht]
      · have hall : (F c).filter f = F c := List.filter_eq_self.mpr fun d hd => by
          rw [he c hc d (hF c hd), hk]
        simp only [List.filter_cons, hk, ite_true, List.flatMap_cons, hall, ht]
  change (l.filter keep).flatMap (boundaryRises h) ++ (l.filter keep).flatten =
    (l.flatMap (boundaryRises h) ++ l.flatten).filter f
  rw [List.filter_append, H _ (fun _ _ hd => boundaryRises_mem h hd)]
  exact congrArg (_ ++ ·) (by simpa only [List.flatMap_id] using H id (fun _ => Subset.rfl))

/-- If the retained holes of a cutoff frontier coincide with the
active holes of the full frontier, their next peels agree whenever
the full layer selects an active hole. -/
theorem cutoff_next_of_same_active_frontier {m : BMap} [Finite m.Dart] {K i j : ℕ}
    (l : List (List m.Dart)) (keep : List m.Dart → Bool)
    (hl : (layerAlgorithm.explore m i).holes.filter keep = l)
    (hC : ((cutoffLayerAlgorithm K).explore m j).holes.filter
      (fun c => decide (K < c.length / 2)) = l)
    {d : m.Dart} (hd : layerAlgorithm.next m (layerAlgorithm.explore m i) = some d)
    (hdmem : d ∈ l.flatten) :
    (cutoffLayerAlgorithm K).next m ((cutoffLayerAlgorithm K).explore m j) = some d := by
  let A := layerAlgorithm
  let C := cutoffLayerAlgorithm K
  let G := A.explore m i
  let E := C.explore m j
  let h (z : m.Dart) := exploredHeight G (m.edge z)
  let g (z : m.Dart) := exploredHeight E (m.edge z)
  have FG := frontier_of_reachable (perimeter_pos m) (explore_reachable A m i)
  have FE := frontier_of_reachable (perimeter_pos m) (explore_reachable C m j)
  have he (z : m.Dart) (hz : z ∈ l.flatten) : g z = h z := by
    obtain ⟨c, hc, hzc⟩ := List.mem_flatten.mp hz
    have hcG := (List.mem_filter.mp (hl.symm ▸ hc)).1
    have hcE := (List.mem_filter.mp (hC.symm ▸ hc)).1
    exact (exploredHeight_eq (cutoffLayerAlgorithm_exploredPath m K j _
      (FE.valid.right_side c hcE z hzc))).trans
      (exploredHeight_eq (layerAlgorithm_exploredPath m i _
        (FG.valid.right_side c hcG z hzc))).symm
  have hsame : layerCandidates g l = layerCandidates h l := by
    simpa using layerCandidates_map h g id l (fun z hz => he z hz)
  have hf : firstMin g (layerCandidates h l) = firstMin h (layerCandidates h l) := by
    simpa using firstMin_map h g id (layerCandidates h l)
      (fun z hz => he z ((mem_layerCandidates ..).mp hz))
  rw [cutoffLayerAlgorithm_next_eq_firstMin, hC]
  change firstMin g (layerCandidates g l) = _
  rw [hsame, hf, ← hl, candidates_filter_holes h keep _ FG.holes_disjoint]
  apply firstMin_filter_of_selected h _
  · rw [layerAlgorithm_next_eq_firstMin] at hd
    exact hd
  · exact decide_eq_true (hl.symm ▸ hdmem)

/-- The retained part of the ordered, labelled frontier. -/
@[expose] noncomputable def activeLabels (A : EdgePeelingAlgorithm) (m : BMap) (K n : ℕ) :
    List (List m.Dart × Option (List Bool)) :=
  (retainedAddresses A m K n).filter (fun z => z.2.isSome)

private theorem activeLabels_succ {A : EdgePeelingAlgorithm} {m : BMap} {K n : ℕ} {d : m.Dart}
    (hd : A.next m (A.explore m n) = some d) :
    activeLabels A m K (n + 1) = (activeLabels A m K n).flatMap fun z =>
      (retainedPeelUpdate A m K n d z).filter (fun z => z.2.isSome) := by
  have hl (l : List (List m.Dart × Option (List Bool))) :
      l.flatMap (fun z => (retainedPeelUpdate A m K n d z).filter (fun z => z.2.isSome)) =
        (l.filter (fun z => z.2.isSome)).flatMap
          (fun z => (retainedPeelUpdate A m K n d z).filter (fun z => z.2.isSome)) := by
    induction l with
    | nil => rfl
    | cons z l ih =>
      rcases z with ⟨c, u⟩
      cases u with
      | some a => simpa only [List.flatMap_cons, List.filter_cons, Option.isSome_some, ite_true]
          using congrArg (_ ++ ·) ih
      | none =>
        have he : (retainedPeelUpdate A m K n d (c, none)).filter (fun z => z.2.isSome) = [] := by
          apply List.filter_eq_nil_iff.mpr
          rintro ⟨b, o⟩ hb
          cases o with
          | none => simp
          | some a =>
            obtain ⟨_, h, _⟩ := prefix_of_retainedPeelUpdate hb rfl
            cases h
        simpa only [List.flatMap_cons, List.filter_cons, Option.isSome_none,
          Bool.false_eq_true, ite_false, he, List.nil_append] using ih
  rw [activeLabels, retainedAddresses, hd]
  change ((retainedAddresses A m K n).flatMap (retainedPeelUpdate A m K n d)).filter _ = _
  rw [List.filter_flatMap, hl]
  rfl

private theorem holes_nodup_of_frontier {m : BMap} {e : WithHoles m.toRootedMap} (F : Frontier e) :
    e.holes.Nodup := by
  refine List.Pairwise.imp_of_mem (fun {c b} hc _ hdis he => ?_) F.holes_disjoint
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ (F.valid.nonempty c hc)
  exact hdis hd (he ▸ hd)

private theorem activeLabels_map_fst {A : EdgePeelingAlgorithm} {m : BMap} {K n : ℕ}
    (F : Frontier (A.explore m n)) :
    (activeLabels A m K n).map Prod.fst = (A.explore m n).holes.filter
      (fun c => decide (∃ a, (c, some a) ∈ retainedAddresses A m K n)) := by
  let l := retainedAddresses A m K n
  have hn : (l.map Prod.fst).Nodup := retainedAddresses_map_fst A m K n ▸ holes_nodup_of_frontier F
  rw [← retainedAddresses_map_fst A m K n, List.filter_map]
  apply congrArg (List.map Prod.fst)
  apply List.filter_congr
  rintro ⟨c, o⟩ hmem
  cases o with
  | none =>
    symm
    apply decide_eq_false
    rintro ⟨a, ha⟩
    have he := List.inj_on_of_nodup_map hn hmem ha rfl
    have H : (none : Option (List Bool)) = some a := (Prod.mk.inj he).2
    cases H
  | some a =>
    symm
    exact decide_eq_true ⟨a, hmem⟩

private theorem labelCutoffDaughters_isSome_of_large {m : BMap} {K : ℕ} {a : List Bool}
    {l : List (List m.Dart)} {z : List m.Dart × Option (List Bool)}
    (h : z ∈ labelCutoffDaughters K (some a) l) (hL : K < z.1.length / 2) :
    z.2.isSome = true := by
  rcases l with _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩
  · simp [labelCutoffDaughters] at h
  · simp only [labelCutoffDaughters, List.map_cons, List.map_nil, List.mem_singleton] at h
    subst z
    simp only [ite_eq_left hL, Option.isSome_some]
  · by_cases hbc : K < b.length / 2 ∧ K < c.length / 2
    · simp [labelCutoffDaughters, hbc] at h
      rcases h with rfl | rfl <;> rfl
    · simp [labelCutoffDaughters, hbc, List.mem_cons] at h
      rcases h with rfl | rfl <;> simp only [ite_eq_left hL, Option.isSome_some]
  · change z ∈ (b :: c :: d :: l).map (fun c =>
      (c, if K < c.length / 2 then some a else none)) at h
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp h
    simp only [ite_eq_left hL, Option.isSome_some]

private theorem cutoff_active_of_large {m : BMap} [Finite m.Dart] (K n : ℕ)
    {z : List m.Dart × Option (List Bool)}
    (hz : z ∈ retainedAddresses (cutoffLayerAlgorithm K) m K n) (hL : K < z.1.length / 2) :
    z.2.isSome = true := by
  let C := cutoffLayerAlgorithm K
  change z ∈ retainedAddresses C m K n at hz
  induction n generalizing z with
  | zero =>
    have he := List.mem_singleton.mp hz
    subst z
    simp only [ite_eq_left hL, Option.isSome_some]
  | succ n ih =>
    cases hd : C.next m (C.explore m n) with
    | none =>
      apply ih hL
      simpa only [retainedAddresses, hd] using hz
    | some d =>
      simp only [retainedAddresses, hd, List.mem_flatMap] at hz
      obtain ⟨⟨b, u⟩, hb, hz⟩ := hz
      by_cases hdb : d ∈ b
      · have hb' : b ∈ (C.explore m n).holes := by
          rw [← retainedAddresses_map_fst C m K n]
          exact List.mem_map_of_mem hb
        have hu := ih (localDart_of_cutoffLayerAlgorithm K n hd hb' hdb).1 hb
        cases u with
        | none => cases hu
        | some a => exact labelCutoffDaughters_isSome_of_large (by rwa [ite_eq_left hdb] at hz) hL
      · rw [ite_eq_right hdb, List.mem_singleton] at hz
        subst z
        exact ih hL hb

private theorem cutoff_activeLabels_map_fst {m : BMap} [Finite m.Dart] (K n : ℕ) :
    (activeLabels (cutoffLayerAlgorithm K) m K n).map Prod.fst =
      ((cutoffLayerAlgorithm K).explore m n).holes.filter (fun c => decide (K < c.length / 2)) := by
  rw [← retainedAddresses_map_fst (cutoffLayerAlgorithm K) m K n, List.filter_map]
  apply congrArg (List.map Prod.fst)
  apply List.filter_congr
  intro z hz
  change z.2.isSome = decide (K < z.1.length / 2)
  by_cases h : K < z.1.length / 2
  · rw [cutoff_active_of_large K n hz h]
    exact (decide_eq_true h).symm
  · rw [decide_eq_false h]
    cases ho : z.2 with
    | none => rfl
    | some a =>
      have hz' : (z.1, some a) ∈ retainedAddresses (cutoffLayerAlgorithm K) m K n := by
        rw [← ho]
        exact hz
      exact (h (cutoff_lt_of_mem_retainedAddresses _ _ K n hz')).elim

/-- Number of peels of the full layer on cycles carrying retained
labels. It is the index of the same active cutoff frontier. -/
noncomputable def cutoffReplayTime (m : BMap) (K : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    match layerAlgorithm.next m (layerAlgorithm.explore m n) with
    | none => cutoffReplayTime m K n
    | some d => if ∃ z ∈ activeLabels layerAlgorithm m K n, d ∈ z.1 then
        cutoffReplayTime m K n + 1 else cutoffReplayTime m K n

theorem monotone_cutoffReplayTime (m : BMap) (K : ℕ) : Monotone (cutoffReplayTime m K) := by
  apply monotone_nat_of_le_succ
  intro v
  rw [cutoffReplayTime]
  split
  · exact le_rfl
  · split <;> omega

/-- The two explorations have the same ordered active labelled
frontier when the cutoff history skips the frozen branches. -/
theorem activeLabels_cutoffReplayTime (m : BMap) [Finite m.Dart] (K n : ℕ) :
    activeLabels layerAlgorithm m K n =
      activeLabels (cutoffLayerAlgorithm K) m K (cutoffReplayTime m K n) := by
  let A := layerAlgorithm
  let C := cutoffLayerAlgorithm K
  have hm := finite_hasFiniteApproximants m
  induction n with
  | zero => rfl
  | succ n ih =>
    let j := cutoffReplayTime m K n
    have FG := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
    cases hd : A.next m (A.explore m n) with
    | none =>
      change layerAlgorithm.next m (layerAlgorithm.explore m n) = none at hd
      simpa only [activeLabels, retainedAddresses, cutoffReplayTime, hd] using ih
    | some d =>
      by_cases h : ∃ z ∈ activeLabels A m K n, d ∈ z.1
      · let l := (activeLabels A m K n).map Prod.fst
        have hC : (C.explore m j).holes.filter (fun c => decide (K < c.length / 2)) = l :=
          (cutoff_activeLabels_map_fst K j).symm.trans (congrArg (List.map Prod.fst) ih.symm)
        have hG := (activeLabels_map_fst (K := K) FG).symm
        obtain ⟨z, hz, hdz⟩ := h
        have hnext := cutoff_next_of_same_active_frontier l _ hG hC hd
          (List.mem_flatten.mpr ⟨z.1, List.mem_map_of_mem hz, hdz⟩)
        have hreplay : cutoffReplayTime m K (n + 1) = j + 1 := by
          rw [cutoffReplayTime, hd]
          simp only [ite_eq_left (show ∃ z ∈ activeLabels layerAlgorithm m K n, d ∈ z.1
            from ⟨z, hz, hdz⟩), j]
        rw [hreplay, activeLabels_succ hd, activeLabels_succ hnext, ← ih]
        apply List.flatMap_congr
        intro v hv
        by_cases hdv : d ∈ v.1
        · have hvG : v.1 ∈ (A.explore m n).holes := by
            rw [← retainedAddresses_map_fst A m K n]
            exact List.mem_map_of_mem (List.mem_filter.mp hv).1
          have hvC : v.1 ∈ (C.explore m j).holes := by
            rw [← retainedAddresses_map_fst C m K j]
            exact List.mem_map_of_mem (List.mem_filter.mp (ih ▸ hv)).1
          simp only [retainedPeelUpdate, ite_eq_left hdv,
            peelHole_eq_of_common_cycle hm A C hvG hvC hdv]
          rfl
        · simp only [retainedPeelUpdate, ite_eq_right hdv]
      · have hreplay : cutoffReplayTime m K (n + 1) = j := by
          rw [cutoffReplayTime, hd]
          simp only [ite_eq_right (show ¬ ∃ z ∈ activeLabels layerAlgorithm m K n, d ∈ z.1 from h), j]
        rw [hreplay, activeLabels_succ hd, ← ih]
        refine (List.flatMap_congr (g := fun z => [z]) ?_).trans (List.flatMap_singleton' _)
        intro z hz
        have ha : z.2.isSome := (List.mem_filter.mp hz).2
        simp only [retainedPeelUpdate, ite_eq_right (fun hd => h ⟨z, hz, hd⟩),
          List.filter_cons, ha, ite_true, List.filter_nil]

/-- The selected retained dart is replayed at the corresponding cutoff
step, and the next cutoff time advances by one. -/
theorem cutoff_next_at_replay {m : BMap} [Finite m.Dart] {K i : ℕ} {d : m.Dart}
    (hd : layerAlgorithm.next m (layerAlgorithm.explore m i) = some d)
    (h : ∃ z ∈ activeLabels layerAlgorithm m K i, d ∈ z.1) :
    (cutoffLayerAlgorithm K).next m ((cutoffLayerAlgorithm K).explore m (cutoffReplayTime m K i)) =
      some d ∧ cutoffReplayTime m K (i + 1) = cutoffReplayTime m K i + 1 := by
  let l := (activeLabels layerAlgorithm m K i).map Prod.fst
  have H := activeLabels_cutoffReplayTime m K i
  have hC : ((cutoffLayerAlgorithm K).explore m (cutoffReplayTime m K i)).holes.filter
      (fun c => decide (K < c.length / 2)) = l :=
    (cutoff_activeLabels_map_fst K _).symm.trans (congrArg (List.map Prod.fst) H.symm)
  have FG := frontier_of_reachable (perimeter_pos m) (explore_reachable layerAlgorithm m i)
  have hG := (activeLabels_map_fst (K := K) FG).symm
  obtain ⟨z, hz, hdz⟩ := h
  exact ⟨cutoff_next_of_same_active_frontier l _ hG hC hd
    (List.mem_flatten.mpr ⟨z.1, List.mem_map_of_mem hz, hdz⟩),
    by simp only [cutoffReplayTime, hd, ite_eq_left (show ∃ z ∈ activeLabels layerAlgorithm m K i, d ∈ z.1 from ⟨z, hz, hdz⟩)]⟩

/-- Labels present on the full frontier have the same cycles on the
corresponding cutoff frontier. -/
theorem mem_retainedAddresses_cutoffReplayTime_iff {m : BMap} [Finite m.Dart]
    (K n : ℕ) {c : List m.Dart} {a : List Bool} :
    (c, some a) ∈ retainedAddresses (cutoffLayerAlgorithm K) m K (cutoffReplayTime m K n) ↔
      (c, some a) ∈ retainedAddresses layerAlgorithm m K n := by
  simpa only [activeLabels, List.mem_filter, Option.isSome_some, and_true] using
    Iff.of_eq (congrArg (fun L => (c, some a) ∈ L) (activeLabels_cutoffReplayTime m K n)).symm

theorem cutoffTime_crossing (m : BMap) (K n j : ℕ)
    (hj : j < cutoffReplayTime m K n) :
    ∃ i < n, cutoffReplayTime m K i = j ∧ ∃ d,
      layerAlgorithm.next m (layerAlgorithm.explore m i) = some d ∧
      ∃ z ∈ activeLabels layerAlgorithm m K i, d ∈ z.1 := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ hj).elim
  | succ n ih =>
    by_cases h : j < cutoffReplayTime m K n
    · obtain ⟨i, hi, he⟩ := ih h
      exact ⟨i, hi.trans (Nat.lt_succ_self n), he⟩
    · rw [cutoffReplayTime] at hj
      cases hd : layerAlgorithm.next m (layerAlgorithm.explore m n) with
      | none => exact (h (by simpa only [hd] using hj)).elim
      | some d =>
        by_cases he : ∃ z ∈ activeLabels layerAlgorithm m K n, d ∈ z.1
        · simp only [hd, ite_eq_left he] at hj
          exact ⟨n, Nat.lt_succ_self n, by omega, d, hd, he⟩
        · exact (h (by simpa only [hd, ite_eq_right he] using hj)).elim

/-- In the cutoff exploration only the holes still being explored
are required to reach the given layer. -/
@[expose] def ActiveLayerSettled (K r : ℕ) {m : BMap} (e : WithHoles m.toRootedMap) : Prop :=
  ∀ c ∈ e.holes, K < c.length / 2 → ∀ d ∈ c, (r : WithTop ℕ) ≤ exploredHeight e (m.edge d)

/-- First settled state of the exploration that freezes small holes. -/
@[expose] def FirstActiveSettled (m : BMap) (K r j : ℕ) : Prop :=
  ActiveLayerSettled K r ((cutoffLayerAlgorithm K).explore m j) ∧
    ∀ i < j, ¬ ActiveLayerSettled K r ((cutoffLayerAlgorithm K).explore m i)

/-- The first settled layer of the full map skips frozen peels to
the first settled layer among the active holes. -/
theorem firstActiveSettled_cutoffReplayTime {m : BMap} [Finite m.Dart] {r n : ℕ}
    (hn : FirstSettled m r n) (K : ℕ) :
    FirstActiveSettled m K r (cutoffReplayTime m K n) := by
  let A := layerAlgorithm
  let C := cutoffLayerAlgorithm K
  have H (i : ℕ) := activeLabels_cutoffReplayTime m K i
  have hcG (i : ℕ) (z : List m.Dart × Option (List Bool)) (hz : z ∈ activeLabels A m K i) :
      z.1 ∈ (A.explore m i).holes := by
    rw [← retainedAddresses_map_fst A m K i]
    exact List.mem_map_of_mem (List.mem_filter.mp hz).1
  have hcC (i : ℕ) (z : List m.Dart × Option (List Bool)) (hz : z ∈ activeLabels A m K i) :
      z.1 ∈ (C.explore m (cutoffReplayTime m K i)).holes ∧ K < z.1.length / 2 := by
    have hh : z.1 ∈ (activeLabels C m K (cutoffReplayTime m K i)).map Prod.fst :=
      List.mem_map_of_mem (H i ▸ hz)
    rw [cutoff_activeLabels_map_fst K _] at hh
    obtain ⟨hc, hs⟩ := List.mem_filter.mp hh
    exact ⟨hc, of_decide_eq_true hs⟩
  have hheight (i : ℕ) (c : List m.Dart) (hc : c ∈ (A.explore m i).holes)
      (hc' : c ∈ (C.explore m (cutoffReplayTime m K i)).holes) (d : m.Dart) (hd : d ∈ c) :
      exploredHeight (A.explore m i) (m.edge d) =
        exploredHeight (C.explore m (cutoffReplayTime m K i)) (m.edge d) := by
    have FG := frontier_of_reachable (perimeter_pos m) (explore_reachable A m i)
    have FC := frontier_of_reachable (perimeter_pos m) (explore_reachable C m (cutoffReplayTime m K i))
    exact (exploredHeight_eq (layerAlgorithm_exploredPath m i _
      (FG.valid.right_side c hc d hd))).trans
      (exploredHeight_eq (cutoffLayerAlgorithm_exploredPath m K _ _
        (FC.valid.right_side c hc' d hd))).symm
  refine ⟨?_, ?_⟩
  · intro c hc hlarge d hd
    have hc' : c ∈ (activeLabels C m K (cutoffReplayTime m K n)).map Prod.fst := by
      rw [cutoff_activeLabels_map_fst]
      exact List.mem_filter.mpr ⟨hc, decide_eq_true hlarge⟩
    rw [← H n] at hc'
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc'
    rw [← hheight n z.1 (hcG n z hz) hc d hd]
    exact hn.1 z.1 (hcG n z hz) d hd
  · intro j hj hsettled
    obtain ⟨i, hi, he, d, hd, z, hz, hdz⟩ := cutoffTime_crossing m K n j hj
    have hC := hcC i z hz
    have hlow : (r : WithTop ℕ) ≤ exploredHeight (A.explore m i) (m.edge d) := by
      rw [hheight i z.1 (hcG i z hz) hC.1 d hdz, he]
      exact hsettled z.1 (he ▸ hC.1) hC.2 d hdz
    apply hn.2 i hi
    exact fun c hc d' hd' => hlow.trans (layerAlgorithm_min hd c hc d' hd')

/-- The active settled condition is observable on a cutoff history. -/
theorem activeLayerSettled_iff_of_iso {m u : BMap} {K r : ℕ}
    {e : WithHoles m.toRootedMap} {s : WithHoles u.toRootedMap} {f : m.Dart → u.Dart}
    (he : EdgeReachable e) (hf : IsIso f e s) : ActiveLayerSettled K r e ↔ ActiveLayerSettled K r s := by
  have V := valid_of_edgeReachable (perimeter_pos m) he
  constructor
  · intro h c hc hs a ha
    rw [hf.holes] at hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
    rw [exploredHeight_across hf V (V.right_side b hb d hd)]
    exact h b hb (by simpa only [List.length_map] using hs) d hd
  · intro h c hc hs a ha
    have H := h (c.map (across f))
      (hf.holes.symm ▸ List.mem_map_of_mem hc) (by rwa [List.length_map])
      (across f a) (List.mem_map_of_mem ha)
    rwa [exploredHeight_across hf V (V.right_side c hc a ha)] at H

theorem firstActiveSettled_unique {m : BMap} {K r i j : ℕ}
    (hi : FirstActiveSettled m K r i) (hj : FirstActiveSettled m K r j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (hj.2 i h hi.1).elim
  · exact h
  · exact (hi.2 j h hj.1).elim

private theorem labelValue_eq_of_mem {m : BMap} {r n ℓ K : ℕ} (hn : FirstSettled m r n)
    {a : List Bool} {c : List m.Dart}
    (hc : (c, some a) ∈ retainedAddresses layerAlgorithm m K n) :
    retainedLabelAt ℓ K r m a = (c.length : ℝ) / 2 / ℓ := by
  let l := retainedAddresses layerAlgorithm m K n
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hc
  have he : ∃ j : Fin l.length, l[j.val].2 = some a := ⟨i, congrArg Prod.snd hi⟩
  have hj : he.choose = i :=
    retainedAddresses_index_unique layerAlgorithm m K n _ _ a he.choose_spec (congrArg Prod.snd hi)
  rw [retainedLabelAt_of_firstSettled hn, dite_eq_left he]
  change ((l[he.choose.val].1.length : ℝ) / 2 / ℓ) = _
  simp only [hj, List.get_eq_getElem] at hi ⊢
  rw [hi]

private theorem labelValue_eq_zero_of_notMem {m : BMap} {r n ℓ K : ℕ} (hn : FirstSettled m r n)
    {a : List Bool} (hc : ¬ ∃ c, (c, some a) ∈ retainedAddresses layerAlgorithm m K n) :
    retainedLabelAt ℓ K r m a = 0 := by
  rw [retainedLabelAt_of_firstSettled hn, dite_eq_right]
  rintro ⟨j, hj⟩
  apply hc
  let z := (retainedAddresses layerAlgorithm m K n)[j.val]
  have hz : z ∈ retainedAddresses layerAlgorithm m K n := List.getElem_mem j.isLt
  refine ⟨z.1, ?_⟩
  rw [← hj]
  exact hz

/-- A cutoff history settled at the observation height determines
the original full-layer binary readout there. Frozen holes may
retain arbitrary fillings in this common observation history. -/
theorem retainedLabelAt_eq_of_cutoff_history_same
    {m u : BMap} [Finite m.Dart] [Finite u.Dart] {K M r : ℕ}
    (hm : ActiveLayerSettled K r ((cutoffLayerAlgorithm K).explore m M))
    (h : ((cutoffLayerAlgorithm K).explore m M).Same ((cutoffLayerAlgorithm K).explore u M))
    (ℓ : ℕ) (a : List Bool) :
    retainedLabelAt ℓ K r m a = retainedLabelAt ℓ K r u a := by
  let A := layerAlgorithm
  let C := cutoffLayerAlgorithm K
  obtain ⟨n, hn⟩ := exists_firstSettled m (finite_hasFiniteApproximants m) r
  obtain ⟨n', hn'⟩ := exists_firstSettled u (finite_hasFiniteApproximants u) r
  let j := cutoffReplayTime m K n
  have hj : FirstActiveSettled m K r j := firstActiveSettled_cutoffReplayTime hn K
  have hjM : j ≤ M := by
    by_contra! hlt
    exact hj.2 M hlt hm
  obtain ⟨f, hf⟩ := h
  have hsettled (i : ℕ) (hi : i ≤ j) :
      ActiveLayerSettled K r (C.explore m i) ↔ ActiveLayerSettled K r (C.explore u i) :=
    activeLayerSettled_iff_of_iso (explore_reachable C m i)
      (finite_history_prefix_iso C (hi.trans hjM) hf)
  have hj' : FirstActiveSettled u K r j :=
    ⟨(hsettled j le_rfl).mp hj.1, fun i hi hu => hj.2 i hi ((hsettled i hi.le).mpr hu)⟩
  have he : cutoffReplayTime u K n' = j :=
    firstActiveSettled_unique (firstActiveSettled_cutoffReplayTime hn' K) hj'
  have h₀ (c : List m.Dart) :
      (c, some a) ∈ retainedAddresses A m K n ↔ (c, some a) ∈ retainedAddresses C m K j := by
    simpa only [activeLabels, List.mem_filter, Option.isSome_some, and_true] using
      Iff.of_eq (congrArg (fun L => (c, some a) ∈ L) (activeLabels_cutoffReplayTime m K n))
  have h₁ (c : List u.Dart) :
      (c, some a) ∈ retainedAddresses A u K n' ↔ (c, some a) ∈ retainedAddresses C u K j := by
    have H := activeLabels_cutoffReplayTime u K n'
    rw [he] at H
    simpa only [activeLabels, List.mem_filter, Option.isSome_some, and_true] using
      Iff.of_eq (congrArg (fun L => (c, some a) ∈ L) H)
  have hmap := retainedAddresses_map_of_history_iso C K hf j hjM
  by_cases hm' : ∃ c, (c, some a) ∈ retainedAddresses A m K n
  · obtain ⟨c, hc⟩ := hm'
    have hcu := (h₁ (c.map (across f))).mpr (hmap.symm ▸ List.mem_map_of_mem ((h₀ c).mp hc))
    rw [labelValue_eq_of_mem hn hc, labelValue_eq_of_mem hn' hcu, List.length_map]
  · have hu' : ¬ ∃ c, (c, some a) ∈ retainedAddresses A u K n' := by
      rintro ⟨c, hc⟩
      have H := (h₁ c).mp hc
      rw [hmap] at H
      obtain ⟨⟨b, s⟩, hb, hs⟩ := List.mem_map.mp H
      have he : s = some a := (Prod.mk.inj hs).2
      subst s
      exact hm' ⟨b, (h₀ b).mpr hb⟩
    rw [labelValue_eq_zero_of_notMem hn hm', labelValue_eq_zero_of_notMem hn' hu']

/-- The halted cutoff history determines the original full-layer
binary readout at every height. -/
theorem retainedLabelAt_eq_of_cutoff_halt_same
    {m u : BMap} [Finite m.Dart] [Finite u.Dart] {K M : ℕ}
    (hm : FirstHalt (cutoffLayerAlgorithm K) m M)
    (h : ((cutoffLayerAlgorithm K).explore m M).Same ((cutoffLayerAlgorithm K).explore u M))
    (ℓ r : ℕ) (a : List Bool) :
    retainedLabelAt ℓ K r m a = retainedLabelAt ℓ K r u a :=
  retainedLabelAt_eq_of_cutoff_history_same
    (fun c hc hs => (hs.not_ge ((cutoffLayerAlgorithm_none_iff
      (explore_reachable (cutoffLayerAlgorithm K) m M) K).mp hm.1 c hc)).elim)
    h ℓ a

/-- At an active-settled cutoff history, the future readout of a
uniform retained slot is the intrinsic readout of its filling.
The discarded slots remain unfilled on this history. -/
theorem retainedHeightReadout_eq_filling_of_firstActiveSettled
    {m u : BMap} [Finite m.Dart] {K r j ℓ : ℕ}
    (hj : FirstActiveSettled m K r j) {c : List m.Dart} {a : List Bool}
    (ha : (c, some a) ∈ retainedAddresses (cutoffLayerAlgorithm K) m K j)
    (hh : ∀ d ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge d)) = r)
    (hu : IsFilling c u.toRootedMap) :
    (fun h v => retainedLabelAt ℓ K (r + h) m (a ++ v)) =
      (fun h v => retainedLabelAt ℓ K h u v) := by
  let A := layerAlgorithm
  let C := cutoffLayerAlgorithm K
  have hm := finite_hasFiniteApproximants m
  obtain ⟨n, hn⟩ := exists_firstSettled m hm r
  have he := firstActiveSettled_unique (firstActiveSettled_cutoffReplayTime hn K) hj
  have ha' : (c, some a) ∈ activeLabels C m K j :=
    List.mem_filter.mpr ⟨ha, rfl⟩
  rw [← he, ← activeLabels_cutoffReplayTime m K n] at ha'
  have hlabel : (c, some a) ∈ retainedAddresses A m K n := (List.mem_filter.mp ha').1
  have hc : c ∈ (A.explore m n).holes := by
    rw [← retainedAddresses_map_fst A m K n]
    exact List.mem_map_of_mem hlabel
  let H := explore_cutGeometry A n (same_refl (A.explore m n)) hm
  let : Finite (H.filling hc).Dart := Finite.of_injective _ (H.incl_injective hc)
  have hnC := (frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)).valid.nonempty c hc
  have hiso := filling_unique hnC (H.isFilling hc) hu
  rw [retainedHeightReadout_eq_cut H hc hlabel hh hn.2]
  funext h v
  exact retainedHeightReadout_eq_of_finiteIso hiso _ _ _ _

end GrowthFragmentationMartingales.T68P
