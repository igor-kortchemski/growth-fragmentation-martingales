/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.AncestryHistory
public import GrowthFragmentationMartingales.Proofs.T68R.PopulationLimit

public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68R

open T68

/-- At a split with two retained daughters, the larger daughter gets
the bit `false`; frontier order resolves ties. With just one retained
daughter the address continues. A frozen branch has no address. -/
@[expose] noncomputable def labelCutoffDaughters {m : BMap} (cutoff : ℕ)
    (u : Option (List Bool)) : List (List m.Dart) → List (List m.Dart × Option (List Bool))
  | [b, c] =>
    if cutoff < b.length / 2 ∧ cutoff < c.length / 2 then
      let first := decide (b.length < c.length)
      [(b, u.map (· ++ [first])), (c, u.map (· ++ [!first]))]
    else [(b, if cutoff < b.length / 2 then u else none),
          (c, if cutoff < c.length / 2 then u else none)]
  | l => l.map fun b => (b, if cutoff < b.length / 2 then u else none)

private theorem labelCutoffDaughters_forget {m : BMap} (cutoff : ℕ)
    (u : Option (List Bool)) (l : List (List m.Dart)) :
    (labelCutoffDaughters cutoff u l).map (fun a => (a.1, a.2.isNone)) =
      l.map fun b => (b, u.isNone || decide (b.length / 2 ≤ cutoff)) := by
  cases l with
  | nil => rfl
  | cons a l =>
    cases l with
    | nil =>
      by_cases h : cutoff < a.length / 2
      · simp [labelCutoffDaughters, h, not_le_of_gt h]
      · simp [labelCutoffDaughters, h, le_of_not_gt h]
    | cons b l =>
      cases l with
      | nil =>
        by_cases ha : cutoff < a.length / 2 <;> by_cases hb : cutoff < b.length / 2 <;>
          simp [labelCutoffDaughters, ha, hb, not_le_of_gt, le_of_not_gt]
      | cons c l =>
        simp only [labelCutoffDaughters, List.map_map]
        apply congrArg ((a :: b :: c :: l).map)
        funext d
        by_cases hd : cutoff < d.length / 2
        · simp [hd, not_le_of_gt hd]
        · simp [hd, le_of_not_gt hd]

/-- At each step of the actual exploration, label the retained cycles
without changing the ordered holes of the frontier. -/
@[expose] noncomputable def retainedAddresses (A : EdgePeelingAlgorithm) (m : BMap) (cutoff : ℕ) :
    ℕ → List (List m.Dart × Option (List Bool))
  | 0 => [(m.boundary, if cutoff < m.boundary.length / 2 then some [] else none)]
  | n + 1 =>
    let e := A.explore m n
    match A.next m e with
    | none => retainedAddresses A m cutoff n
    | some d => (retainedAddresses A m cutoff n).flatMap fun (c, u) =>
        if d ∈ c then labelCutoffDaughters cutoff u (peelHole e.faces d (after d c))
        else [(c, u)]

/-- Forgetting addresses and marking their absence gives exactly the
inherited discard tags. -/
theorem retainedAddresses_forget (A : EdgePeelingAlgorithm) (m : BMap) (cutoff n : ℕ) :
    (retainedAddresses A m cutoff n).map (fun a => (a.1, a.2.isNone)) =
      frozenAncestry A m cutoff n := by
  induction n with
  | zero =>
    by_cases h : cutoff < m.boundary.length / 2
    · simp [retainedAddresses, frozenAncestry_zero, h, not_le_of_gt h]
    · simp [retainedAddresses, frozenAncestry_zero, h, le_of_not_gt h]
  | succ n ih =>
    cases hd : A.next m (A.explore m n) with
    | none => simpa only [retainedAddresses, frozenAncestry_succ, hd] using ih
    | some d =>
      simp only [retainedAddresses, frozenAncestry_succ, hd, ← ih, List.map_flatMap, List.flatMap_map]
      apply congrArg ((retainedAddresses A m cutoff n).flatMap)
      funext a
      rcases a with ⟨c, u⟩
      by_cases h : d ∈ c
      · simp only [ite_eq_left h, labelCutoffDaughters_forget]
      · simp only [ite_eq_right h, List.map_cons, List.map_nil]

theorem retainedAddresses_map_fst (A : EdgePeelingAlgorithm) (m : BMap) (cutoff n : ℕ) :
    (retainedAddresses A m cutoff n).map Prod.fst = (A.explore m n).holes := by
  have H := congrArg (List.map Prod.fst) (retainedAddresses_forget A m cutoff n)
  simpa only [List.map_map, Function.comp_def, frozenAncestry_map_fst] using H

/-- Every cycle with a retained address has half-perimeter strictly
above the integer cutoff, including at the first frontier. -/
theorem cutoff_lt_of_mem_retainedAddresses (A : EdgePeelingAlgorithm) (m : BMap) (cutoff n : ℕ)
    {c : List m.Dart} {a : List Bool} (h : (c, some a) ∈ retainedAddresses A m cutoff n) :
    cutoff < c.length / 2 := by
  induction n generalizing c a with
  | zero =>
    simp only [retainedAddresses, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · assumption
    · contradiction
  | succ n ih =>
    cases hd : A.next m (A.explore m n) with
    | none => exact ih (by simpa only [retainedAddresses, hd] using h)
    | some d =>
      simp only [retainedAddresses, hd, List.mem_flatMap] at h
      obtain ⟨⟨b, u⟩, hb, hchild⟩ := h
      by_cases hdb : d ∈ b
      · rw [ite_eq_left hdb] at hchild
        let l := peelHole (A.explore m n).faces d (after d b)
        have hl : (c, false) ∈ (labelCutoffDaughters cutoff u l).map (fun a => (a.1, a.2.isNone)) :=
          List.mem_map.mpr ⟨_, hchild, rfl⟩
        rw [labelCutoffDaughters_forget] at hl
        obtain ⟨e, _, he⟩ := List.mem_map.mp hl
        obtain ⟨rfl, he⟩ := Prod.mk.inj he
        by_contra hn
        simp [Nat.le_of_not_gt hn] at he
      · rw [ite_eq_right hdb, List.mem_singleton] at hchild
        rw [← hchild] at hb
        exact ih hb

/-- At an actual split of a retained cycle, bit `false` follows the
locally largest watch and bit `true` enters the other filling. -/
theorem retainedAddresses_split_children {A : EdgePeelingAlgorithm} {m : BMap}
    {cutoff n : ℕ} {a b c : List m.Dart} {d : m.Dart} {u : List Bool}
    (hd : A.next m (A.explore m n) = some d) (hda : d ∈ a)
    (ha : (a, some u) ∈ retainedAddresses A m cutoff n)
    (hs : peelHole (A.explore m n).faces d (after d a) = [b, c])
    (hb : cutoff < b.length / 2) (hc : cutoff < c.length / 2) :
    ∃ major minor : List m.Dart, EdgePeelingAlgorithm.pickLargest [b, c] = some major ∧
      (major, some (u ++ [false])) ∈ retainedAddresses A m cutoff (n + 1) ∧
      (minor, some (u ++ [true])) ∈ retainedAddresses A m cutoff (n + 1) ∧
      ((major = b ∧ minor = c) ∨ (major = c ∧ minor = b)) := by
  have H (v : List m.Dart × Option (List Bool))
      (hv : v ∈ labelCutoffDaughters cutoff (some u) [b, c]) :
      v ∈ retainedAddresses A m cutoff (n + 1) := by
    rw [retainedAddresses, hd, List.mem_flatMap]
    exact ⟨(a, some u), ha, by simpa only [hda, ite_true, hs] using hv⟩
  by_cases h : b.length < c.length
  · have h' : ¬ c.length ≤ b.length := not_le_of_gt h
    refine ⟨c, b, by simp [EdgePeelingAlgorithm.pickLargest, h', Nat.le_of_lt h], ?_, ?_, Or.inr ⟨rfl, rfl⟩⟩
    · exact H _ (by simp [labelCutoffDaughters, hb, hc, h])
    · exact H _ (by simp [labelCutoffDaughters, hb, hc, h])
  · have h' : c.length ≤ b.length := Nat.le_of_not_gt h
    refine ⟨b, c, by simp [EdgePeelingAlgorithm.pickLargest, h'], ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
    · exact H _ (by simp [labelCutoffDaughters, hb, hc, h])
    · exact H _ (by simp [labelCutoffDaughters, hb, hc, h])

private theorem labelCutoffDaughters_map {m u : BMap} (g : m.Dart → u.Dart)
    (cutoff : ℕ) (b : Option (List Bool)) (l : List (List m.Dart)) :
    labelCutoffDaughters cutoff b (l.map (List.map g)) =
      (labelCutoffDaughters cutoff b l).map (fun c => (c.1.map g, c.2)) := by
  cases l with
  | nil => rfl
  | cons c l =>
    cases l with
    | nil => simp [labelCutoffDaughters]
    | cons d l =>
      cases l with
      | nil =>
        by_cases h : cutoff < c.length / 2 ∧ cutoff < d.length / 2 <;>
          simp [labelCutoffDaughters, h]
      | cons e l => simp [labelCutoffDaughters, List.map_map, Function.comp_def]

/-- A finite history records the retained addresses, including their
assignment through successive ordered daughter lists. -/
theorem retainedAddresses_map_of_history_iso {m u : BMap} [Finite m.Dart]
    (A : EdgePeelingAlgorithm) (cutoff : ℕ) {n : ℕ} {f : m.Dart → u.Dart}
    (hf : IsIso f (A.explore m n) (A.explore u n)) :
    ∀ j ≤ n, retainedAddresses A u cutoff j =
      (retainedAddresses A m cutoff j).map (fun c => (c.1.map (across f), c.2)) := by
  let g := across f
  intro j hj
  induction j with
  | zero =>
    have H := (finite_history_prefix_iso A (Nat.zero_le n) hf).holes
    have H' : u.boundary = m.boundary.map g := by
      simpa only [EdgePeelingAlgorithm.explore, WithHoles.start, List.map_cons, List.map_nil,
        List.cons.injEq, and_true] using H
    simp only [retainedAddresses, List.map_cons, List.map_nil, H', List.length_map, g]
  | succ j ih =>
    have hj' : j ≤ n := (Nat.le_succ j).trans hj
    have hprefix := finite_history_prefix_iso A hj' hf
    let e := A.explore m j
    let F := valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m j)
    have hnext := A.next_eq m u _ _ f (explore_reachable A m j) (explore_reachable A u j) hprefix
    cases hd : A.next m (A.explore m j) with
    | none => simp only [retainedAddresses, hd, hnext, Option.map_none, ih hj']
    | some d =>
      have hnext' : A.next u (A.explore u j) = some (g d) := by
        simpa only [hd, Option.map_some] using hnext
      obtain ⟨parent, hparent, hdparent⟩ := A.mem_hole m e d hd
      simp only [retainedAddresses, hd, hnext', ih hj', List.flatMap_map, List.map_flatMap]
      apply List.flatMap_congr
      rintro ⟨c, label⟩ hc
      have hcm : c ∈ e.holes := by
        rw [← retainedAddresses_map_fst A m cutoff j]
        exact List.mem_map_of_mem hc
      have hmem : g d ∈ c.map g ↔ d ∈ c := by
        constructor
        · intro H
          obtain ⟨a, ha, heq⟩ := List.mem_map.mp H
          have H' : a = d := m.edge.injective (hprefix.bijOn.injOn
            (F.right_side c hcm a ha) (F.right_side parent hparent d hdparent) (u.edge.injective heq))
          exact H' ▸ ha
        · exact List.mem_map_of_mem
      by_cases hdc : d ∈ c
      · rw [ite_eq_left hdc, ite_eq_left (hmem.mpr hdc),
          P66.peelHole_map_of_history_iso A hj hf hcm hdc hd]
        exact labelCutoffDaughters_map g cutoff label _
      · have hb : g d ∉ c.map (across f) := hmem.not.mpr hdc
        simp only [ite_eq_right hdc, ite_eq_right hb, List.map_cons, List.map_nil]

@[expose] def IncomparableAddresses (u v : Option (List Bool)) : Prop :=
  ∀ a b, u = some a → v = some b → ¬ a <+: b ∧ ¬ b <+: a

theorem prefix_of_mem_labelCutoffDaughters {m : BMap} {cutoff : ℕ}
    {u : Option (List Bool)} {l : List (List m.Dart)} {c : List m.Dart} {v : List Bool}
    (h : (c, some v) ∈ labelCutoffDaughters cutoff u l) :
    ∃ w, u = some w ∧ w <+: v := by
  cases l with
  | nil => simp [labelCutoffDaughters] at h
  | cons a l =>
    cases l with
    | nil =>
      by_cases ha : cutoff < a.length / 2
      · simp [labelCutoffDaughters, ha] at h
        exact ⟨v, h.2.symm, List.prefix_refl _⟩
      · simp [labelCutoffDaughters, ha] at h
    | cons b l =>
      cases l with
      | nil =>
        by_cases hab : cutoff < a.length / 2 ∧ cutoff < b.length / 2
        · cases u with
          | none => simp [labelCutoffDaughters, hab] at h
          | some w =>
            simp [labelCutoffDaughters, hab] at h
            rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨w, rfl, List.prefix_append _ _⟩
        · simp only [labelCutoffDaughters, ite_eq_right hab, List.mem_cons,
            List.mem_nil_iff, or_false, Prod.mk.injEq] at h
          rcases h with ⟨_, h⟩ | ⟨_, h⟩
          all_goals
            split at h
            · exact ⟨v, h.symm, List.prefix_refl _⟩
            · contradiction
      | cons b₀ l =>
        simp only [labelCutoffDaughters, List.mem_map, Prod.mk.injEq] at h
        obtain ⟨a, _, _, h⟩ := h
        split at h
        · exact ⟨v, h, List.prefix_refl _⟩
        · contradiction

private theorem labelCutoffDaughters_incomparable {m : BMap} (cutoff : ℕ)
    (u : Option (List Bool)) (l : List (List m.Dart)) (hl : l.length ≤ 2) :
    (labelCutoffDaughters cutoff u l).Pairwise (fun a b => IncomparableAddresses a.2 b.2) := by
  cases l with
  | nil => simp [labelCutoffDaughters]
  | cons a l =>
    cases l with
    | nil => simp [labelCutoffDaughters]
    | cons b l =>
      cases l with
      | nil =>
        by_cases hab : cutoff < a.length / 2 ∧ cutoff < b.length / 2
        · by_cases h : a.length < b.length <;>
            cases u <;> simp [labelCutoffDaughters, hab, h, IncomparableAddresses]
        · by_cases ha : cutoff < a.length / 2
          · have hb : ¬ cutoff < b.length / 2 := fun hb => hab ⟨ha, hb⟩
            simp [labelCutoffDaughters, ha, hb, IncomparableAddresses]
          · simp [labelCutoffDaughters, ha, IncomparableAddresses]
      | cons c l => simp at hl

theorem peelHole_length_le_two {m : BMap} (faces : Set m.Face) (d : m.Dart) (l : List m.Dart) :
    (peelHole faces d l).length ≤ 2 := by
  unfold peelHole
  split
  · exact (List.length_filter_le ..).trans_eq rfl
  · simp

theorem retainedAddresses_incomparable (A : EdgePeelingAlgorithm) (m : BMap)
    (cutoff n : ℕ) :
    (retainedAddresses A m cutoff n).Pairwise (fun a b => IncomparableAddresses a.2 b.2) := by
  induction n with
  | zero => simp [retainedAddresses]
  | succ n ih =>
    cases hd : A.next m (A.explore m n) with
    | none => simpa only [retainedAddresses, hd] using ih
    | some d =>
      simp only [retainedAddresses, hd, List.pairwise_flatMap]
      refine ⟨?_, ih.imp ?_⟩
      · rintro ⟨c, u⟩ _
        by_cases h : d ∈ c
        · simp only [ite_eq_left h]
          exact labelCutoffDaughters_incomparable _ _ _ (peelHole_length_le_two ..)
        · simp [h]
      · rintro ⟨c, u⟩ ⟨b, v⟩ H x hx y hy sx sy hsx hsy
        have H' {a : List m.Dart} {o : Option (List Bool)} {z : List m.Dart × Option (List Bool)}
            {s : List Bool}
            (hz : z ∈ if d ∈ a then labelCutoffDaughters cutoff o
              (peelHole (A.explore m n).faces d (after d a)) else [(a, o)])
            (hs : z.2 = some s) : ∃ p, o = some p ∧ p <+: s := by
          by_cases h : d ∈ a
          · rcases z with ⟨z, oz⟩
            change oz = some s at hs
            simpa only [ite_eq_left h, hs] using
              (prefix_of_mem_labelCutoffDaughters (by
                simpa only [ite_eq_left h, hs] using hz :
                  (z, some s) ∈ labelCutoffDaughters cutoff o
                    (peelHole (A.explore m n).faces d (after d a))))
          · rw [ite_eq_right h, List.mem_singleton] at hz
            subst z
            exact ⟨s, hs, List.prefix_refl _⟩
        obtain ⟨a, ha, hap⟩ := H' hx hsx
        obtain ⟨b, hb, hbp⟩ := H' hy hsy
        have H₀ := H a b ha hb
        exact ⟨fun h => by
            rcases List.prefix_or_prefix_of_prefix (hap.trans h) hbp with h' | h'
            · exact H₀.1 h'
            · exact H₀.2 h',
          fun h => by
            rcases List.prefix_or_prefix_of_prefix (hbp.trans h) hap with h' | h'
            · exact H₀.2 h'
            · exact H₀.1 h'⟩

/-- Two live slots with the same address are the same frontier slot. -/
theorem retainedAddresses_index_unique (A : EdgePeelingAlgorithm) (m : BMap) (cutoff n : ℕ) :
    let H := retainedAddresses A m cutoff n
    ∀ (i j : Fin H.length) (u : List Bool), H[i.val].2 = some u → H[j.val].2 = some u → i = j := by
  intro H i j u hi hj
  apply Fin.ext
  have H' := List.pairwise_iff_getElem.mp (retainedAddresses_incomparable A m cutoff n)
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact ((H' _ _ i.isLt j.isLt h u u hi hj).1 (List.prefix_refl _)).elim
  · exact h
  · exact ((H' _ _ j.isLt i.isLt h u u hj hi).1 (List.prefix_refl _)).elim

/-- Zero extension from occupied addresses preserves the ranked
population, including multiplicities of equal positive sizes. -/
theorem rankFamily_eq_of_injective_zero_extension {I J : Type*} (p : ℝ)
    (e : I → J) (he : Function.Injective e) (x : J → ℝ)
    (hx : ∀ j ∉ range e, x j ≤ 0) :
    rankFamily p x = rankFamily p (fun i => x (e i)) := by
  have hcount (a : ℝ) (ha : 0 < a) :
      {j | a < x j}.encard = {i | a < x (e i)}.encard := by
    have himg : e '' {i | a < x (e i)} = {j | a < x j} := by
      ext j
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hj
        have hj' : j ∈ range e := by
          by_contra hn
          exact (ha.trans hj).not_ge (hx j hn)
        obtain ⟨i, rfl⟩ := hj'
        exact ⟨i, hj, rfl⟩
    rw [← himg, he.encard_image]
  unfold rankFamily
  have hp : (fun y : EllDec p =>
      ∀ a : ℝ, 0 < a → {i | a < y i}.encard = {j | a < x j}.encard) =
      fun y => ∀ a : ℝ, 0 < a → {i | a < y i}.encard = {j | a < x (e j)}.encard := by
    funext y
    exact propext ⟨fun h a ha => (h a ha).trans (hcount a ha),
      fun h a ha => (h a ha).trans (hcount a ha).symm⟩
  rw [hp]

/-- A peel with two daughters strictly above the integer cutoff. -/
@[expose] def LargeSplitAt (A : EdgePeelingAlgorithm) (m : BMap) (cutoff n : ℕ) : Prop :=
  ∃ (d : m.Dart) (c b₀ b₁ : List m.Dart), A.next m (A.explore m n) = some d ∧
    c ∈ (A.explore m n).holes ∧ d ∈ c ∧
    peelHole (A.explore m n).faces d (after d c) = [b₀, b₁] ∧
    cutoff < b₀.length / 2 ∧ cutoff < b₁.length / 2

/-- A retained address grows only at a peel with two retained
daughters, so its depth is bounded by the count of such peels. -/
theorem retainedAddresses_depth_le_split_count (A : EdgePeelingAlgorithm) (m : BMap) (cutoff n : ℕ) :
    ∀ c u, (c, some u) ∈ retainedAddresses A m cutoff n →
      u.length ≤ ((Finset.range n).filter (LargeSplitAt A m cutoff)).card := by
  let S := LargeSplitAt A m cutoff
  induction n with
  | zero =>
    intro c u h
    by_cases hcut : cutoff < m.boundary.length / 2
    · simp [retainedAddresses, hcut] at h
      simp [h.2]
    · simp [retainedAddresses, hcut] at h
  | succ n ih =>
    have hcard : ((Finset.range (n + 1)).filter S).card =
        ite (S n) (((Finset.range n).filter S).card + 1) (((Finset.range n).filter S).card) := by
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases h : S n
      · simp [h, show n ∉ (Finset.range n).filter S by simp]
      · simp [h]
    have hle : ((Finset.range n).filter S).card ≤ ((Finset.range (n + 1)).filter S).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (Nat.le_succ n)))
    intro c u hc
    cases hd : A.next m (A.explore m n) with
    | none =>
      simp only [retainedAddresses, hd] at hc
      exact (ih c u hc).trans hle
    | some d =>
      simp only [retainedAddresses, hd] at hc
      obtain ⟨⟨b, v⟩, hb, hchild⟩ := List.mem_flatMap.mp hc
      by_cases hdb : d ∈ b
      · rw [ite_eq_left hdb] at hchild
        let l := peelHole (A.explore m n).faces d (after d b)
        change (c, some u) ∈ labelCutoffDaughters cutoff v l at hchild
        have hmem : b ∈ (A.explore m n).holes := by
          rw [← retainedAddresses_map_fst A m cutoff n]
          exact List.mem_map_of_mem hb
        have hl : l.length ≤ 2 := peelHole_length_le_two ..
        cases hl' : l with
        | nil =>
          rw [hl'] at hchild
          simp [labelCutoffDaughters] at hchild
        | cons b₀ rest =>
          cases rest with
          | nil =>
            rw [hl'] at hchild
            have hv : v = some u := by
              by_cases hcut : cutoff < b₀.length / 2
              · exact (by simpa [labelCutoffDaughters, hcut] using hchild :
                  c = b₀ ∧ some u = v).2.symm
              · simp [labelCutoffDaughters, hcut] at hchild
            exact (ih b u (hv ▸ hb)).trans hle
          | cons b₁ rest =>
            cases rest with
            | nil =>
              rw [hl'] at hchild
              by_cases hc' : cutoff < b₀.length / 2 ∧ cutoff < b₁.length / 2
              · cases v with
                | none => simp [labelCutoffDaughters, hc'] at hchild
                | some p =>
                  have hs : S n := ⟨d, b, b₀, b₁, hd, hmem, hdb, hl', hc'.1, hc'.2⟩
                  have hi := ih b p hb
                  simp [labelCutoffDaughters, hc'] at hchild
                  change u.length ≤ ((Finset.range (n + 1)).filter S).card
                  rw [hcard, ite_eq_left hs]
                  rcases hchild with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simpa using Nat.succ_le_succ hi
              · have hv : v = some u := by
                  simp only [labelCutoffDaughters, ite_eq_right hc', List.mem_cons,
                    List.mem_nil_iff, or_false, Prod.mk.injEq] at hchild
                  rcases hchild with ⟨_, h⟩ | ⟨_, h⟩
                  all_goals
                    split at h
                    · exact h.symm
                    · contradiction
                exact (ih b u (hv ▸ hb)).trans hle
            | cons b₂ rest => simp [hl'] at hl
      · rw [ite_eq_right hdb, List.mem_singleton] at hchild
        rw [← hchild] at hb
        exact (ih c u hb).trans hle


/-- Addressed sizes read from the actual by-layer frontier. Unoccupied
addresses have size zero. -/
@[expose] noncomputable def retainedLabelAt (ℓ cutoff r : ℕ) (m : BMap)
    (u : List Bool) : ℝ :=
  if h : ∃ n, FirstSettled m r n then
    let H := retainedAddresses layerAlgorithm m cutoff (Nat.find h)
    if hu : ∃ i : Fin H.length, H[i.val].2 = some u then
      (H[hu.choose.val].1.length : ℝ) / 2 / ℓ
    else 0
  else 0

/-- The height-axis addressed population at an integer cutoff. -/
@[expose] noncomputable def retainedLabelPathAt (θ : ℝ) (cutoff ℓ : ℕ)
    (m : BMap) (t : ℝ≥0) (u : List Bool) : ℝ :=
  retainedLabelAt ℓ cutoff ⌊(ℓ : ℝ) ^ (θ - 1) * t⌋₊ m u

/-- The height-axis addressed population at the reciprocal cutoff. -/
@[expose] noncomputable def retainedLabelPath (θ : ℝ) (k ℓ : ℕ) :=
  retainedLabelPathAt θ (ℓ / (k + 1)) ℓ

theorem retainedLabelAt_of_firstSettled {m : BMap} {r n : ℕ}
    (hn : FirstSettled m r n) (ℓ cutoff : ℕ) (u : List Bool) :
    retainedLabelAt ℓ cutoff r m u =
      let H := retainedAddresses layerAlgorithm m cutoff n
      if hu : ∃ i : Fin H.length, H[i.val].2 = some u then
        (H[hu.choose.val].1.length : ℝ) / 2 / ℓ
      else 0 := by
  let h : ∃ j, FirstSettled m r j := ⟨n, hn⟩
  rw [retainedLabelAt, dite_eq_left h]
  exact congrArg (fun j =>
    let H := retainedAddresses layerAlgorithm m cutoff j
    if hu : ∃ i : Fin H.length, H[i.val].2 = some u then
      (H[hu.choose.val].1.length : ℝ) / 2 / ℓ
    else 0) (firstSettled_unique (Nat.find_spec h) hn)

/-- The address value is unchanged by a finite history isomorphism at a
settled frontier. -/
theorem retainedLabelAt_eq_of_same {m v : BMap} [Finite m.Dart] {r n : ℕ}
    (hn : FirstSettled m r n) (h : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore v n))
    (ℓ cutoff : ℕ) (u : List Bool) :
    retainedLabelAt ℓ cutoff r m u = retainedLabelAt ℓ cutoff r v u := by
  rw [retainedLabelAt_of_firstSettled hn, retainedLabelAt_of_firstSettled ((firstSettled_iff_of_same h).mp hn)]
  obtain ⟨f, hf⟩ := h
  let H := retainedAddresses layerAlgorithm m cutoff n
  let K := retainedAddresses layerAlgorithm v cutoff n
  have he : K = H.map (fun c => (c.1.map (across f), c.2)) :=
    retainedAddresses_map_of_history_iso layerAlgorithm cutoff hf n le_rfl
  let e : Fin H.length ≃ Fin K.length := finCongr (by rw [he, List.length_map])
  have hg (i : Fin H.length) : K[(e i).val] = (H[i.val].1.map (across f), H[i.val].2) := by
    have H' : K[(e i).val]? = some (H[i.val].1.map (across f), H[i.val].2) := by
      rw [show (e i).val = i.val from rfl, he, List.getElem?_map,
        List.getElem?_eq_getElem i.isLt, Option.map_some]
    rw [List.getElem?_eq_getElem (e i).isLt] at H'
    exact Option.some.inj H'
  let P := ∃ i : Fin H.length, H[i.val].2 = some u
  let Q := ∃ i : Fin K.length, K[i.val].2 = some u
  have hPQ : P ↔ Q := by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨e i, by rw [hg, hi]⟩
    · rintro ⟨i, hi⟩
      refine ⟨e.symm i, ?_⟩
      have hh := congrArg (fun j : Fin K.length => K[j.val]) (e.apply_symm_apply i)
      exact (congrArg Prod.snd ((hg (e.symm i)).symm.trans hh)).trans hi
  change (if hi : P then (H[hi.choose.val].1.length : ℝ) / 2 / ℓ else 0) =
    (if hj : Q then (K[hj.choose.val].1.length : ℝ) / 2 / ℓ else 0)
  by_cases hp : P
  · have hq := hPQ.mp hp
    rw [dite_eq_left hp, dite_eq_left hq]
    have hb : (e hp.choose) = hq.choose :=
      retainedAddresses_index_unique layerAlgorithm v cutoff n _ _ u
        (by rw [hg]; exact hp.choose_spec) hq.choose_spec
    have hc := (congrArg (fun i : Fin K.length => K[i.val]) hb).symm.trans (hg hp.choose)
    rw [hc, List.length_map]
  · rw [dite_eq_right hp, dite_eq_right (hPQ.not.mp hp)]


private theorem rankFamily_assigned_addresses {D : Type*}
    (H : List (List D × Option (List Bool))) (p : ℝ) (ℓ : ℕ)
    (huniq : ∀ (i j : Fin H.length) u, H[i.val].2 = some u → H[j.val].2 = some u → i = j) :
    rankFamily p (fun u : List Bool => if hu : ∃ i : Fin H.length, H[i.val].2 = some u then
        (H[hu.choose.val].1.length : ℝ) / 2 / ℓ else 0) =
      rankFamily p (fun i : Fin H.length => if H[i.val].2.isNone then 0 else
        (H[i.val].1.length : ℝ) / 2 / ℓ) := by
  let I := {i : Fin H.length // H[i.val].2.isSome}
  let toLabel (i : I) := H[i.val.val].2.getD []
  have hlabel (i : I) : H[i.val.val].2 = some (toLabel i) := by
    have hi := i.property
    cases h : H[i.val.val].2 with
    | none => simp [h] at hi
    | some u => simp [h, toLabel]
  have hinj : Function.Injective toLabel := by
    intro i j h
    exact Subtype.ext (huniq _ _ _ (hlabel i) (h.symm ▸ hlabel j))
  let x (u : List Bool) : ℝ := if hu : ∃ i : Fin H.length, H[i.val].2 = some u then
        (H[hu.choose.val].1.length : ℝ) / 2 / ℓ else 0
  let y (i : Fin H.length) : ℝ :=
    if H[i.val].2.isNone then 0 else (H[i.val].1.length : ℝ) / 2 / ℓ
  have hx (u : List Bool) (hu : u ∉ range toLabel) : x u ≤ 0 := by
    dsimp only [x]
    split
    · rename_i h
      obtain ⟨i, hi⟩ := h
      have hs : H[i.val].2.isSome := by simp [hi]
      exact (hu ⟨⟨i, hs⟩, by simp only [toLabel, hi, Option.getD_some]⟩).elim
    · exact le_rfl
  have hy (i : Fin H.length) (hi : i ∉ range (Subtype.val : I → Fin H.length)) : y i ≤ 0 := by
    cases h : H[i.val].2 with
    | none => simp [y, h]
    | some u => exact (hi ⟨⟨i, by simp [h]⟩, rfl⟩).elim
  change rankFamily p x = rankFamily p y
  rw [rankFamily_eq_of_injective_zero_extension p toLabel hinj x hx,
    rankFamily_eq_of_injective_zero_extension p Subtype.val Subtype.coe_injective y hy]
  congr 1
  funext i
  have he : ∃ j : Fin H.length, H[j.val].2 = some (toLabel i) := ⟨i.val, hlabel i⟩
  have hj : he.choose = i.val := huniq _ _ _ he.choose_spec (hlabel i)
  simp [x, y, he, hj, hlabel i]

/-- Ranking the addressed population recovers the actual inherited
cutoff readout at every radius. -/
theorem rankFamily_retainedLabelAt (p : ℝ) (hp : 1 ≤ p) (ℓ cutoff r : ℕ) (m : BMap) :
    rankFamily p (retainedLabelAt ℓ cutoff r m) = frozenRankAt p ℓ cutoff r m := by
  by_cases hn : ∃ n, FirstSettled m r n
  · obtain ⟨n, hn⟩ := hn
    rw [frozenRankAt_of_firstSettled hn]
    let H := retainedAddresses layerAlgorithm m cutoff n
    let G := frozenAncestry layerAlgorithm m cutoff n
    have hY : retainedLabelAt ℓ cutoff r m =
        fun u => if hu : ∃ i : Fin H.length, H[i.val].2 = some u then
          (H[hu.choose.val].1.length : ℝ) / 2 / ℓ else 0 :=
      funext (retainedLabelAt_of_firstSettled hn ℓ cutoff)
    rw [hY, rankFamily_assigned_addresses H p ℓ (retainedAddresses_index_unique _ _ _ _)]
    have hmap : H.map (fun a => (a.1, a.2.isNone)) = G := retainedAddresses_forget _ _ _ _
    have hl : H.length = G.length := by simpa using congrArg List.length hmap
    let e : Fin H.length ≃ Fin G.length := finCongr hl
    rw [← rankFamily_reindex e]
    congr 1
    funext i
    have he := congrArg (fun l : List (List m.Dart × Bool) => l[i.val]?) hmap
    have hie : i.val < G.length := (e i).isLt
    rw [List.getElem?_map, List.getElem?_eq_getElem i.isLt, Option.map_some,
      List.getElem?_eq_getElem hie] at he
    have H' := Option.some.inj he
    change (H[i.val].1, H[i.val].2.isNone) = G[(e i).val] at H'
    change (if H[i.val].2.isNone then 0 else (H[i.val].1.length : ℝ) / 2 / ℓ) =
      (if G[(e i).val].2 then 0 else (G[(e i).val].1.length : ℝ) / 2 / ℓ)
    rw [← H']
  · rw [frozenRankAt_of_no_firstSettled hn]
    rw [show retainedLabelAt ℓ cutoff r m = fun _ => 0 from funext fun _ => by
      rw [retainedLabelAt, dite_eq_right hn], rankFamily_const_zero hp]

theorem rankFamily_retainedLabelPathAt (θ : ℝ) (hp : 1 ≤ θ + 3 / 2) (cutoff ℓ : ℕ)
    (m : BMap) (t : ℝ≥0) :
    rankFamily (θ + 3 / 2) (retainedLabelPathAt θ cutoff ℓ m t) = frozenRankedBallPathAt θ cutoff ℓ m t :=
  rankFamily_retainedLabelAt _ hp _ _ _ _

/-- Rank the reciprocal-cutoff path. -/
theorem rankFamily_retainedLabelPath (θ : ℝ) (hp : 1 ≤ θ + 3 / 2) (k ℓ : ℕ)
    (m : BMap) (t : ℝ≥0) :
    rankFamily (θ + 3 / 2) (retainedLabelPath θ k ℓ m t) = frozenRankedBallPath θ k ℓ m t :=
  rankFamily_retainedLabelPathAt θ hp (ℓ / (k + 1)) ℓ m t

/-- Every coordinate of the addressed readout is measurable on the
support with finite approximants, through the settled histories. -/
theorem aemeasurable_retainedLabelAt {μ : MeasureTheory.Measure BMap} {ℓ : ℕ}
    (hs : ∀ᵐ m ∂μ, HasFiniteApproximants m ∧ m.perimeter = 2 * ℓ)
    (cutoff r : ℕ) (u : List Bool) :
    AEMeasurable (fun m => retainedLabelAt ℓ cutoff r m u) μ := by
  let J := SettledHistory ℓ r
  let m₀ (a : J) : BMap := Quotient.out (Classical.choose a.val.2.property).val
  have hm₀ (a : J) : Finite (m₀ a).Dart := allMapClasses_out_finite _
  have hrep (a : J) : InfBoltzmann.historyEvent layerAlgorithm a.val.1
      (Classical.choose a.val.2.property) = a.event := Classical.choose_spec a.val.2.property
  let E (a : Option J) := a.elim (⋃ b : J, b.event)ᶜ SettledHistory.event
  let z (a : Option J) : ℝ := a.elim 0 (fun b => retainedLabelAt ℓ cutoff r (m₀ b) u)
  have hme (a : Option J) : MeasurableSet (E a) := by
    cases a with
    | none => exact (MeasurableSet.iUnion fun b => b.measurableSet_event).compl
    | some b => exact b.measurableSet_event
  have hpw : Pairwise fun i j => EqOn (fun _ : BMap => z i) (fun _ : BMap => z j) (E i ∩ E j) := by
    intro i j hij m hm
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact (hm.1 (mem_iUnion.mpr ⟨_, hm.2⟩)).elim
    · exact (hm.2 (mem_iUnion.mpr ⟨_, hm.1⟩)).elim
    · exact (Set.disjoint_left.mp (settledHistory_pairwise_disjoint ℓ r
        (fun h => hij (congrArg some h))) hm.1 hm.2).elim
  obtain ⟨F, hF, he⟩ := exists_measurable_piecewise E hme (fun j (_ : BMap) => z j)
    (fun _ => measurable_const) hpw
  refine ⟨F, hF, ?_⟩
  filter_upwards [hs] with m ⟨hm, hp⟩
  obtain ⟨a, ha⟩ := exists_mem_settledHistory hm hp r
  have hh : (layerAlgorithm.explore (m₀ a) a.val.1).Same (layerAlgorithm.explore m a.val.1) :=
    show m ∈ InfBoltzmann.historyEvent layerAlgorithm a.val.1 (Classical.choose a.val.2.property)
    from (hrep a).symm ▸ ha
  have hor := (firstSettled_iff_of_same hh).mpr (a.property m ha)
  exact (retainedLabelAt_eq_of_same hor hh ℓ cutoff u).symm.trans (he (some a) ha).symm

/-- Coordinate paths on any finite collection of addresses are
càdlàg and measurable under the ordinary or infinite map support. -/
theorem aePath_retainedLabelPathAt_finite {μ : MeasureTheory.Measure BMap} {ℓ : ℕ}
    (hs : ∀ᵐ m ∂μ, HasFiniteApproximants m ∧ m.perimeter = 2 * ℓ)
    (θ : ℝ) (cutoff : ℕ) (F : Finset (List Bool)) :
    AEPath μ (fun m t (u : F) => retainedLabelPathAt θ cutoff ℓ m t u.val) := by
  constructor
  · intro t
    exact AEMeasurable.of_eval (fun u =>
      aemeasurable_retainedLabelAt hs cutoff ⌊(ℓ : ℝ) ^ (θ - 1) * t⌋₊ u.val)
  · exact ae_of_all _ fun m =>
      K4Clocks.isCadlag_natFloorPath _ (Real.rpow_nonneg (Nat.cast_nonneg ℓ) _)
        (fun r (u : F) => retainedLabelAt ℓ cutoff r m u.val)


/-- All addresses of depth at most the specified bound. -/
@[expose] def cutoffAddresses : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => insert [] (((cutoffAddresses n).image (false :: ·)) ∪
                        ((cutoffAddresses n).image (true :: ·)))

/-- Path regularity at reciprocal cutoffs. -/
theorem aePath_retainedLabelPath_finite {μ : MeasureTheory.Measure BMap} {ℓ : ℕ}
    (hs : ∀ᵐ m ∂μ, HasFiniteApproximants m ∧ m.perimeter = 2 * ℓ)
    (θ : ℝ) (k : ℕ) (F : Finset (List Bool)) :
    AEPath μ (fun m t (u : F) => retainedLabelPath θ k ℓ m t u.val) :=
  aePath_retainedLabelPathAt_finite hs θ (ℓ / (k + 1)) F

theorem mem_cutoffAddresses_iff {u : List Bool} (D : ℕ) :
    u ∈ cutoffAddresses D ↔ u.length ≤ D := by
  induction D generalizing u with
  | zero => simp [cutoffAddresses]
  | succ D ih =>
    cases u with
    | nil => simp [cutoffAddresses]
    | cons b u =>
      cases b <;> simp [cutoffAddresses, ih]

/-- Follow the root address in ambient peeling time. A peel can
continue it exactly when one daughter exceeds the cutoff. -/
@[expose] noncomputable def retainedRootAtPeel (A : EdgePeelingAlgorithm) (m : BMap) (cutoff : ℕ) :
    ℕ → Option (List m.Dart)
  | 0 => if cutoff < m.boundary.length / 2 then some m.boundary else none
  | n + 1 => (retainedRootAtPeel A m cutoff n).bind fun c =>
    let e := A.explore m n
    match A.next m e with
    | none => some c
    | some d =>
      if d ∈ c then
        match (peelHole e.faces d (after d c)).filter (fun b => decide (cutoff < b.length / 2)) with
        | [b] => some b
        | _ => none
      else some c

private theorem mem_nil_address_labelCutoffDaughters {m : BMap} {cutoff : ℕ}
    {o : Option (List Bool)} {l : List (List m.Dart)} (hl : l.length ≤ 2) {b : List m.Dart} :
    (b, some []) ∈ labelCutoffDaughters cutoff o l ↔
      o = some [] ∧ l.filter (fun c => decide (cutoff < c.length / 2)) = [b] := by
  cases l with
  | nil => simp [labelCutoffDaughters]
  | cons c l =>
    cases l with
    | nil =>
      by_cases h : cutoff < c.length / 2
      · simp [labelCutoffDaughters, h, and_comm, eq_comm]
      · simp [labelCutoffDaughters, h]
    | cons d l =>
      cases l with
      | nil =>
        by_cases hc : cutoff < c.length / 2 <;> by_cases hd : cutoff < d.length / 2
        · cases o <;> simp [labelCutoffDaughters, hc, hd]
        · simp [labelCutoffDaughters, hc, hd, and_comm, eq_comm]
        · simp [labelCutoffDaughters, hc, hd, and_comm, eq_comm]
        · simp [labelCutoffDaughters, hc, hd]
      | cons e l => simp at hl

/-- The depth-zero address of the actual retained history is exactly
the root watch stopped at its first freeze or two-retained-daughter
split. This equality is in ambient peeling time. -/
theorem mem_retainedAddresses_root_iff (A : EdgePeelingAlgorithm) (m : BMap)
    (cutoff n : ℕ) (b : List m.Dart) :
    (b, some []) ∈ retainedAddresses A m cutoff n ↔ retainedRootAtPeel A m cutoff n = some b := by
  induction n generalizing b with
  | zero =>
    by_cases h : cutoff < m.boundary.length / 2 <;>
      simp [retainedAddresses, retainedRootAtPeel, h, eq_comm]
  | succ n ih =>
    cases hd : A.next m (A.explore m n) with
    | none =>
      simpa only [retainedAddresses, retainedRootAtPeel, hd, Option.bind_fun_some] using
        ih b
    | some d =>
      rw [retainedAddresses, hd, List.mem_flatMap, retainedRootAtPeel, Option.bind_eq_some_iff]
      constructor
      · rintro ⟨⟨c, o⟩, hc, hb⟩
        dsimp only at hb
        by_cases hdc : d ∈ c
        · rw [ite_eq_left hdc, mem_nil_address_labelCutoffDaughters (peelHole_length_le_two ..)] at hb
          obtain ⟨rfl, hf⟩ := hb
          exact ⟨c, (ih c).mp hc, by simp only [hd, hdc, ite_true, hf]⟩
        · rw [ite_eq_right hdc, List.mem_singleton] at hb
          obtain ⟨he, h'⟩ := Prod.mk.inj hb
          subst b
          subst o
          exact ⟨c, (ih c).mp hc, by simp only [hd, hdc, ite_false]⟩
      · rintro ⟨c, hc, hb⟩
        refine ⟨(c, some []), (ih c).mpr hc, ?_⟩
        dsimp only
        by_cases hdc : d ∈ c
        · rw [ite_eq_left hdc, mem_nil_address_labelCutoffDaughters (peelHole_length_le_two ..)]
          refine ⟨rfl, ?_⟩
          simp only [hd, hdc, ite_true] at hb
          split at hb
          · rename_i u hu
            exact hu.trans (congrArg (fun x : List m.Dart => [x]) (Option.some.inj hb))
          · contradiction
        · rw [ite_eq_right hdc, List.mem_singleton]
          simp only [hd, hdc, ite_false, Option.some.injEq] at hb
          subst b
          rfl

/-- The depth-zero coordinate at a settled radius is the half-perimeter
of the retained root watch, or zero once its address is retired. -/
theorem retainedLabelAt_root_of_firstSettled {m : BMap} {r n : ℕ} (hn : FirstSettled m r n)
    (ℓ cutoff : ℕ) :
    retainedLabelAt ℓ cutoff r m [] =
      ((retainedRootAtPeel layerAlgorithm m cutoff n).map (fun c => (c.length : ℝ) / 2 / ℓ)).getD 0 := by
  rw [retainedLabelAt_of_firstSettled hn]
  let H := retainedAddresses layerAlgorithm m cutoff n
  change (if h : ∃ i : Fin H.length, H[i.val].2 = some [] then (H[h.choose.val].1.length : ℝ) / 2 / ℓ
    else 0) = _
  split
  · rename_i h
    let i := h.choose
    have hi : H[i.val].2 = some [] := h.choose_spec
    have H' : (H[i.val].1, some []) ∈ H := by
      have he : H[i.val] = (H[i.val].1, some []) := Prod.ext rfl hi
      exact (congrArg (fun z => z ∈ H) he).mp (List.getElem_mem i.isLt)
    rw [(mem_retainedAddresses_root_iff layerAlgorithm m cutoff n _).mp H']
    rfl
  · rename_i h
    cases hr : retainedRootAtPeel layerAlgorithm m cutoff n with
    | none => rfl
    | some b =>
      have H' : (b, some []) ∈ H := (mem_retainedAddresses_root_iff layerAlgorithm m cutoff n b).mpr hr
      obtain ⟨i, hi, he⟩ := List.getElem_of_mem H'
      exact (h ⟨⟨i, hi⟩, congrArg Prod.snd he⟩).elim

end GrowthFragmentationMartingales.T68R
