/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.RetainedLabels
public import GrowthFragmentationMartingales.Proofs.T68.StoppedHistory

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.T68R

open T68

/-- A live address has a prefix on every earlier frontier. -/
theorem exists_retainedAddress_prefix_of_le (A : EdgePeelingAlgorithm) (m : BMap) (cutoff : ℕ)
    {s t : ℕ} (hst : s ≤ t) {c : List m.Dart} {a : List Bool}
    (ha : (c, some a) ∈ retainedAddresses A m cutoff t) :
    ∃ b v, (b, some v) ∈ retainedAddresses A m cutoff s ∧ v <+: a := by
  induction t, hst using Nat.le_induction generalizing c a with
  | base => exact ⟨c, a, ha, List.prefix_refl _⟩
  | succ t hst ih =>
    cases hd : A.next m (A.explore m t) with
    | none => exact ih (by simpa only [retainedAddresses, hd] using ha)
    | some d =>
      simp only [retainedAddresses, hd, List.mem_flatMap] at ha
      obtain ⟨⟨b, o⟩, hb, hchild⟩ := ha
      by_cases hdb : d ∈ b
      · rw [ite_eq_left hdb] at hchild
        obtain ⟨v, rfl, hv⟩ := prefix_of_mem_labelCutoffDaughters hchild
        obtain ⟨b', v', hb', hp⟩ := ih hb
        exact ⟨b', v', hb', hp.trans hv⟩
      · rw [ite_eq_right hdb, List.mem_singleton] at hchild
        rw [← hchild] at hb
        exact ih hb

/-- A previously occupied address cannot return once it has a strict
extension on the frontier. -/
theorem not_mem_retainedAddress_after_extension (A : EdgePeelingAlgorithm) (m : BMap) (cutoff : ℕ)
    {s t : ℕ} (hst : s ≤ t) {a b : List Bool} (hab : a <+: b) (hne : a ≠ b)
    {c : List m.Dart} (hb : (c, some b) ∈ retainedAddresses A m cutoff s)
    (d : List m.Dart) :
    (d, some a) ∉ retainedAddresses A m cutoff t := by
  intro ha
  obtain ⟨v, u, hu, hua⟩ := exists_retainedAddress_prefix_of_le A m cutoff hst ha
  let L := retainedAddresses A m cutoff s
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hu
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hb
  have H := List.pairwise_iff_getElem.mp (retainedAddresses_incomparable A m cutoff s)
  have he (k : Fin L.length) : L.get k = L[k.val] := List.get_eq_getElem ..
  change L.get i = (v, some u) at hi
  change L.get j = (c, some b) at hj
  rw [he] at hi hj
  have huv := hua.trans hab
  rcases lt_trichotomy i.val j.val with h | h | h
  · have H' := H i j i.isLt j.isLt h
    rw [hi, hj] at H'
    exact (H' u b rfl rfl).1 huv
  · have h' : i = j := Fin.ext h
    subst j
    rw [hi] at hj
    have hu' := Option.some.inj (congrArg Prod.snd hj)
    have H' : b <+: a := hu' ▸ hua
    exact hne (hab.eq_of_length (Nat.le_antisymm hab.length_le H'.length_le))
  · have H' := H j i j.isLt i.isLt h
    rw [hi, hj] at H'
    exact (H' b u rfl rfl).2 huv

/-- The address recorded at the given frontier slot, if it is retained. -/
@[expose] noncomputable def retainedSlotAddress (A : EdgePeelingAlgorithm) (m : BMap)
    (cutoff n j : ℕ) : Option (List Bool) :=
  ((retainedAddresses A m cutoff n)[j]?).bind Prod.snd

theorem retainedSlotAddress_spec {A : EdgePeelingAlgorithm} {m : BMap} {cutoff n j : ℕ}
    {a : List Bool} (h : retainedSlotAddress A m cutoff n j = some a) :
    ∃ hj : j < (retainedAddresses A m cutoff n).length,
      (retainedAddresses A m cutoff n)[j].2 = some a := by
  rw [retainedSlotAddress, Option.bind_eq_some_iff] at h
  obtain ⟨z, hz, ha⟩ := h
  obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.mp hz
  exact ⟨hj, he ▸ ha⟩

/-- This predicate selects the post-split slot of the specified retained
child. The parent must be present at the previous frontier. -/
@[expose] def RetainedSplitSlot (A : EdgePeelingAlgorithm) (cutoff : ℕ) (a : List Bool) (bit : Bool)
    (m : BMap) (n j : ℕ) : Prop :=
  (∃ k, n = k + 1 ∧ ∃ c, (c, some a) ∈ retainedAddresses A m cutoff k) ∧
    retainedSlotAddress A m cutoff n j = some (a ++ [bit])

/-- The stopped-cylinder interface on finite maps. Its invariance
only needs finite representatives on the support of the ordinary law. -/
structure IsFiniteHistoryStop (A : EdgePeelingAlgorithm) (S : BMap → ℕ → ℕ → Prop) : Prop where
  invariant : ∀ {m u : BMap} [Finite m.Dart] [Finite u.Dart] {n j : ℕ},
    (A.explore m n).Same (A.explore u n) → (S m n j ↔ S u n j)
  unique : ∀ {u : BMap} {n j n' j' : ℕ}, S u n j → S u n' j' → n = n' ∧ j = j'
  present : ∀ {u : BMap} {n j : ℕ}, S u n j → j < (A.explore u n).holes.length

/-- The children of each binary split give history stops. This holds
at any binary depth and uses the actual ordered frontier slots. -/
theorem isHistoryStop_retainedSplitSlot (A : EdgePeelingAlgorithm) (cutoff : ℕ)
    (a : List Bool) (bit : Bool) :
    IsFiniteHistoryStop A (RetainedSplitSlot A cutoff a bit) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m u _ _ n j hs
    obtain ⟨f, hf⟩ := hs
    have H (k : ℕ) (hk : k ≤ n) : retainedAddresses A u cutoff k =
        (retainedAddresses A m cutoff k).map (fun c => (c.1.map (across f), c.2)) :=
      retainedAddresses_map_of_history_iso A cutoff hf k hk
    have he (k : ℕ) (hk : k ≤ n) :
        (∃ c, (c, some a) ∈ retainedAddresses A m cutoff k) ↔
        (∃ c, (c, some a) ∈ retainedAddresses A u cutoff k) := by
      rw [H k hk]
      constructor
      · rintro ⟨c, hc⟩
        exact ⟨_, List.mem_map_of_mem hc⟩
      · rintro ⟨c, hc⟩
        obtain ⟨⟨b, v⟩, hb, he⟩ := List.mem_map.mp hc
        obtain ⟨_, rfl⟩ := Prod.mk.inj he
        exact ⟨b, hb⟩
    have hj : retainedSlotAddress A u cutoff n j = retainedSlotAddress A m cutoff n j := by
      rw [retainedSlotAddress, retainedSlotAddress, H n le_rfl, List.getElem?_map]
      cases (retainedAddresses A m cutoff n)[j]? <;> rfl
    unfold RetainedSplitSlot
    rw [hj]
    refine and_congr_left fun _ => ?_
    constructor <;> rintro ⟨k, rfl, hk⟩
    · exact ⟨k, rfl, (he k (Nat.le_succ k)).mp hk⟩
    · exact ⟨k, rfl, (he k (Nat.le_succ k)).mpr hk⟩
  · intro m n j n' j' h h'
    obtain ⟨⟨k, rfl, c, hc⟩, hj⟩ := h
    obtain ⟨⟨k', rfl, c', hc'⟩, hj'⟩ := h'
    obtain ⟨hl, he⟩ := retainedSlotAddress_spec hj
    obtain ⟨hl', he'⟩ := retainedSlotAddress_spec hj'
    have hpre : a <+: a ++ [bit] := List.prefix_append ..
    have hne : a ≠ a ++ [bit] := by
      intro he
      have hh := congrArg List.length he
      simp only [List.length_append, List.length_cons, List.length_nil] at hh
      omega
    have hchild {k j : ℕ} (hl : j < (retainedAddresses A m cutoff (k + 1)).length)
        (he : (retainedAddresses A m cutoff (k + 1))[j].2 = some (a ++ [bit])) :
        ((retainedAddresses A m cutoff (k + 1))[j].1, some (a ++ [bit])) ∈
          retainedAddresses A m cutoff (k + 1) := by
      rw [← he, Prod.mk.eta]
      exact List.getElem_mem hl
    have hk : k = k' := by
      rcases lt_trichotomy k k' with hlt | hEq | hgt
      · exact (not_mem_retainedAddress_after_extension A m cutoff (Nat.succ_le_of_lt hlt)
          hpre hne (hchild hl he) c' hc').elim
      · exact hEq
      · exact (not_mem_retainedAddress_after_extension A m cutoff (Nat.succ_le_of_lt hgt)
          hpre hne (hchild hl' he') c hc).elim
    subst k'
    exact ⟨rfl, congrArg Fin.val
      (retainedAddresses_index_unique A m cutoff (k + 1) ⟨j, hl⟩ ⟨j', hl'⟩ _ he he')⟩
  · intro m n j h
    obtain ⟨hl, _⟩ := retainedSlotAddress_spec h.2
    simpa only [← retainedAddresses_map_fst A m cutoff n, List.length_map] using hl

theorem retainedSlotAddress_of_getElem {A : EdgePeelingAlgorithm} {m : BMap} {cutoff n j : ℕ}
    (hj : j < (retainedAddresses A m cutoff n).length) {a : List Bool}
    (h : (retainedAddresses A m cutoff n)[j].2 = some a) :
    retainedSlotAddress A m cutoff n j = some a := by
  rw [retainedSlotAddress, List.getElem?_eq_getElem hj, Option.bind_some, h]

/-- At a double retained split, both branch slots in the ambient
frontier are the actual first slots of the two new addresses. -/
theorem exists_retainedSplitSlot_sizes_of_two_daughters
    {A : EdgePeelingAlgorithm} {m : BMap} {cutoff n : ℕ} {a : List Bool}
    {d : m.Dart} {cy b₀ b₁ : List m.Dart}
    (hd : A.next m (A.explore m n) = some d) (hdc : d ∈ cy)
    (ha : (cy, some a) ∈ retainedAddresses A m cutoff n)
    (hs : peelHole (A.explore m n).faces d (after d cy) = [b₀, b₁])
    (h₀ : cutoff < b₀.length / 2) (h₁ : cutoff < b₁.length / 2) :
    ∃ j₀ j₁, RetainedSplitSlot A cutoff a false m (n + 1) j₀ ∧
      RetainedSplitSlot A cutoff a true m (n + 1) j₁ ∧ j₀ ≠ j₁ ∧
      (((A.explore m (n + 1)).holes[j₀]?).map fun c => c.length / 2) =
        some (max (b₀.length / 2) (b₁.length / 2)) ∧
      (((A.explore m (n + 1)).holes[j₁]?).map fun c => c.length / 2) =
        some (min (b₀.length / 2) (b₁.length / 2)) := by
  let f := decide (b₀.length < b₁.length)
  have H (b : List m.Dart) (bit : Bool)
      (hm : (b, some (a ++ [bit])) ∈ labelCutoffDaughters cutoff (some a) [b₀, b₁]) :
      ∃ j, RetainedSplitSlot A cutoff a bit m (n + 1) j ∧
        (((A.explore m (n + 1)).holes[j]?).map fun c => c.length / 2) =
          some (b.length / 2) := by
    have hl : (b, some (a ++ [bit])) ∈ retainedAddresses A m cutoff (n + 1) := by
      rw [retainedAddresses, hd]
      exact List.mem_flatMap.mpr ⟨(cy, some a), ha, by simpa only [ite_eq_left hdc, hs] using hm⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hl
    have he := congrArg Prod.snd hi
    refine ⟨i.val, ⟨⟨n, rfl, cy, ha⟩, retainedSlotAddress_of_getElem i.isLt
      (by simpa only [List.get_eq_getElem] using he)⟩, ?_⟩
    rw [← retainedAddresses_map_fst A m cutoff (n + 1), List.getElem?_map,
      List.getElem?_eq_getElem i.isLt, ← List.get_eq_getElem, hi]
    rfl
  have H₀ := H b₀ f (by simp [labelCutoffDaughters, h₀, h₁, f])
  have H₁ := H b₁ (!f) (by simp [labelCutoffDaughters, h₀, h₁, f])
  have H' (j₀ j₁ : ℕ) (h₀ : RetainedSplitSlot A cutoff a false m (n + 1) j₀)
      (h₁ : RetainedSplitSlot A cutoff a true m (n + 1) j₁) : j₀ ≠ j₁ := by
    intro he
    subst j₁
    have hf := Option.some.inj (h₀.2.symm.trans h₁.2)
    exact Bool.false_ne_true (by simpa only [List.append_right_inj, List.cons.injEq, and_true] using hf)
  cases hf : f with
  | false =>
    rw [hf] at H₀ H₁
    obtain ⟨j₀, h₀, hp₀⟩ := H₀
    obtain ⟨j₁, h₁, hp₁⟩ := H₁
    have hle : b₁.length ≤ b₀.length := by simpa [f] using hf
    have hh := Nat.div_le_div_right (c := 2) hle
    exact ⟨j₀, j₁, h₀, h₁, H' j₀ j₁ h₀ h₁, by simpa only [max_eq_left hh] using hp₀,
      by simpa only [min_eq_right hh] using hp₁⟩
  | true =>
    rw [hf] at H₀ H₁
    obtain ⟨j₀, h₀, hp₀⟩ := H₁
    obtain ⟨j₁, h₁, hp₁⟩ := H₀
    have hlt : b₀.length < b₁.length := by simpa [f] using hf
    have hh := Nat.div_le_div_right (c := 2) hlt.le
    exact ⟨j₀, j₁, h₀, h₁, H' j₀ j₁ h₀ h₁, by simpa only [max_eq_right hh] using hp₀,
      by simpa only [min_eq_left hh] using hp₁⟩

/-- The two new binary addresses occupy distinct ambient slots. -/
theorem exists_retainedSplitSlot_of_two_daughters
    {A : EdgePeelingAlgorithm} {m : BMap} {cutoff n : ℕ} {a : List Bool}
    {d : m.Dart} {cy b₀ b₁ : List m.Dart}
    (hd : A.next m (A.explore m n) = some d) (hdc : d ∈ cy)
    (ha : (cy, some a) ∈ retainedAddresses A m cutoff n)
    (hs : peelHole (A.explore m n).faces d (after d cy) = [b₀, b₁])
    (h₀ : cutoff < b₀.length / 2) (h₁ : cutoff < b₁.length / 2) :
    ∃ j₀ j₁, RetainedSplitSlot A cutoff a false m (n + 1) j₀ ∧
      RetainedSplitSlot A cutoff a true m (n + 1) j₁ ∧ j₀ ≠ j₁ := by
  obtain ⟨j₀, j₁, hs₀, hs₁, hne, _, _⟩ :=
    exists_retainedSplitSlot_sizes_of_two_daughters hd hdc ha hs h₀ h₁
  exact ⟨j₀, j₁, hs₀, hs₁, hne⟩

end GrowthFragmentationMartingales.T68R
