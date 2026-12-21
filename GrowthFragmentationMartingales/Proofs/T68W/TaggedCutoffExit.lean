/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.TaggedBinaryReadout

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.T68W

open T68R P66

/-- If the tagged daughter falls below the cutoff and its sibling
survives, the surviving ordinary daughter inherits the current binary
address. In particular the binary coordinate can outlive the tag. -/
theorem retained_side_inherits_address_when_tag_is_frozen
    {A : EdgePeelingAlgorithm} {m : BMap} {mark : List m.Dart → Prop}
    {n cutoff : ℕ} (T : FrontierMark A m mark (n+1)) {d : m.Dart}
    (hd : A.next m (A.explore m n) = some d) (hdmem : d ∈ T.hole n)
    {a : List Bool} (ha : (T.hole n, some a) ∈ retainedAddresses A m cutoff n)
    {b c : List m.Dart}
    (hbc : peelHole (A.explore m n).faces d (after d (T.hole n)) = [b,c]) :
    let side := if T.hole (n+1) = b then c else b
    (T.hole (n+1)).length / 2 ≤ cutoff → cutoff < side.length / 2 →
    (side, some a) ∈ retainedAddresses A m cutoff (n+1) ∧
      (T.hole (n+1), none) ∈ retainedAddresses A m cutoff (n+1) := by
  intro side htag hside
  have hchild := T.child_after_hit le_rfl hdmem hd
  rw [hbc] at hchild
  have hpair : T.hole (n+1) = b ∨ T.hole (n+1) = c := by simpa using hchild
  have hlocal :
      (side, some a) ∈ labelCutoffDaughters cutoff (some a) [b,c] ∧
      (T.hole (n+1), none) ∈ labelCutoffDaughters cutoff (some a) [b,c] := by
    by_cases h : T.hole (n+1) = b
    · have h₁ : ¬ cutoff < b.length / 2 := not_lt_of_ge (h ▸ htag)
      have h₂ : cutoff < c.length / 2 := by simpa only [side, ite_eq_left h] using hside
      simp [side, h, labelCutoffDaughters, h₁, h₂]
    · have ht := hpair.resolve_left h
      have h₁ : ¬ cutoff < c.length / 2 := not_lt_of_ge (ht ▸ htag)
      have h₂ : cutoff < b.length / 2 := by simpa only [side, ite_eq_right h] using hside
      simp [side, ht, labelCutoffDaughters, h₁, h₂]
  rw [retainedAddresses, hd]
  refine ⟨List.mem_flatMap.mpr ⟨_, ha, ?_⟩, List.mem_flatMap.mpr ⟨_, ha, ?_⟩⟩
  · simpa only [ite_eq_left hdmem, hbc] using hlocal.1
  · simpa only [ite_eq_left hdmem, hbc] using hlocal.2

end GrowthFragmentationMartingales.T68W
