/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.TurnClockGeometry

public section

open PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.T68W

open T68

/-- At a watched gluing the discarded daughter's half-perimeter fits
within the drop of the watched half-perimeter, for any live selector. -/
theorem watchedPeel_gluing_birth_le_drop {m : BMap} (hm : HasFiniteApproximants m)
    {A : EdgePeelingAlgorithm} {pick : List (List m.Dart) → Option (List m.Dart)}
    (hpick : ∀ l c, pick l = some c → c ∈ l)
    {i j : ℕ} (W : WatchedPeel A m pick i) {front : Bool}
    (hletter : W.letter = .gluing j front) :
    j + W.daughter.length / 2 + 1 ≤ W.cycle.length / 2 := by
  let e := A.explore m W.time
  have hc := W.cycle_mem hpick
  have hf : m.leftFace W.dart ∈ e.faces := by
    by_contra hn
    rw [WatchedPeel.letter, ite_eq_left hn] at hletter
    contradiction
  have hop : m.edge W.dart ∈ after W.dart W.cycle := by
    obtain ⟨v,hv,f,hiso⟩ := exists_finite_explore_same A m hm W.time
    let : Finite v.Dart := hv
    have H := explored_disjoint_inside A W.time ⟨f,hiso⟩ hm hc
    have hbound : m.edge W.dart ∈ W.cycle := by
      by_contra hn
      exact Set.disjoint_left.mp H hf ⟨W.dart,W.dart_mem,hn,.refl⟩
    have hrotate : List.Perm (W.dart :: after W.dart W.cycle) W.cycle := by
      rw [cons_after W.dart_mem]
      exact List.rotate_perm _ _
    exact (List.mem_cons.mp (hrotate.mem_iff.mpr hbound)).resolve_left (m.edge_ne _)
  have hpart := congrArg List.length (split_arc_at hop)
  have hwhole := congrArg List.length (cons_after W.dart_mem)
  change (after W.dart W.cycle).length =
    (gluingFront W.dart W.cycle ++ m.edge W.dart :: gluingBack W.dart W.cycle).length at hpart
  simp only [List.length_append,List.length_cons] at hpart
  simp only [List.length_cons,List.length_rotate] at hwhole
  have hd := hpick _ _ W.daughter_eq
  rw [peelHole_eq_gluingDaughters hf] at hd
  have hdb := (List.mem_filter.mp hd).1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hdb
  rw [WatchedPeel.letter, ite_eq_right (not_not_intro hf)] at hletter
  by_cases h : W.daughter = gluingFront W.dart W.cycle
  · rw [ite_eq_left h] at hletter
    have hj := (OrientedStep.gluing.inj hletter).1
    rw [← hj,h]
    omega
  · rw [ite_eq_right h] at hletter
    have hj := (OrientedStep.gluing.inj hletter).1
    rw [← hj,hdb.resolve_left h]
    omega

end GrowthFragmentationMartingales.T68W
