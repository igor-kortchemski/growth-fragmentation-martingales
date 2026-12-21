/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.PeelHistoryIso

public section

open Set Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.T68

/-- Replace a chosen filling by any finite disk of the correct perimeter.
The completed map keeps the entire previous history and the parent perimeter,
and the boundary order identifies the chosen slot. -/
theorem exists_completion_with_slot_filling {m disk : BMap} [Finite m.Dart] [Finite disk.Dart]
    (A : EdgePeelingAlgorithm) (n : ℕ) (j : Fin (A.explore m n).holes.length)
    (hp : disk.perimeter = (A.explore m n).holes[j].length) :
    ∃ u : BMap, Finite u.Dart ∧ u.perimeter = m.perimeter ∧
      ∃ f, IsIso f (A.explore m n) (A.explore u n) ∧
        IsFilling ((A.explore m n).holes[j].map (across f)) disk.toRootedMap := by
  let e := A.explore m n
  have he := explore_reachable A m n
  let H := frontier_of_reachable (perimeter_pos m) he
  let U : GlueData e :=
    { filling := fun i =>
        if i = j then disk else cutBMap H (List.getElem_mem i.isLt)
      perimeter := fun i => by
        by_cases hi : i = j
        · subst i
          simpa using hp
        · rw [ite_eq_right hi]
          exact cutRootedMap_perimeter H (List.getElem_mem i.isLt) }
  have hU : U.filling j = disk := by simp [U]
  let : ∀ i, Finite (U.filling i).Dart := fun i => by
    change Finite (if i = j then disk else cutBMap H (List.getElem_mem i.isLt)).Dart
    split
    · infer_instance
    · exact inferInstanceAs (Finite (cutDartSet m.toRootedMap e.holes[i]))
  have hFin := U.glued_finitePlanar H he
  let u := U.gluedBMap H hFin
  have hstate := U.gluedBMap_replays (perimeter_pos m) rfl H hFin n le_rfl
  have hIso := (U.sideEmbedding H hFin).image_iso (by rfl) le_rfl H
  refine ⟨u, hFin.1, U.gluedBMap_perimeter H hFin, U.embed H, hstate.symm ▸ hIso, ?_⟩
  have hf := U.fillingEmbed_isFilling H j
  rwa [hU] at hf

/-- A boundary edge of an inserted filling whose opposite is also on the
boundary remains an edge of the completed map with the same ordered pair of
frontier positions. -/
theorem fillingVia_boundary_pair {m disk : BMap} {c : List m.Dart}
    {g : disk.Dart → m.Dart} (hg : IsFillingVia c disk.toRootedMap g)
    {d : disk.Dart} (hd : d ∈ disk.boundary) (hop : disk.edge d ∈ disk.boundary) :
    g d ∈ c ∧ m.edge (g d) ∈ c ∧ g (disk.edge d) = m.edge (g d) := by
  have he := hg.2.2.2.2 d (Or.inr hd) (Or.inr hop)
  refine ⟨?_, ?_, he⟩
  · rw [← hg.1]
    exact List.mem_map_of_mem hd
  · rw [← he, ← hg.1]
    exact List.mem_map_of_mem hop

/-- The selected inner face of a filling is carried into the completion with
its degree intact. -/
theorem fillingVia_face_period {m disk : BMap} {c : List m.Dart}
    {g : disk.Dart → m.Dart} (hg : IsFillingVia c disk.toRootedMap g)
    {d : disk.Dart} (hd : disk.leftFace d ≠ disk.externalFace) :
    m.leftFace (g d) ∈ m.toRootedMap.inside c ∧
      Function.minimalPeriod m.face (g d) = Function.minimalPeriod disk.face d := by
  refine ⟨hg.2.1.mapsTo hd, ?_⟩
  have H (i : ℕ) : g (disk.face^[i] d) = m.face^[i] (g d) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      apply hg.2.2.2.1
      rw [← Equiv.Perm.coe_pow]
      exact fun he => hd
        ((Quotient.sound (Equiv.Perm.sameCycle_pow_right.mpr (.refl _ _))).trans he)
  have hp (i : ℕ) : Function.IsPeriodicPt m.face i (g d) ↔ Function.IsPeriodicPt disk.face i d := by
    change m.face^[i] (g d) = g d ↔ disk.face^[i] d = d
    rw [← H]
    refine ⟨hg.2.1.injOn ?_ hd, congrArg g⟩
    rw [← Equiv.Perm.coe_pow]
    exact fun he => hd
      ((Quotient.sound (Equiv.Perm.sameCycle_pow_right.mpr (.refl _ _))).trans he)
  exact Nat.dvd_antisymm ((hp _).mpr (Function.isPeriodicPt_minimalPeriod _ _)).minimalPeriod_dvd
    ((hp _).mp (Function.isPeriodicPt_minimalPeriod _ _)).minimalPeriod_dvd

end GrowthFragmentationMartingales.T68
