/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.Replay

@[expose] public section

open Set Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.InfBoltzmann

open P63

private theorem mem_flat {T : RootedMap} {l : List (List T.Dart)} {c : List T.Dart} {a : T.Dart}
    (hc : c ∈ l) (ha : a ∈ c) : a ∈ l.flatten :=
  List.mem_flatten.mpr ⟨c, hc, ha⟩

private theorem replacement_mem {m : BMap} {e : WithHoles m.toRootedMap} {d : m.Dart}
    {c : List m.Dart} (hc : c ∈ e.holes) (hd : d ∈ c) :
    ∀ a ∈ (peelHole e.faces d (after d c)).flatten, a ∈ (edgePeel e d).holes.flatten := by
  intro a ha
  obtain ⟨l, hl, hal⟩ := List.mem_flatten.mp ha
  apply mem_flat _ hal
  exact List.mem_flatMap.mpr ⟨c, hc, by simpa only [ite_eq_left hd] using hl⟩

/-- A peel only removes the two orientations of the peeled edge from
the previous frontier. -/
theorem frontier_mem_after_peel {m : BMap} {e : WithHoles m.toRootedMap} [Finite m.Dart]
    (h : Frontier e) {d a : m.Dart} (ha : a ∈ e.holes.flatten) (had : a ≠ d)
    (hae : a ≠ m.edge d) : a ∈ (edgePeel e d).holes.flatten := by
  obtain ⟨c, hc, hac⟩ := List.mem_flatten.mp ha
  by_cases hd : d ∈ c
  · have htail : a ∈ after d c := by
      have hh : a ∈ d :: after d c := by rwa [cons_after hd, List.mem_rotate]
      exact (List.mem_cons.mp hh).resolve_left had
    apply replacement_mem hc hd
    by_cases hside : d ∈ e.sides
    · have hmate : m.edge d ∈ after d c := by
        have hh : m.edge d ∈ d :: after d c := by
          rw [cons_after hd, List.mem_rotate]
          exact h.opposite_mem hc hd hside
        exact (List.mem_cons.mp hh).resolve_left (m.edge_ne d)
      let l := (after d c).takeWhile (fun x => decide (x ≠ m.edge d))
      let r := ((after d c).dropWhile (fun x => decide (x ≠ m.edge d))).drop 1
      have heq : after d c = l ++ m.edge d :: r := split_arc_at hmate
      have hr : a ∈ l ∨ a ∈ r := by
        rw [heq, List.mem_append, List.mem_cons] at htail
        tauto
      rw [peelHole, ite_eq_left (show m.leftFace d ∈ e.faces from hside)]
      rcases hr with hl | hr
      · exact mem_flat (c := l) (List.mem_filter.mpr ⟨List.mem_cons_self, by simpa using List.ne_nil_of_mem hl⟩) hl
      · exact mem_flat (c := r) (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ List.mem_cons_self,
        by simpa using List.ne_nil_of_mem hr⟩) hr
    · simp only [peelHole, ite_eq_right (show m.leftFace d ∉ e.faces from hside),
        List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append]
      exact Or.inr htail
  · apply mem_flat _ hac
    exact List.mem_flatMap.mpr ⟨c, hc, by simp only [ite_eq_right hd, List.mem_singleton]⟩

theorem orbit_injective {T : RootedMap} (d : T.Dart) {i j : ℕ}
    (hi : i < minimalPeriod T.face d) (hj : j < minimalPeriod T.face d)
    (h : (T.face ^ i) d = (T.face ^ j) d) : i = j := by
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp
    (by simpa only [Equiv.Perm.coe_pow] using h)

theorem face_pow_leftFace {T : RootedMap} (d : T.Dart) (i : ℕ) :
    T.leftFace ((T.face ^ i) d) = T.leftFace d :=
  Quotient.sound (Equiv.Perm.sameCycle_pow_right.mpr (.refl _ _)).symm

/-- Each new dart except the peeled dart itself still has its opposite on
the frontier after discovering the face. -/
theorem opposite_mem_after_discovery {m : BMap} {e : WithHoles m.toRootedMap}
    {c : List m.Dart} {d a : m.Dart} (hc : c ∈ e.holes) (hd : d ∈ c)
    (hnew : d ∉ e.sides) (ha : m.leftFace a = m.leftFace d) (hne : a ≠ d) :
    m.edge a ∈ (edgePeel e d).holes.flatten := by
  obtain ⟨k, hk, hka⟩ := exists_face_pow ha
  have hk0 : 0 < k := by
    by_contra! hh
    have heq : k = 0 := by omega
    rw [heq] at hka
    exact hne (by simpa using hka.symm)
  let l := minimalPeriod m.face d - 1
  apply replacement_mem hc hd
  rw [peelHole, ite_eq_right (show m.leftFace d ∉ e.faces from hnew)]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append]
  left
  apply List.mem_map.mpr
  refine ⟨l - k, List.mem_range.mpr (by dsimp [l]; omega), ?_⟩
  have heq : minimalPeriod m.face d - 1 - (l - k) = k := by dsimp [l]; omega
  rw [heq, hka]

/-- Every glued edge in the next state is old or is the very edge peeled. -/
theorem glued_after_peel_cases {m : BMap} {e : WithHoles m.toRootedMap} [Finite m.Dart]
    (h : Frontier e) {c : List m.Dart} {d a : m.Dart} (hc : c ∈ e.holes) (hd : d ∈ c)
    (ha : IsGlued (edgePeel e d) a) : a = d ∨ a = m.edge d ∨ IsGlued e a := by
  by_cases had : a = d
  · exact Or.inl had
  by_cases hae : a = m.edge d
  · exact Or.inr (Or.inl hae)
  right
  right
  have hs : a ∈ e.sides := by
    rcases (show m.leftFace a = m.leftFace d ∨ a ∈ e.sides from ha.1) with heq | hs
    · by_contra hns
      exact ha.2.2 (opposite_mem_after_discovery hc hd (fun t => hns (show m.leftFace a ∈ e.faces by rwa [heq])) heq had)
    · exact hs
  refine ⟨hs, fun hm => ha.2.1 (frontier_mem_after_peel h hm had hae), fun hm => ha.2.2 ?_⟩
  apply frontier_mem_after_peel h hm
  · exact fun he => hae (by rw [← he, m.edge_edge])
  · exact fun he => had (m.edge.injective he)

end GrowthFragmentationMartingales.InfBoltzmann
