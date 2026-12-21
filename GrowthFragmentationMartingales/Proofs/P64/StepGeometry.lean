/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.Frontier
public import GrowthFragmentationMartingales.Proofs.P63.ReplayBase

public section

open Set Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.P64

variable {m : BMap} {e : WithHoles m.toRootedMap}

/-- Cutting at a dart preserves membership of every other dart in one of the
two surviving arcs. -/
private theorem mem_chop {α : Type*} {a b : α} {l : List α}
    (hb : b ∈ l) (hne : b ≠ a) :
    b ∈ l.takeWhile (fun x => decide (x ≠ a)) ∨
      b ∈ (l.dropWhile (fun x => decide (x ≠ a))).drop 1 := by
  induction l with
  | nil => simp at hb
  | cons x xs ih =>
    by_cases h : x = a
    · subst x
      rw [List.dropWhile_cons_of_neg (by simp)]
      exact Or.inr ((List.mem_cons.mp hb).resolve_left hne)
    · have hp : (fun y : α => decide (y ≠ a)) x = true := by simp [h]
      rw [List.takeWhile_cons_of_pos (p := fun y => decide (y ≠ a)) hp,
        List.dropWhile_cons_of_pos (p := fun y => decide (y ≠ a)) hp]
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl List.mem_cons_self
      · exact (ih hb).imp_left (List.mem_cons_of_mem _)

private theorem persists_on_frontier {d a : m.Dart}
    (ha : a ∈ e.holes.flatten) (had : a ≠ d) (hae : a ≠ m.edge d) :
    a ∈ (edgePeel e d).holes.flatten := by
  obtain ⟨c, hc, hac⟩ := List.mem_flatten.mp ha
  by_cases hd : d ∈ c
  · have hcons : a ∈ d :: after d c := by rwa [cons_after hd, List.mem_rotate]
    have hafter := (List.mem_cons.mp hcons).resolve_left had
    have hkeep : a ∈ (peelHole e.faces d (after d c)).flatten := by
      unfold peelHole
      split
      · rcases mem_chop hafter hae with h | h
        · exact List.mem_flatten.mpr ⟨_, List.mem_filter.mpr
            ⟨by simp, decide_eq_true (List.ne_nil_of_mem h)⟩, h⟩
        · exact List.mem_flatten.mpr ⟨_, List.mem_filter.mpr
            ⟨by simp, decide_eq_true (List.ne_nil_of_mem h)⟩, h⟩
      · simp [hafter]
    obtain ⟨b, hb, hab⟩ := List.mem_flatten.mp hkeep
    exact List.mem_flatten.mpr ⟨b, List.mem_flatMap.mpr
      ⟨c, hc, by simpa only [ite_eq_left hd] using hb⟩, hab⟩
  · exact List.mem_flatten.mpr ⟨c, List.mem_flatMap.mpr ⟨c, hc, by simp [hd]⟩, hac⟩

private theorem opposite_on_discovery {d a : m.Dart} (hd : ∃ c ∈ e.holes, d ∈ c)
    (hf : m.leftFace d ∉ e.faces) (ha : m.leftFace a = m.leftFace d) (had : a ≠ d) :
    m.edge a ∈ (edgePeel e d).holes.flatten := by
  obtain ⟨c, hc, hdc⟩ := hd
  obtain ⟨k, hk, hka⟩ := P63.exists_face_pow ha
  have hk₀ : k ≠ 0 := by
    intro he
    subst k
    exact had (by simpa only [pow_zero, Equiv.Perm.one_apply] using hka.symm)
  let b := (List.range (minimalPeriod m.face d - 1)).map
    (fun i => m.edge ((m.face ^ (minimalPeriod m.face d - 1 - i)) d)) ++ after d c
  have hb : b ∈ (edgePeel e d).holes := List.mem_flatMap.mpr
    ⟨c, hc, by simp [hdc, peelHole, hf, b]⟩
  refine List.mem_flatten.mpr ⟨b, hb, List.mem_append_left _ ?_⟩
  refine List.mem_map.mpr ⟨minimalPeriod m.face d - 1 - k, List.mem_range.mpr (by omega), ?_⟩
  rw [show minimalPeriod m.face d - 1 - (minimalPeriod m.face d - 1 - k) = k by omega, hka]

/-- Every dart glued by the step that was previously on a boundary belongs
to the peeled edge. -/
theorem isGlued_of_peel_of_ne {d a : m.Dart} (hd : ∃ c ∈ e.holes, d ∈ c)
    (ha : P63.IsGlued (edgePeel e d) a) (had : a ≠ d) (hae : a ≠ m.edge d) :
    P63.IsGlued e a := by
  have hside : a ∈ e.sides := by
    by_contra hn
    have heq : m.leftFace a = m.leftFace d := (mem_insert_iff.mp ha.1).resolve_right hn
    exact ha.2.2 (opposite_on_discovery hd (heq ▸ hn) heq had)
  refine ⟨hside, fun hm => ha.2.1 (persists_on_frontier hm had hae), fun hm => ?_⟩
  apply ha.2.2 (persists_on_frontier hm _ _)
  · intro h
    exact hae (by rw [← h, m.edge_edge])
  · exact fun h => had (m.edge.injective h)

/-- Peeling can reveal at most the two endpoints of the peeled edge as new
internal vertices. -/
theorem internalVertices_peel_le {d : m.Dart} (hd : ∃ c ∈ e.holes, d ∈ c) [Finite m.Dart] :
    internalVertices (edgePeel e d) ≤ internalVertices e + 2 := by
  let V := internalVertexSet e
  have hsub : internalVertexSet (edgePeel e d) ⊆ insert (m.origin d) (insert (m.origin (m.edge d)) V) := by
    intro v hv
    by_cases h₁ : v = m.origin d
    · exact Or.inl h₁
    by_cases h₂ : v = m.origin (m.edge d)
    · exact Or.inr (Or.inl h₂)
    refine Or.inr (Or.inr fun a ha => ?_)
    obtain ⟨hside, hh⟩ := hv a ha
    have hgl : P63.IsGlued (edgePeel e d) a := ⟨hside, fun h => by
      obtain ⟨c, hc, hm⟩ := List.mem_flatten.mp h
      exact (hh c hc).1 hm, fun h => by
      obtain ⟨c, hc, hm⟩ := List.mem_flatten.mp h
      exact (hh c hc).2 hm⟩
    obtain ⟨hside, h₁', h₂'⟩ := isGlued_of_peel_of_ne hd hgl
      (fun he => h₁ (he ▸ ha.symm)) (fun he => h₂ (he ▸ ha.symm))
    exact ⟨hside, fun c hc => ⟨fun hm => h₁' (List.mem_flatten.mpr ⟨c, hc, hm⟩),
      fun hm => h₂' (List.mem_flatten.mpr ⟨c, hc, hm⟩)⟩⟩
  let : Finite m.Vertex := inferInstanceAs (Finite (Quotient _))
  exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_insert_le _ _).trans
    (Nat.add_le_add_right (Set.ncard_insert_le _ _) 1))

private theorem holes_peel_at (h : P63.Frontier e) {d : m.Dart}
    {p r : List (List m.Dart)} {c : List m.Dart}
    (hr : e.holes = p ++ c :: r) (hdc : d ∈ c) :
    (edgePeel e d).holes = p ++ peelHole e.faces d (after d c) ++ r := by
  have hdis : (p.flatten ++ c ++ r.flatten).Nodup := by
    simpa only [hr, List.flatten_append, List.flatten_cons, List.append_assoc] using h.nodup
  have hpc : d ∉ p.flatten := fun hm =>
    (List.nodup_append'.mp (List.nodup_append'.mp hdis).1).2.2 hm hdc
  have hrc : d ∉ r.flatten := fun hm =>
    (List.nodup_append'.mp hdis).2.2 (List.mem_append_right _ hdc) hm
  have hun (l : List (List m.Dart)) (hl : d ∉ l.flatten) :
      l.flatMap (fun b => if d ∈ b then peelHole e.faces d (after d b) else [b]) = l := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      have ha : d ∉ a := fun hm => hl (List.mem_append_left _ hm)
      have hl' : d ∉ l.flatten := fun hm => hl (List.mem_append_right _ hm)
      simp only [List.flatMap_cons, ite_eq_right ha, ih hl', List.singleton_append]
  change e.holes.flatMap _ = _
  rw [hr, List.flatMap_append, List.flatMap_cons, hun p hpc, hun r hrc, ite_eq_left hdc,
    List.append_assoc]

/-- A discovery replaces one hole by one hole and a gluing gives at most two. -/
theorem holes_length_peel_le (h : P63.Frontier e) {d : m.Dart}
    (hd : ∃ c ∈ e.holes, d ∈ c) :
    (edgePeel e d).holes.length ≤ e.holes.length + 1 := by
  obtain ⟨c, hc, hdc⟩ := hd
  obtain ⟨p, r, hr⟩ := List.append_of_mem hc
  rw [holes_peel_at h hr hdc, hr]
  have hlen : (peelHole e.faces d (after d c)).length ≤ 2 := by
    unfold peelHole
    split
    · exact List.length_filter_le _ _
    · simp
  simp only [List.length_append, List.length_cons]
  omega

/-- The selected hole is the only one that can produce a boundary longer
than the previous bound. Discovery replaces it by one boundary. -/
theorem long_holes_peel_count_le_one (h : P63.Frontier e) {d : m.Dart}
    {B : ℕ} (hB : ∀ c ∈ e.holes, c.length ≤ B) :
    ((edgePeel e d).holes.filter (fun c => decide (B < c.length))).length ≤ 1 := by
  by_cases hd : ∃ c ∈ e.holes, d ∈ c
  · obtain ⟨c, hc, hdc⟩ := hd
    obtain ⟨p, r, hr⟩ := List.append_of_mem hc
    have hnew := holes_peel_at h hr hdc
    have hnil (l : List (List m.Dart)) (hl : ∀ a ∈ l, a.length ≤ B) :
        l.filter (fun a => decide (B < a.length)) = [] := by
      rw [List.filter_eq_nil_iff]
      exact fun a ha => by simp [Nat.not_lt.mpr (hl a ha)]
    have hp := hnil p (fun a ha => hB a (by rw [hr]; exact List.mem_append_left _ ha))
    have hr' := hnil r (fun a ha => hB a (by
      rw [hr]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ ha)))
    rw [hnew, List.filter_append, List.filter_append, hp, hr', List.nil_append, List.append_nil]
    unfold peelHole
    split
    · have hlen : (after d c).length ≤ B := by
        have h := congrArg List.length (cons_after hdc)
        simp only [List.length_cons, List.length_rotate] at h
        exact (Nat.le_of_succ_le (by simpa only [Nat.succ_eq_add_one] using h.le)).trans (hB c hc)
      have hb (l : List m.Dart) (hl : l ∈
          [(after d c).takeWhile (fun x => decide (x ≠ m.edge d)),
           ((after d c).dropWhile (fun x => decide (x ≠ m.edge d))).drop 1].filter (· ≠ [])) :
          l.length ≤ B := by
        rcases List.mem_cons.mp (List.mem_filter.mp hl).1 with rfl | hl
        · have hs := congrArg List.length (List.takeWhile_append_dropWhile
            (p := fun a => decide (a ≠ m.edge d)) (l := after d c))
          rw [List.length_append] at hs
          exact (Nat.le.intro hs).trans hlen
        · have hl := List.mem_singleton.mp hl
          rw [hl]
          rw [List.length_drop]
          exact (Nat.sub_le _ _).trans ((List.length_dropWhile_le _ _).trans hlen)
      rw [hnil _ hb]
      exact Nat.zero_le _
    · exact (List.length_filter_le _ _).trans_eq rfl
  · have hh : (edgePeel e d).holes = e.holes := by
      change e.holes.flatMap _ = _
      calc
        _ = e.holes.flatMap (fun c => [c]) := by
          apply List.flatMap_congr
          intro c hc
          rw [ite_eq_right (fun hdc => hd ⟨c, hc, hdc⟩)]
        _ = _ := by simp
    rw [hh, List.filter_eq_nil_iff.mpr (fun c hc => by simp [Nat.not_lt.mpr (hB c hc)])]
    exact Nat.zero_le _

/-- Bounds for the next explored state, including the case where the
algorithm elects to stop. -/
theorem explore_succ_profile_bounds (A : EdgePeelingAlgorithm) (m : BMap) [Finite m.Dart]
    (n B : ℕ) (hB : ∀ c ∈ (A.explore m n).holes, c.length ≤ B) :
    internalVertices (A.explore m (n + 1)) ≤ internalVertices (A.explore m n) + 2 ∧
    (A.explore m (n + 1)).holes.length ≤ (A.explore m n).holes.length + 1 ∧
    ((A.explore m (n + 1)).holes.filter (fun c => decide (B < c.length))).length ≤ 1 := by
  rw [EdgePeelingAlgorithm.explore]
  split
  · rename_i d hd
    have h := P63.frontier_of_reachable (P63.perimeter_pos m) (P63.explore_reachable A m n)
    exact ⟨internalVertices_peel_le (A.mem_hole _ _ _ hd),
      holes_length_peel_le h (A.mem_hole _ _ _ hd), long_holes_peel_count_le_one h hB⟩
  · have he : ((A.explore m n).holes.filter (fun c => decide (B < c.length))) = [] :=
      List.filter_eq_nil_iff.mpr fun c hc => by simp [Nat.not_lt.mpr (hB c hc)]
    exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, by simp [he]⟩

end GrowthFragmentationMartingales.P64
