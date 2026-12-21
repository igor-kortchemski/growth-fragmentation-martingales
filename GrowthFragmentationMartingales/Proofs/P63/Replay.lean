/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.ReplayBase

@[expose] public section

open Function Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.P63

variable {m u : BMap} {e s : WithHoles m.toRootedMap} {f : m.Dart → u.Dart}

private theorem map_idxOf {α β : Type*} (g : α → β) (a : α) (l : List α)
    (hg : ∀ b ∈ l, g b = g a → b = a) : (l.map g).idxOf (g a) = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hg' : ∀ b ∈ l, g b = g a → b = a :=
      fun x hx => hg x (List.mem_cons_of_mem _ hx)
    by_cases hba : b = a
    · subst b
      simp
    · have hga : g b ≠ g a := fun h => hba (hg b List.mem_cons_self h)
      rw [List.map_cons, List.idxOf_cons_ne _ hga, List.idxOf_cons_ne _ hba, ih hg']

private theorem map_after {T V : RootedMap} (g : T.Dart → V.Dart)
    {d : T.Dart} {l : List T.Dart} (hg : ∀ b ∈ l, g b = g d → b = d) :
    after (g d) (l.map g) = (after d l).map g := by
  simp only [after, map_idxOf g d l hg, ← List.map_rotate, ← List.map_tail]

private theorem map_chop {α β : Type*} (g : α → β) (a : α) (l : List α)
    (hg : ∀ b ∈ l, g b = g a → b = a) :
    ((l.map g).takeWhile (fun x => decide (x ≠ g a))) =
        (l.takeWhile (fun x => decide (x ≠ a))).map g ∧
      ((l.map g).dropWhile (fun x => decide (x ≠ g a))) =
        (l.dropWhile (fun x => decide (x ≠ a))).map g := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons b l ih =>
    have hg' : ∀ b ∈ l, g b = g a → b = a :=
      fun x hx => hg x (List.mem_cons_of_mem _ hx)
    by_cases hba : b = a
    · subst b
      simp
    · have hga : g b ≠ g a := fun h => hba (hg b List.mem_cons_self h)
      have hp : (fun x => decide (x ≠ a)) b := by simp [hba]
      have hp' : (fun x => decide (x ≠ g a)) (g b) := by simp [hga]
      obtain ⟨ht, hd⟩ := ih hg'
      simp only [List.map_cons, List.takeWhile_cons_of_pos (p := fun x => decide (x ≠ a)) hp,
        List.takeWhile_cons_of_pos (p := fun x => decide (x ≠ g a)) hp',
        List.dropWhile_cons_of_pos (p := fun x => decide (x ≠ a)) hp,
        List.dropWhile_cons_of_pos (p := fun x => decide (x ≠ g a)) hp', ht, hd, and_self]

private theorem map_filter_nonempty {α β : Type*} (g : α → β) (l : List (List α)) :
    (l.filter (· ≠ [])).map (List.map g) = (l.map (List.map g)).filter (· ≠ []) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a = []
    · simpa [ha] using ih
    · simpa [ha] using congrArg (List.map g a :: ·) ih

theorem SideEmbedding.image_peel [Finite m.Dart] (h : SideEmbedding e f) (hs : Frontier s)
    {d : m.Dart} (hd : ∃ c ∈ s.holes, d ∈ c)
    (hsub : (edgePeel s d).faces ⊆ e.faces) (hgl : IsGlued e (m.edge d)) :
    imageState f (edgePeel s d) = edgePeel (imageState f s) (across f d) := by
  let g := across f
  have hfd : f d = g d := by
    have hh := h.edge _ hgl
    simpa only [m.edge_edge, g, across] using hh
  have hge : g (m.edge d) = u.edge (g d) := by
    simp only [g, across, m.edge_edge, hfd]
  have hsub₀ : s.faces ⊆ e.faces := fun _ hx => hsub (Or.inr hx)
  have he : d ∈ e.sides := by
    exact hsub (Or.inl rfl)
  have hcond : d ∈ s.sides ↔ g d ∈ (imageState f s).sides := by
    rw [← hfd, h.image_mem_iff hsub₀ he]
  have hg {a b : m.Dart} (ha : a ∈ s.holes.flatten) (hb : b ∈ s.holes.flatten)
      (heq : g a = g b) : a = b := by
    have hr {d : m.Dart} (hd : d ∈ s.holes.flatten) : m.edge d ∈ e.sides := by
      obtain ⟨c, hc, hcd⟩ := List.mem_flatten.mp hd
      exact hsub₀ (hs.valid.right_side c hc d hcd)
    exact m.edge.injective (h.inj (hr ha) (hr hb) (u.edge.injective heq))
  have hdflat : d ∈ s.holes.flatten := by
    obtain ⟨c, hc, hd⟩ := hd
    exact List.mem_flatten.mpr ⟨c, hc, hd⟩
  apply state_ext
  · change (s.holes.flatMap _).map (List.map g) = (s.holes.map (List.map g)).flatMap _
    rw [List.map_flatMap, List.flatMap_map]
    apply List.flatMap_congr
    intro c hc
    have hcd : g d ∈ c.map g ↔ d ∈ c := by
      constructor
      · intro hh
        obtain ⟨a, ha, heq⟩ := List.mem_map.mp hh
        exact hg (List.mem_flatten.mpr ⟨c, hc, ha⟩) hdflat heq ▸ ha
      · exact fun hh => List.mem_map.mpr ⟨d, hh, rfl⟩
    by_cases hdc : d ∈ c
    · rw [ite_eq_left hdc, ite_eq_left (hcd.mpr hdc), map_after g (fun b hb => hg
        (List.mem_flatten.mpr ⟨c, hc, hb⟩) hdflat)]
      let l := after d c
      have hl {a : m.Dart} (ha : a ∈ l) : a ∈ s.holes.flatten := by
        have hmem : a ∈ d :: after d c := List.mem_cons_of_mem _ ha
        rw [cons_after hdc, List.mem_rotate] at hmem
        exact List.mem_flatten.mpr ⟨c, hc, hmem⟩
      by_cases hds : m.leftFace d ∈ s.faces
      · have hds' : u.leftFace (g d) ∈ (imageState f s).faces := hcond.mp hds
        have hm : m.edge d ∈ s.holes.flatten :=
          List.mem_flatten.mpr ⟨c, hc, hs.opposite_mem hc hdc hds⟩
        have ⟨ht, hb⟩ := map_chop g (m.edge d) l (fun a ha => hg (hl ha) hm)
        change (peelHole s.faces d l).map (List.map g) =
          peelHole (imageState f s).faces (g d) (l.map g)
        simp only [peelHole, ite_eq_left hds, ite_eq_left hds', ← hge,
          map_filter_nonempty, ht, hb, List.map_drop, List.map_cons, List.map_nil]
      · have hds' : u.leftFace (g d) ∉ (imageState f s).faces := hcond.not.mp hds
        change (peelHole s.faces d l).map (List.map g) =
          peelHole (imageState f s).faces (g d) (l.map g)
        have hmap (j : ℕ) : g (m.edge ((m.face ^ j) d)) = u.edge ((u.face ^ j) (g d)) := by
          change u.edge (f (m.edge (m.edge ((m.face ^ j) d)))) = _
          rw [m.edge_edge, h.map_face_pow he, hfd]
        simp only [peelHole, ite_eq_right hds, ite_eq_right hds', List.map_cons, List.map_nil,
          List.map_append, h.period he, hfd, List.map_map, comp_def, hmap]
    · have hdc' : g d ∉ c.map g := hcd.not.mpr hdc
      rw [ite_eq_right hdc]
      change [c].map (List.map g) = (if g d ∈ c.map g then
        peelHole (imageState f s).faces (g d) (after (g d) (c.map g)) else [c.map g])
      simp only [ite_eq_right hdc', List.map_cons, List.map_nil]

  · ext F
    change (∃ a ∈ (edgePeel s d).sides, u.leftFace (f a) = F) ↔
      F ∈ insert (u.leftFace (g d)) (imageState f s).faces
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases Set.mem_insert_iff.mp ha with ha | ha
      · obtain ⟨n, _, hn⟩ := exists_face_pow ha
        rw [← hn, h.map_face_pow he, hfd, show u.leftFace ((u.face ^ n) (g d)) = u.leftFace (g d) from
          Quotient.sound (Equiv.Perm.sameCycle_pow_right.mpr (.refl _ _)).symm]
        exact Set.mem_insert _ _
      · exact Or.inr ⟨a, ha, rfl⟩
    · rintro (rfl | ⟨a, ha, ha'⟩)
      · exact ⟨d, Or.inl rfl, congrArg u.leftFace hfd⟩
      · exact ⟨a, Or.inr ha, ha'⟩

private theorem explore_faces_mono (A : EdgePeelingAlgorithm) (m : BMap) :
    Monotone fun n => (A.explore m n).faces := by
  refine monotone_nat_of_le_succ (fun n => ?_)
  rw [EdgePeelingAlgorithm.explore]
  split
  · exact fun _ hx => Or.inr hx
  · exact le_rfl

/-- An explored-side embedding into a completion replays the reference
history under the same deterministic peeling algorithm. -/
theorem replay_image [Finite m.Dart] (A : EdgePeelingAlgorithm)
    (hp : 0 < m.perimeter) {n : ℕ} (h : SideEmbedding (A.explore m n) f) :
    ∀ k ≤ n, A.explore u k = imageState f (A.explore m k) := by
  intro k hk
  induction k with
  | zero =>
    rw [EdgePeelingAlgorithm.explore, EdgePeelingAlgorithm.explore]
    exact (h.image_start ((valid_of_edgeReachable hp (explore_reachable A m n)).external)).symm
  | succ k ih =>
    have hkn := Nat.le_of_succ_le hk
    have hr := ih hkn
    have hs := frontier_of_reachable hp (explore_reachable A m k)
    have hgl := explore_isGlued_mono hp A hkn
    have hf := h.image_iso (explore_faces_mono A m hkn) hgl hs
    have hnext := A.next_eq m u (A.explore m k) (A.explore u k) f
      (explore_reachable A m k) (explore_reachable A u k) (hr.symm ▸ hf)
    rw [EdgePeelingAlgorithm.explore, EdgePeelingAlgorithm.explore, hnext]
    cases he : A.next m (A.explore m k) with
    | none => exact hr
    | some d =>
      have hd := A.mem_hole m _ _ he
      simp only [Option.map_some]
      rw [hr]
      have hstate : A.explore m (k + 1) = edgePeel (A.explore m k) d := by
        rw [EdgePeelingAlgorithm.explore, he]
      have hsub : (edgePeel (A.explore m k) d).faces ⊆ (A.explore m n).faces := by
        rw [← hstate]
        exact explore_faces_mono A m hk
      have hgl' : IsGlued (A.explore m n) (m.edge d) := by
        refine explore_isGlued_mono hp A hk _ ?_
        rw [hstate]
        exact hs.peeled_glued hd
      exact (h.image_peel hs hd hsub hgl').symm

end GrowthFragmentationMartingales.P63
