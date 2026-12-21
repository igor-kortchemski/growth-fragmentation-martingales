/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P64.History

@[expose] public section

open Function Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.P64

open P63 UIPT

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

private theorem image_peel_of_edge (h : SideEmbedding e f) (hs : Valid s)
    {d : m.Dart} (hd : ∃ c ∈ s.holes, d ∈ c)
    (hsub : (edgePeel s d).faces ⊆ e.faces) (hedge : f (m.edge (m.edge d)) = u.edge (f (m.edge d))) :
    imageState f (edgePeel s d) = edgePeel (imageState f s) (across f d) := by
  let g := across f
  have hfd : f d = g d := by
    simpa only [m.edge_edge, g, across] using hedge
  have hge : g (m.edge d) = u.edge (g d) := by
    simp only [g, across, m.edge_edge, hfd]
  have hsub₀ : s.faces ⊆ e.faces := fun _ hx => hsub (Or.inr hx)
  have he : d ∈ e.sides := by
    exact hsub (Or.inl rfl)
  have hcond : d ∈ s.sides ↔ g d ∈ (imageState f s).sides := by
    rw [← hfd, h.image_mem_iff hsub₀ he]
  have hg {a b : m.Dart} (ha : m.edge a ∈ e.sides) (hb : m.edge b ∈ e.sides)
      (heq : g a = g b) : a = b := by
    exact m.edge.injective (h.inj ha hb (u.edge.injective heq))
  have hr {a : m.Dart} (ha : a ∈ s.holes.flatten) : m.edge a ∈ e.sides := by
    obtain ⟨c, hc, hac⟩ := List.mem_flatten.mp ha
    exact hsub₀ (hs.right_side c hc a hac)
  have hright : m.edge d ∈ e.sides := by
    obtain ⟨c, hc, hdc⟩ := hd
    exact hsub₀ (hs.right_side c hc d hdc)
  apply state_ext
  · change (s.holes.flatMap _).map (List.map g) = (s.holes.map (List.map g)).flatMap _
    rw [List.map_flatMap, List.flatMap_map]
    apply List.flatMap_congr
    intro c hc
    have hcd : g d ∈ c.map g ↔ d ∈ c := by
      constructor
      · intro hh
        obtain ⟨a, ha, heq⟩ := List.mem_map.mp hh
        exact hg (hr (List.mem_flatten.mpr ⟨c, hc, ha⟩)) hright heq ▸ ha
      · exact fun hh => List.mem_map.mpr ⟨d, hh, rfl⟩
    by_cases hdc : d ∈ c
    · rw [ite_eq_left hdc, ite_eq_left (hcd.mpr hdc), map_after g (fun b hb => hg
        (hr (List.mem_flatten.mpr ⟨c, hc, hb⟩)) hright)]
      let l := after d c
      have hl {a : m.Dart} (ha : a ∈ l) : a ∈ s.holes.flatten := by
        have hmem : a ∈ d :: after d c := List.mem_cons_of_mem _ ha
        rw [cons_after hdc, List.mem_rotate] at hmem
        exact List.mem_flatten.mpr ⟨c, hc, hmem⟩
      by_cases hds : m.leftFace d ∈ s.faces
      · have hds' : u.leftFace (g d) ∈ (imageState f s).faces := hcond.mp hds
        have hm : m.edge (m.edge d) ∈ e.sides := by simpa only [m.edge_edge] using he
        have ⟨ht, hb⟩ := map_chop g (m.edge d) l (fun a ha => hg (hr (hl ha)) hm)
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
  apply monotone_nat_of_le_succ
  intro n
  rw [EdgePeelingAlgorithm.explore]
  split
  · exact fun _ hx => Or.inr hx
  · exact le_rfl

private theorem finite_explore_sides (A : EdgePeelingAlgorithm) (m : BMap) (n : ℕ) :
    (A.explore m n).sides.Finite := by
  have hf (d : m.Dart) : {a | m.leftFace a = m.leftFace d}.Finite :=
    (m.face_finite d).subset fun _ ha => (Quotient.exact ha).symm
  induction n with
  | zero => exact hf (m.edge m.root)
  | succ n ih =>
    rw [EdgePeelingAlgorithm.explore]
    split
    · exact (hf _).union ih
    · exact ih

/-- A ball containing all sides of a terminal state, with one extra layer of
neighbors, transports the entire history. -/
theorem explore_ball_replay (A : EdgePeelingAlgorithm) {m u : BMap} {r n : ℕ}
    (hn : (A.explore m n).sides ⊆ near m.toRootedMap r)
    (F : BallIso (r + 1) m.toRootedMap u.toRootedMap) :
    ∀ k ≤ n, A.explore u k = imageState F.darts (A.explore m k) ∧
      WithHoles.IsIso F.darts (A.explore m k) (A.explore u k) := by
  have hn' {d : m.Dart} (hd : d ∈ (A.explore m n).sides) :
      d ∈ near m.toRootedMap (r + 1) := near_mono (Nat.le_succ r) (hn hd)
  have he {d : m.Dart} (hd : d ∈ near m.toRootedMap r) :
      F.darts (m.edge d) = u.edge (F.darts d) :=
    Proposition3Infinite.edge_map F (near_mono (Nat.le_succ r) hd) (edge_near_succ hd)
  have hf : SideEmbedding (A.explore m n) F.darts := by
    refine ⟨fun _ ha _ hb => F.bij.injOn (hn' ha) (hn' hb), ?_, ?_, fun _ hd => he (hn hd.1)⟩
    · rw [he (root_near _ _), F.root]
    · intro d hd
      change F.darts (m.vertex (m.edge d)) = u.vertex (u.edge (F.darts d))
      rw [F.vertex _ (edge_near_succ (hn hd)), he (hn hd)]
  have himage {k : ℕ} (hk : k ≤ n) :
      WithHoles.IsIso F.darts (A.explore m k) (imageState F.darts (A.explore m k)) := by
    have hsub := explore_faces_mono A m hk
    refine ⟨?_, hf.root, fun d hd => hf.face d (hsub hd), fun d hd _ => he (hn (hsub hd)), rfl⟩
    rw [hf.image_sides hsub]
    exact (hf.inj.mono (show (A.explore m k).sides ⊆ (A.explore m n).sides from fun _ hd => hsub hd)).bijOn_image
  intro k hk
  suffices hh : A.explore u k = imageState F.darts (A.explore m k) from
    ⟨hh, hh.symm ▸ himage hk⟩
  induction k with
  | zero =>
    exact (hf.image_start ((valid_of_edgeReachable (perimeter_pos m)
      (explore_reachable A m n)).external)).symm
  | succ k ih =>
    have hkn := Nat.le_of_succ_le hk
    have hr := ih hkn
    have hs := valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m k)
    have hnext := A.next_eq m u (A.explore m k) (A.explore u k) F.darts
      (explore_reachable A m k) (explore_reachable A u k) (hr.symm ▸ himage hkn)
    rw [EdgePeelingAlgorithm.explore, EdgePeelingAlgorithm.explore, hnext]
    cases hd : A.next m (A.explore m k) with
    | none => exact hr
    | some d =>
      have hmem := A.mem_hole _ _ _ hd
      simp only [Option.map_some]
      rw [hr]
      have hstate : A.explore m (k + 1) = edgePeel (A.explore m k) d := by
        rw [EdgePeelingAlgorithm.explore, hd]
      have hsub : (edgePeel (A.explore m k) d).faces ⊆ (A.explore m n).faces :=
        hstate ▸ explore_faces_mono A m hk
      obtain ⟨c, hc, hdc⟩ := hmem
      exact (image_peel_of_edge hf hs ⟨c, hc, hdc⟩ hsub
        (he (hn (explore_faces_mono A m hkn (hs.right_side c hc d hdc))))).symm

/-- For any bipartite map and any fixed time there is a ball that determines
its exploration state. -/
theorem exists_radius_explore_same (A : EdgePeelingAlgorithm) (m : BMap) (n : ℕ) :
    ∃ r, ∀ u : BMap, m.toRootedMap.AgreeUpTo r u.toRootedMap →
      (A.explore m n).Same (A.explore u n) := by
  let s := (finite_explore_sides A m n).toFinset
  let r := s.sup fun d => m.graph.dist (m.origin m.root) (m.origin d)
  have hn : (A.explore m n).sides ⊆ near m.toRootedMap r := by
    intro d hd
    exact Finset.le_sup (f := fun a => m.graph.dist (m.origin m.root) (m.origin a))
      ((finite_explore_sides A m n).mem_toFinset.mpr hd)
  refine ⟨r + 1, fun u hu => ?_⟩
  obtain ⟨F⟩ := BallIso.nonempty_iff.mpr hu
  exact ⟨F.darts, (explore_ball_replay A hn F n le_rfl).2⟩

end GrowthFragmentationMartingales.P64
