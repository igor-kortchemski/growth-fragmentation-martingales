/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.FrontierOrder

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2

namespace GrowthFragmentationMartingales.T68

theorem dualGraph_reachable (m : RootedMap) (f : m.Face) :
    (dualGraph m).Reachable m.externalFace f := by
  have hedge (d : m.Dart) :
      (dualGraph m).Reachable (m.leftFace d) (m.leftFace (m.edge d)) := by
    by_cases h : m.leftFace d = m.leftFace (m.edge d)
    · rw [← h]
    · apply SimpleGraph.Adj.reachable
      exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨h, Or.inl ⟨d, rfl, rfl⟩⟩
  refine Quotient.inductionOn f fun d => ?_
  change (dualGraph m).Reachable m.externalFace (m.leftFace d)
  refine dart_induction (a := m.edge m.root) (P := fun x =>
    (dualGraph m).Reachable m.externalFace (m.leftFace x)) .rfl ?_ ?_ d
  · intro x hx
    exact hx.trans (hedge x)
  · intro x hx
    simpa only [leftFace_face] using hx

theorem faceHeight_eq_zero (m : RootedMap) (f : m.Face) :
    faceHeight m f = 0 ↔ f = m.externalFace := by
  rw [faceHeight, (dualGraph_reachable m f).dist_eq_zero_iff, eq_comm]

/-- The height changes by at most one across an edge. -/
theorem faceHeight_edge_le (m : RootedMap) (d : m.Dart) :
    faceHeight m (m.leftFace d) ≤ faceHeight m (m.leftFace (m.edge d)) + 1 := by
  by_cases h : m.leftFace d = m.leftFace (m.edge d)
  · rw [h]
    omega
  · have hAdj : (dualGraph m).Adj (m.leftFace d) (m.leftFace (m.edge d)) :=
      (SimpleGraph.fromRel_adj _ _ _).mpr ⟨h, Or.inl ⟨d, rfl, rfl⟩⟩
    obtain h | h | h := hAdj.symm.diff_dist_adj (u := m.externalFace) <;>
      unfold faceHeight <;> omega

/-- A history truncated at layer `r` peels darts of minimum frontier height, provided
that height is strictly below `r`. The geometric result is independent of the choice among
minimum-height darts. -/
inductive LayerReachable (m : BMap) (r : ℕ) : WithHoles m.toRootedMap → Prop
  | start : LayerReachable m r (WithHoles.start m.toRootedMap)
  | peel {e : WithHoles m.toRootedMap} {d : m.Dart} :
      LayerReachable m r e → (∃ c ∈ e.holes, d ∈ c) →
      faceHeight m.toRootedMap (m.leftFace (m.edge d)) < r →
      (∀ c ∈ e.holes, ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge d)) ≤
        faceHeight m.toRootedMap (m.leftFace (m.edge a))) →
      LayerReachable m r (edgePeel e d)

theorem LayerReachable.edgeReachable {m : BMap} {r : ℕ} {e : WithHoles m.toRootedMap}
    (h : LayerReachable m r e) : EdgeReachable e := by
  induction h with
  | start => exact .start
  | peel _ hd _ _ ih => exact .peel _ _ ih hd

theorem LayerReachable.faces_subset {m : BMap} {r : ℕ} {e : WithHoles m.toRootedMap}
    (h : LayerReachable m r e) : e.faces ⊆ {f | faceHeight m.toRootedMap f ≤ r} := by
  induction h with
  | start =>
    rintro f (rfl : f = m.externalFace)
    change faceHeight m.toRootedMap m.externalFace ≤ r
    rw [(faceHeight_eq_zero _ _).2 rfl]
    exact Nat.zero_le _
  | @peel e d _ _ hd _ ih =>
    intro f hf
    rcases Set.mem_insert_iff.mp hf with rfl | hf
    · exact (faceHeight_edge_le m.toRootedMap d).trans (by omega)
    · exact ih hf

/-- A valid frontier with no darts below height `r` has already reached
every face of height at most `r`. -/
theorem faces_subset_of_frontier_height {m : BMap} {r : ℕ} {e : WithHoles m.toRootedMap}
    (hv : Valid e)
    (hstop : ∀ c ∈ e.holes, ∀ d ∈ c, r ≤ faceHeight m.toRootedMap (m.leftFace (m.edge d))) :
    {f | faceHeight m.toRootedMap f ≤ r} ⊆ e.faces := by
  have step {u v : m.Face} (ha : (dualGraph m.toRootedMap).Adj u v)
      (hu : u ∈ e.faces) (hsmall : faceHeight m.toRootedMap u < r) : v ∈ e.faces := by
    obtain ⟨d, hdu, hdv⟩ : ∃ d : m.Dart, m.leftFace (m.edge d) = u ∧ m.leftFace d = v := by
      rcases ((SimpleGraph.fromRel_adj _ _ _).mp ha).2 with ⟨d, h₁, h₂⟩ | ⟨d, h₁, h₂⟩
      · exact ⟨m.edge d, by simpa only [m.edge_edge] using h₁, h₂⟩
      · exact ⟨d, h₂, h₁⟩
    by_contra hv'
    obtain ⟨c, hc, hdc⟩ := hv.frontier d (show m.leftFace (m.edge d) ∈ e.faces from hdu ▸ hu)
      (show m.leftFace d ∉ e.faces from hdv ▸ hv')
    exact (not_lt_of_ge (hdu ▸ hstop c hc d hdc)) hsmall
  have walk {u v : m.Face} (p : (dualGraph m.toRootedMap).Walk u v)
      (hu : u = m.externalFace) (hl : p.length ≤ r) : v ∈ e.faces := by
    induction p using SimpleGraph.Walk.concatRec with
    | Hnil => simpa only [hu] using hv.external
    | Hconcat p ha ih =>
      rw [SimpleGraph.Walk.length_concat] at hl
      apply step ha (ih hu (by omega))
      have hd := SimpleGraph.dist_le p
      have hlen : p.length < r := by omega
      change (dualGraph m.toRootedMap).dist m.externalFace _ < r
      exact (congrArg (fun x => (dualGraph m.toRootedMap).dist x _) hu.symm).trans_lt
        (lt_of_le_of_lt hd hlen)
  intro f hf
  obtain ⟨p, hp⟩ := (dualGraph_reachable _ f).exists_walk_length_eq_dist
  exact walk p rfl (hp.trans_le hf)

/-- A discovery made at the minimum frontier height reveals a face in the
next layer. -/
theorem faceHeight_discovery {m : BMap} {e : WithHoles m.toRootedMap} {d : m.Dart}
    (he : EdgeReachable e) (hnew : m.leftFace d ∉ e.faces)
    (hmin : ∀ c ∈ e.holes, ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge d)) ≤
      faceHeight m.toRootedMap (m.leftFace (m.edge a))) :
    faceHeight m.toRootedMap (m.leftFace d) =
      faceHeight m.toRootedMap (m.leftFace (m.edge d)) + 1 := by
  refine le_antisymm (faceHeight_edge_le _ d) (Nat.succ_le_of_lt ?_)
  by_contra! hle
  exact hnew (faces_subset_of_frontier_height
    (P63.valid_of_edgeReachable (P63.perimeter_pos m) he) hmin hle)

theorem LayerReachable.faces_eq {m : BMap} {r : ℕ} {e : WithHoles m.toRootedMap}
    (h : LayerReachable m r e)
    (hstop : ∀ c ∈ e.holes, ∀ d ∈ c, r ≤ faceHeight m.toRootedMap (m.leftFace (m.edge d))) :
    e.faces = {f | faceHeight m.toRootedMap f ≤ r} :=
  Set.Subset.antisymm h.faces_subset (faces_subset_of_frontier_height
    (P63.valid_of_edgeReachable (P63.perimeter_pos m) h.edgeReachable) hstop)

private theorem dualBallNext_zero (m : BMap) {d : m.Dart} (hd : IsDualBallDart m.toRootedMap 0 d) :
    dualBallNext m.toRootedMap 0 d = m.vertex.symm (m.edge d) := by
  classical
  have hd' : d ∈ m.boundary := (boundary_mem (P63.perimeter_pos m) d).2
    ((faceHeight_eq_zero _ _).mp hd.1)
  obtain ⟨k, rfl⟩ := (mem_boundary_iff (P63.perimeter_pos m)).mp hd'
  have h1 : IsDualBallDart m.toRootedMap 0
      ((m.vertex.symm ^ (1 : ℕ)) (m.edge (contour m.toRootedMap k))) := by
    rw [pow_one]
    rw [← show contour m.toRootedMap (k + 1) = m.vertex.symm (m.edge
      (contour m.toRootedMap k)) from Function.iterate_succ_apply' ..]
    exact ⟨(faceHeight_eq_zero _ _).mpr (external_edge_contour (P63.perimeter_pos m) _),
      Nat.zero_le _⟩
  have hex : ∃ n, 1 ≤ n ∧ IsDualBallDart m.toRootedMap 0
      ((m.vertex.symm ^ n) (m.edge (contour m.toRootedMap k))) := ⟨1, le_rfl, h1⟩
  have hn := le_antisymm (Nat.find_min' hex ⟨le_rfl, h1⟩) (Nat.find_spec hex).1
  unfold dualBallNext
  rw [dite_eq_left hex, hn, pow_one]

/-- At height zero the frozen cycles are the initial peeling boundary, including when
both sides of an edge are incident to the root face. -/
theorem dualBallCycles_zero (m : BMap) :
    dualBallCycles m.toRootedMap 0 = {{d | d ∈ m.boundary}} := by
  let next := dualBallNext m.toRootedMap 0
  have hD (k : ℕ) : IsDualBallDart m.toRootedMap 0 (contour m.toRootedMap k) :=
    ⟨(faceHeight_eq_zero _ _).2 (external_edge_contour (P63.perimeter_pos m) k), Nat.zero_le _⟩
  have hi (j k : ℕ) : next^[k] (contour m.toRootedMap j) = contour m.toRootedMap (j + k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      dsimp only [next]
      rw [dualBallNext_zero m (hD _), Nat.add_succ]
      unfold contour
      exact (Function.iterate_succ_apply' (fun d => m.vertex.symm (m.edge d))
        (j + k) m.root).symm
  have horbit (j : ℕ) : {e | ∃ k : ℕ, next^[k] (contour m.toRootedMap j) = e} =
      {d | d ∈ m.boundary} := by
    ext d
    constructor
    · rintro ⟨k, rfl⟩
      rw [hi]
      exact (mem_boundary_iff (P63.perimeter_pos m)).2 ⟨_, rfl⟩
    · intro hd
      obtain ⟨k, rfl⟩ := (mem_boundary_iff (P63.perimeter_pos m)).1 hd
      refine ⟨k + j * m.perimeter - j, (hi _ _).trans ?_⟩
      have hj : j ≤ k + j * m.perimeter :=
        (Nat.le_mul_of_pos_right _ (P63.perimeter_pos m)).trans (Nat.le_add_left _ _)
      rw [show j + (k + j * m.perimeter - j) = k + j * m.perimeter by omega]
      clear hj
      induction j with
      | zero => simp
      | succ j ih => rw [Nat.succ_mul, ← Nat.add_assoc, contour_add_perimeter (P63.perimeter_pos m), ih]
  ext c
  constructor
  · rintro ⟨d, hd, rfl⟩
    have hm := (boundary_mem (P63.perimeter_pos m) d).2 ((faceHeight_eq_zero _ _).mp hd.1)
    obtain ⟨j, rfl⟩ := (mem_boundary_iff (P63.perimeter_pos m)).1 hm
    exact horbit j
  · intro hc
    exact ⟨m.root, hD 0, hc.trans (horbit 0).symm⟩

private theorem mem_chopped_flatten {D : Type*} [DecidableEq D] {l : List D} {a b : D}
    (hb : b ∈ l) (hne : b ≠ a) :
    b ∈ ([l.takeWhile (· ≠ a), (l.dropWhile (· ≠ a)).drop 1].filter (· ≠ [])).flatten := by
  let p : D → Bool := fun x => decide (x ≠ a)
  have tail_mem (l : List D) : b ∈ l.dropWhile p → b ∈ (l.dropWhile p).drop 1 := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      by_cases hx : x = a
      · subst x
        rw [List.dropWhile_cons_of_neg (by simp [p])]
        simp [hne]
      · rw [List.dropWhile_cons_of_pos (by simp [p, hx])]
        exact ih
  have hb' : b ∈ l.takeWhile p ∨ b ∈ l.dropWhile p := by
    rw [← List.mem_append, List.takeWhile_append_dropWhile]
    exact hb
  rcases hb' with h | h
  · exact List.mem_flatten.mpr ⟨_, List.mem_filter.mpr
      ⟨List.mem_cons_self .., by
        change decide (l.takeWhile p ≠ []) = true
        exact decide_eq_true (List.ne_nil_of_mem h)⟩, h⟩
  · have hh := tail_mem l h
    exact List.mem_flatten.mpr ⟨_, List.mem_filter.mpr
      ⟨List.mem_cons_of_mem _ (List.mem_singleton_self _), by
        change decide ((l.dropWhile p).drop 1 ≠ []) = true
        exact decide_eq_true (List.ne_nil_of_mem hh)⟩, hh⟩

private theorem frontier_mem_after_peel {m : BMap} {e : WithHoles m.toRootedMap} {a d : m.Dart}
    (ha : a ∈ e.holes.flatten) (had : a ≠ d) (hae : a ≠ m.edge d) :
    a ∈ (edgePeel e d).holes.flatten := by
  classical
  obtain ⟨c, hc, hac⟩ := List.mem_flatten.mp ha
  by_cases hdc : d ∈ c
  · have hafter : a ∈ d :: WithHoles.after d c := by
      rwa [cons_after hdc, List.mem_rotate]
    have hmem : a ∈ (peelHole e.faces d (WithHoles.after d c)).flatten := by
      have ha' := (List.mem_cons.mp hafter).resolve_left had
      unfold peelHole
      split
      · exact mem_chopped_flatten ha' hae
      · simp [ha']
    obtain ⟨q, hq, haq⟩ := List.mem_flatten.mp hmem
    exact List.mem_flatten.mpr ⟨q, List.mem_flatMap.mpr ⟨c, hc, by
      simpa only [ite_eq_left hdc] using hq⟩, haq⟩
  · exact List.mem_flatten.mpr ⟨c, List.mem_flatMap.mpr ⟨c, hc, by simp [hdc]⟩, hac⟩

private theorem new_face_frontier_mem {m : BMap} {e : WithHoles m.toRootedMap} {a d : m.Dart}
    (hd : ∃ c ∈ e.holes, d ∈ c) (hnew : m.leftFace d ∉ e.faces)
    (hf : m.leftFace (m.edge a) = m.leftFace d) (ha : a ≠ m.edge d) :
    a ∈ (edgePeel e d).holes.flatten := by
  classical
  obtain ⟨c, hc, hdc⟩ := hd
  let fresh := (List.range (Function.minimalPeriod m.face d - 1)).map
    (fun i => m.edge ((m.face ^ (Function.minimalPeriod m.face d - 1 - i)) d))
  refine List.mem_flatten.mpr ⟨fresh ++ WithHoles.after d c, List.mem_flatMap.mpr ⟨c, hc, ?_⟩, ?_⟩
  · rw [ite_eq_left hdc, peelHole, ite_eq_right hnew]
    exact List.mem_cons_self ..
  · apply List.mem_append_left
    obtain ⟨k, hk, hka⟩ := P63.exists_face_pow hf
    have hk₀ : k ≠ 0 := by
      rintro rfl
      apply ha
      simpa only [pow_zero, Equiv.Perm.one_apply, m.edge_edge] using (congrArg m.edge hka).symm
    refine List.mem_map.mpr ⟨Function.minimalPeriod m.face d - 1 - k,
      List.mem_range.mpr (by omega), ?_⟩
    rw [show Function.minimalPeriod m.face d - 1 -
      (Function.minimalPeriod m.face d - 1 - k) = k by omega, hka, m.edge_edge]

/-- Every dart between two faces of height at least `r` remains exposed when
its right face has been reached by peeling below level `r`. -/
theorem LayerReachable.mem_frontier_of_heights {m : BMap} {r : ℕ} {e : WithHoles m.toRootedMap}
    (h : LayerReachable m r e) {a : m.Dart} (ha : m.leftFace (m.edge a) ∈ e.faces)
    (hr : r ≤ faceHeight m.toRootedMap (m.leftFace (m.edge a)))
    (hl : r ≤ faceHeight m.toRootedMap (m.leftFace a)) : a ∈ e.holes.flatten := by
  induction h with
  | start =>
    have hroot : m.leftFace (m.edge a) = m.externalFace := ha
    simpa only [WithHoles.start, List.flatten_cons, List.flatten_nil, List.append_nil] using
      (boundary_mem (P63.perimeter_pos m) a).2 hroot
  | @peel e d _ hd hlow _ ih =>
    have hne : a ≠ d := by
      rintro rfl
      omega
    have hne' : a ≠ m.edge d := by
      rintro rfl
      omega
    by_cases hold : m.leftFace (m.edge a) ∈ e.faces
    · exact frontier_mem_after_peel (ih hold) hne hne'
    · have hnew := (Set.mem_insert_iff.mp ha).resolve_right hold
      exact new_face_frontier_mem hd (by rwa [← hnew]) hnew hne'

/-- The frontier darts at a settled layer are the frozen dual-ball darts.
The reverse-side condition is needed for dart pairs whose faces are both explored. -/
theorem LayerReachable.frontier_eq_of_reverse {m : BMap} {r : ℕ}
    {e : WithHoles m.toRootedMap} (h : LayerReachable m r e)
    (hstop : ∀ c ∈ e.holes, ∀ d ∈ c, r ≤ faceHeight m.toRootedMap (m.leftFace (m.edge d)))
    (hrev : ∀ a ∈ e.holes.flatten, a ∈ e.sides → m.edge a ∈ e.holes.flatten)
    (a : m.Dart) : a ∈ e.holes.flatten ↔ IsDualBallDart m.toRootedMap r a := by
  have hv := P63.valid_of_edgeReachable (P63.perimeter_pos m) h.edgeReachable
  have hfaces := h.faces_eq hstop
  constructor
  · rintro ha
    obtain ⟨c, hc, hac⟩ := List.mem_flatten.mp ha
    have hright := hstop c hc a hac
    have hle : faceHeight m.toRootedMap (m.leftFace (m.edge a)) ≤ r :=
      h.faces_subset (hv.right_side c hc a hac)
    refine ⟨le_antisymm hle hright, ?_⟩
    by_contra! hsmall
    have hs : a ∈ e.sides := by
      change m.leftFace a ∈ e.faces
      rw [hfaces]
      exact hsmall.le
    obtain ⟨b, hb, hab⟩ := List.mem_flatten.mp (hrev a ha hs)
    have hop := hstop b hb (m.edge a) hab
    rw [m.edge_edge] at hop
    omega
  · rintro ⟨hr, hl⟩
    have ha : m.leftFace (m.edge a) ∈ e.faces := by
      rw [hfaces]
      exact hr.le
    exact h.mem_frontier_of_heights ha hr.ge hl

theorem LayerReachable.frontier_eq {m : BMap} [Finite m.Dart] {r : ℕ}
    {e : WithHoles m.toRootedMap} (h : LayerReachable m r e)
    (hstop : ∀ c ∈ e.holes, ∀ d ∈ c, r ≤ faceHeight m.toRootedMap (m.leftFace (m.edge d)))
    (a : m.Dart) : a ∈ e.holes.flatten ↔ IsDualBallDart m.toRootedMap r a := by
  refine h.frontier_eq_of_reverse hstop ?_ a
  intro b hb hs
  obtain ⟨c, hc, hbc⟩ := List.mem_flatten.mp hb
  exact List.mem_flatten.mpr ⟨c, hc,
    (P63.frontier_of_reachable (P63.perimeter_pos m) h.edgeReachable).opposite_mem hc hbc hs⟩

/-- There is a settled layer state on a finite map. At any unsettled state one
may peel a dart of minimum height. -/
theorem exists_layer_state (m : BMap) [Finite m.Dart] (r : ℕ) :
    ∃ e : WithHoles m.toRootedMap, LayerReachable m r e ∧
      ∀ c ∈ e.holes, ∀ d ∈ c, r ≤ faceHeight m.toRootedMap (m.leftFace (m.edge d)) := by
  classical
  let : Fintype m.Dart := Fintype.ofFinite _
  let unglued (e : WithHoles m.toRootedMap) : Finset m.Dart :=
    Finset.univ.filter fun d => ¬ P63.IsGlued e d
  have go (k : ℕ) (e : WithHoles m.toRootedMap) (he : LayerReachable m r e)
      (hk : (unglued e).card = k) : ∃ f : WithHoles m.toRootedMap, LayerReachable m r f ∧
      ∀ c ∈ f.holes, ∀ d ∈ c, r ≤ faceHeight m.toRootedMap (m.leftFace (m.edge d)) := by
    induction k using Nat.strong_induction_on generalizing e with
    | h k ih =>
      by_cases hstop : ∀ c ∈ e.holes, ∀ d ∈ c, r ≤ faceHeight m.toRootedMap (m.leftFace (m.edge d))
      · exact ⟨e, he, hstop⟩
      · simp only [not_forall, not_le, exists_prop] at hstop
        obtain ⟨c₀, hc₀, d₀, hd₀, hlow₀⟩ := hstop
        let height (d : m.Dart) := faceHeight m.toRootedMap (m.leftFace (m.edge d))
        have hsome : ∃ j, ∃ c ∈ e.holes, ∃ d ∈ c, height d = j :=
          ⟨height d₀, c₀, hc₀, d₀, hd₀, rfl⟩
        obtain ⟨c, hc, d, hd, hj⟩ := Nat.find_spec hsome
        have hmin (c' : List m.Dart) (hc' : c' ∈ e.holes) (a : m.Dart) (ha : a ∈ c') :
            height d ≤ height a :=
          hj.trans_le (Nat.find_min' hsome ⟨c', hc', a, ha, rfl⟩)
        have hlow : height d < r := (hmin c₀ hc₀ d₀ hd₀).trans_lt hlow₀
        have hf := P63.frontier_of_reachable (P63.perimeter_pos m) he.edgeReachable
        have hsubset : unglued (edgePeel e d) ⊂ unglued e := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro a ha
            simp only [unglued, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
            exact ha ∘ hf.isGlued_peel d a
          · intro hh
            have hmem : m.edge d ∈ unglued e := by
              simp only [unglued, Finset.mem_filter, Finset.mem_univ, true_and]
              intro hg
              exact hg.2.2 (by simpa only [m.edge_edge] using List.mem_flatten.mpr ⟨c, hc, hd⟩)
            rw [← hh] at hmem
            exact (Finset.mem_filter.mp hmem).2 (hf.peeled_glued ⟨c, hc, hd⟩)
        have hcard := Finset.card_lt_card hsubset
        rw [hk] at hcard
        exact ih _ hcard _ (.peel he ⟨c, hc, hd⟩ hlow hmin) rfl
  exact go _ _ .start rfl

end GrowthFragmentationMartingales.T68
