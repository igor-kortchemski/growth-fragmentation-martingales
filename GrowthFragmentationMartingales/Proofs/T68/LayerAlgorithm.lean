/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.LayerCycles
public import GrowthFragmentationMartingales.Proofs.P63.FrontierTransport

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles

namespace GrowthFragmentationMartingales.T68

/-- A path in the explored faces, counting edge crossings. -/
inductive ExploredPath {m : RootedMap} (e : WithHoles m) : ℕ → m.Dart → Prop
  | root : ExploredPath e 0 (m.edge m.root)
  | face {n d} : ExploredPath e n d → ExploredPath e n (m.face d)
  | cross {n d} : ExploredPath e n d → m.edge d ∉ e.holes.flatten →
      ExploredPath e (n + 1) (m.edge d)

theorem ExploredPath.mem_sides {m : RootedMap} {e : WithHoles m} (hv : Valid e)
    {n : ℕ} {d : m.Dart} (h : ExploredPath e n d) : d ∈ e.sides := by
  induction h with
  | root => exact hv.external
  | face _ ih => exact face_mem_sides.mpr ih
  | cross _ hd ih =>
    exact hv.edge_mem_of_no_hole ih (fun c hc hm => hd (List.mem_flatten.mpr ⟨c, hc, hm⟩))

theorem across_flatten {m u : RootedMap} {e : WithHoles m} {s : WithHoles u}
    {f : m.Dart → u.Dart} (hf : IsIso f e s) :
    s.holes.flatten = e.holes.flatten.map (across f) := by
  rw [hf.holes, List.map_flatten]

theorem cross_allowed_iff {m u : RootedMap} {e : WithHoles m} {s : WithHoles u}
    {f : m.Dart → u.Dart} (hf : IsIso f e s) (hv : Valid e) {d : m.Dart} (hd : d ∈ e.sides) :
    u.edge (f d) ∉ s.holes.flatten ↔ m.edge d ∉ e.holes.flatten := by
  rw [across_flatten hf]
  constructor
  · intro hn hm
    exact hn (List.mem_map.mpr ⟨m.edge d, hm, by simp only [across, m.edge_edge]⟩)
  · intro hn hm
    obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
    obtain ⟨c, hc, hac⟩ := List.mem_flatten.mp ha
    have h := hf.bijOn.injOn (hv.right_side c hc a hac) hd (u.edge.injective he)
    exact hn (by rwa [← h, m.edge_edge])

theorem map_cross {m u : RootedMap} {e : WithHoles m} {s : WithHoles u}
    {f : m.Dart → u.Dart} (hf : IsIso f e s) {d : m.Dart} (hd : d ∈ e.sides)
    (hn : m.edge d ∉ e.holes.flatten) : f (m.edge d) = u.edge (f d) :=
  hf.edge d hd (fun c hc hm => hn (List.mem_flatten.mpr ⟨c, hc, hm⟩))

theorem ExploredPath.iso_iff {m u : RootedMap} {e : WithHoles m} {s : WithHoles u}
    {f : m.Dart → u.Dart} (hf : IsIso f e s) (he : Valid e)
    {d : m.Dart} (hd : d ∈ e.sides) (n : ℕ) :
    ExploredPath s n (f d) ↔ ExploredPath e n d := by
  constructor
  · intro hp
    have hlift {a : u.Dart} {k : ℕ} (h : ExploredPath s k a) :
        ∃ b ∈ e.sides, f b = a ∧ ExploredPath e k b := by
      induction h with
      | root => exact ⟨m.edge m.root, he.external, hf.root, .root⟩
      | face _ ih =>
        obtain ⟨b, hb, rfl, hp⟩ := ih
        exact ⟨m.face b, face_mem_sides.mpr hb, hf.face b hb, hp.face⟩
      | cross _ hc ih =>
        obtain ⟨b, hb, rfl, hp⟩ := ih
        have hnb := (cross_allowed_iff hf he hb).mp hc
        have hp' := hp.cross hnb
        exact ⟨m.edge b, hp'.mem_sides he, map_cross hf hb hnb, hp'⟩
    obtain ⟨b, hb, hbd, hp'⟩ := hlift hp
    exact hf.bijOn.injOn hb hd hbd ▸ hp'
  · intro hp
    induction hp with
    | root => rw [hf.root]; exact .root
    | face hp ih => rw [hf.face _ (hp.mem_sides he)]; exact ih (hp.mem_sides he) |>.face
    | cross hp hn ih =>
      rw [map_cross hf (hp.mem_sides he) hn]
      exact (ih (hp.mem_sides he)).cross ((cross_allowed_iff hf he (hp.mem_sides he)).mpr hn)

/-- The shortest explored path, with value infinity when there is no such path. -/
noncomputable def exploredHeight {m : RootedMap} (e : WithHoles m) (d : m.Dart) : WithTop ℕ :=
  open Classical in ⨅ n : ℕ, if ExploredPath e n d then (n : WithTop ℕ) else ⊤

theorem exploredHeight_across {m u : RootedMap} {e : WithHoles m} {s : WithHoles u}
    {f : m.Dart → u.Dart} (hf : IsIso f e s) (he : Valid e) {d : m.Dart}
    (hd : m.edge d ∈ e.sides) :
    exploredHeight s (u.edge (across f d)) = exploredHeight e (m.edge d) := by
  have hh : u.edge (across f d) = f (m.edge d) := u.edge_edge _
  rw [hh]
  unfold exploredHeight
  congr 1
  funext n
  rw [ExploredPath.iso_iff hf he hd n]

@[expose] noncomputable def firstMin {D : Type*} (h : D → WithTop ℕ) : List D → Option D
  | [] => none
  | a :: l => match firstMin h l with
    | none => some a
    | some b => if h a ≤ h b then some a else some b

theorem firstMin_spec {D : Type*} (h : D → WithTop ℕ) (l : List D) :
    match firstMin h l with
    | none => l = []
    | some d => d ∈ l ∧ ∀ a ∈ l, h d ≤ h a := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases he : firstMin h l with
    | none =>
      simp only [he] at ih
      subst l
      simp [firstMin]
    | some b =>
      simp only [he] at ih
      by_cases hab : h a ≤ h b
      · simp only [firstMin, he, ite_eq_left hab]
        exact ⟨List.mem_cons_self .., fun x hx => (List.mem_cons.mp hx).elim
          (fun he => he ▸ le_rfl) (fun hm => hab.trans (ih.2 x hm))⟩
      · simp only [firstMin, he, ite_eq_right hab]
        exact ⟨List.mem_cons_of_mem _ ih.1, fun x hx => (List.mem_cons.mp hx).elim
          (fun he => he ▸ le_of_not_ge hab) (ih.2 x)⟩

private theorem firstMin_map_order {D E : Type*} (h : D → WithTop ℕ) (h' : E → WithTop ℕ)
    (f : D → E) (l : List D) (hf : ∀ a ∈ l, ∀ b ∈ l, h' (f a) ≤ h' (f b) ↔ h a ≤ h b) :
    firstMin h' (l.map f) = (firstMin h l).map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, firstMin, firstMin, ih (fun b hb c hc => hf b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc))]
    cases hmin : firstMin h l with
    | none => rfl
    | some b =>
      have hh := firstMin_spec h l
      rw [hmin] at hh
      simp only [Option.map_some, hf a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hh.1)]
      split <;> rfl

theorem firstMin_map {D E : Type*} (h : D → WithTop ℕ) (h' : E → WithTop ℕ)
    (f : D → E) (l : List D) (hf : ∀ a ∈ l, h' (f a) = h a) :
    firstMin h' (l.map f) = (firstMin h l).map f :=
  firstMin_map_order h h' f l (fun a ha b hb => by rw [hf a ha, hf b hb])

private theorem firstMin_prefers_prefix {D : Type*} (h : D → WithTop ℕ) (l r : List D)
    {d : D} (hd : firstMin h (l ++ r) = some d) (hn : d ∉ l) :
    ∀ a ∈ l, h d < h a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.cons_append, firstMin] at hd
    cases hk : firstMin h (l ++ r) with
    | none =>
      rw [hk, Option.some.injEq] at hd
      exact False.elim (hn (hd ▸ List.mem_cons_self ..))
    | some b =>
      rw [hk] at hd
      change (if h a ≤ h b then some a else some b) = some d at hd
      by_cases hh : h a ≤ h b
      · rw [ite_eq_left hh, Option.some.injEq] at hd
        exact False.elim (hn (hd ▸ List.mem_cons_self ..))
      · rw [ite_eq_right hh, Option.some.injEq] at hd
        subst b
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact lt_of_not_ge hh
        · exact ih hk (fun hm => hn (List.mem_cons_of_mem _ hm)) x hx

/-- The sides followed by a strictly higher side, with the final side followed by
the first one. -/
@[expose] noncomputable def clockwiseRises {D : Type*} (h : D → WithTop ℕ) (first : D) : List D → List D
  | [] => []
  | a :: l =>
    (if h a < h (l.headD first) then [a] else []) ++ clockwiseRises h first l

private theorem clockwiseRises_subset {D : Type*} (h : D → WithTop ℕ) (first : D) (l : List D) :
    clockwiseRises h first l ⊆ l := by
  induction l with
  | nil => exact List.Subset.refl _
  | cons a l ih =>
    intro d hd
    rw [clockwiseRises] at hd
    rcases List.mem_append.mp hd with hd | hd
    · split at hd
      · exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hd))
      · simp at hd
    · exact List.mem_cons_of_mem _ (ih hd)

private theorem clockwiseRises_map_order {D E : Type*} (h : D → WithTop ℕ) (h' : E → WithTop ℕ)
    (f : D → E) (first : D) (l : List D)
    (hf : ∀ a ∈ first :: l, ∀ b ∈ first :: l, h' (f a) < h' (f b) ↔ h a < h b) :
    clockwiseRises h' (f first) (l.map f) = (clockwiseRises h first l).map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, clockwiseRises, clockwiseRises, List.map_append]
    have hsub : first :: l ⊆ first :: a :: l := by
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)
    rw [ih (fun b hb c hc => hf b (hsub hb) c (hsub hc))]
    have hh : (l.map f).headD (f first) = f (l.headD first) := by cases l <;> rfl
    have hm : l.headD first ∈ first :: l := by cases l <;> simp
    rw [hh]
    simp only [hf a (by simp) _ (hsub hm)]
    split <;> rfl

private theorem clockwiseRises_map {D E : Type*} (h : D → WithTop ℕ) (h' : E → WithTop ℕ)
    (f : D → E) (first : D) (l : List D) (hf₀ : h' (f first) = h first)
    (hf : ∀ a ∈ l, h' (f a) = h a) :
    clockwiseRises h' (f first) (l.map f) = (clockwiseRises h first l).map f :=
  clockwiseRises_map_order h h' f first l (fun a ha b hb => by
    have H (a : D) (ha : a ∈ first :: l) : h' (f a) = h a :=
      (List.mem_cons.mp ha).elim (fun he => he ▸ hf₀) (hf a)
    rw [H a ha, H b hb])

/-- The rise candidates in a single cyclic list. -/
@[expose] noncomputable def boundaryRises {D : Type*} (h : D → WithTop ℕ) : List D → List D
  | [] => []
  | a :: l => clockwiseRises h a (a :: l)

/-- The rise candidates in the order of the holes and their stored sides. -/
@[expose] noncomputable def riseCandidates {D : Type*} (h : D → WithTop ℕ) (holes : List (List D)) :
    List D := holes.flatMap (boundaryRises h)

/-- Sides at clockwise rises precede the full frontier in the tie order. -/
@[expose] noncomputable def layerCandidates {D : Type*} (h : D → WithTop ℕ) (holes : List (List D)) :
    List D := riseCandidates h holes ++ holes.flatten

theorem mem_layerCandidates {D : Type*} (h : D → WithTop ℕ) (holes : List (List D)) (a : D) :
    a ∈ layerCandidates h holes ↔ a ∈ holes.flatten := by
  unfold layerCandidates riseCandidates
  rw [List.mem_append]
  refine or_iff_right_of_imp ?_
  intro ha
  obtain ⟨c, hc, hac⟩ := List.mem_flatMap.mp ha
  cases c with
  | nil => simp [boundaryRises] at hac
  | cons b l =>
    exact List.mem_flatten.mpr ⟨_, hc, clockwiseRises_subset h b (b :: l) hac⟩

theorem layerCandidates_map {D E : Type*} (h : D → WithTop ℕ) (h' : E → WithTop ℕ)
    (f : D → E) (holes : List (List D)) (hf : ∀ a ∈ holes.flatten, h' (f a) = h a) :
    layerCandidates h' (holes.map (List.map f)) = (layerCandidates h holes).map f := by
  unfold layerCandidates riseCandidates
  rw [List.map_append, ← List.map_flatten]
  congr 1
  rw [List.flatMap_map, List.map_flatMap]
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro c hc
  cases c with
  | nil => rfl
  | cons a l =>
    exact clockwiseRises_map h h' f a (a :: l)
      (hf a (List.mem_flatten.mpr ⟨_, hc, List.mem_cons_self ..⟩))
      (fun b hb => hf b (List.mem_flatten.mpr ⟨_, hc, hb⟩))

/-- Peel a minimum-height side, preferring a rise in the clockwise boundary order
when such a side exists at the minimum height. -/
noncomputable def layerAlgorithm : EdgePeelingAlgorithm where
  next := fun m e => firstMin (fun d => exploredHeight e (m.edge d))
    (layerCandidates (fun d => exploredHeight e (m.edge d)) e.holes)
  mem_hole := by
    intro m e d hd
    have hh := firstMin_spec (fun a => exploredHeight e (m.edge a))
      (layerCandidates (fun a => exploredHeight e (m.edge a)) e.holes)
    rw [hd] at hh
    exact List.mem_flatten.mp ((mem_layerCandidates ..).mp hh.1)
  next_eq := by
    intro m u e s f he _ hf
    let ve := P63.valid_of_edgeReachable (P63.perimeter_pos m) he
    have H (d : m.Dart) (hd : d ∈ e.holes.flatten) :
        exploredHeight s (u.edge (across f d)) = exploredHeight e (m.edge d) := by
      obtain ⟨c, hc, hdc⟩ := List.mem_flatten.mp hd
      exact exploredHeight_across hf ve (ve.right_side c hc d hdc)
    change firstMin _ (layerCandidates _ s.holes) = _
    rw [hf.holes, layerCandidates_map (fun d => exploredHeight e (m.edge d))
      (fun d => exploredHeight s (u.edge d)) (across f) e.holes H]
    apply firstMin_map
    intro d hd
    exact H d ((mem_layerCandidates ..).mp hd)

/-- The layer rule with holes of half-perimeter at most `cutoff` frozen.
The same clockwise priority is used among the retained holes. -/
noncomputable def cutoffLayerAlgorithm (cutoff : ℕ) : EdgePeelingAlgorithm where
  next := fun m e => firstMin (fun d => exploredHeight e (m.edge d))
    (layerCandidates (fun d => exploredHeight e (m.edge d))
      (e.holes.filter (fun c => decide (cutoff < c.length / 2))))
  mem_hole := by
    intro m e d hd
    let l := e.holes.filter (fun c => decide (cutoff < c.length / 2))
    have hh := firstMin_spec (fun a => exploredHeight e (m.edge a))
      (layerCandidates (fun a => exploredHeight e (m.edge a)) l)
    change firstMin _ (layerCandidates _ l) = some d at hd
    rw [hd] at hh
    obtain ⟨c,hc,hm⟩ := List.mem_flatten.mp ((mem_layerCandidates ..).mp hh.1)
    exact ⟨c,(List.mem_filter.mp hc).1,hm⟩
  next_eq := by
    intro m u e s f he _ hf
    let ve := P63.valid_of_edgeReachable (P63.perimeter_pos m) he
    let l := e.holes.filter (fun c => decide (cutoff < c.length / 2))
    have H (d : m.Dart) (hd : d ∈ l.flatten) :
        exploredHeight s (u.edge (across f d)) = exploredHeight e (m.edge d) := by
      obtain ⟨c,hc,hdc⟩ := List.mem_flatten.mp hd
      exact exploredHeight_across hf ve (ve.right_side c (List.mem_filter.mp hc).1 d hdc)
    have hmap : s.holes.filter (fun c => decide (cutoff < c.length / 2)) =
        l.map (List.map (across f)) := by
      rw [hf.holes, List.filter_map]
      simp only [Function.comp_def, List.length_map, l]
    change firstMin _ (layerCandidates _ (s.holes.filter _)) = _
    rw [hmap, layerCandidates_map (fun d => exploredHeight e (m.edge d))
      (fun d => exploredHeight s (u.edge d)) (across f) l H]
    exact firstMin_map _ _ _ _ fun d hd => H d ((mem_layerCandidates ..).mp hd)

theorem layerAlgorithm_next_eq_firstMin (m : BMap) (e : WithHoles m.toRootedMap) :
    layerAlgorithm.next m e = firstMin (fun d => exploredHeight e (m.edge d))
      (layerCandidates (fun d => exploredHeight e (m.edge d)) e.holes) := by
  simp only [layerAlgorithm]

theorem cutoffLayerAlgorithm_next_eq_firstMin (cutoff : ℕ) (m : BMap)
    (e : WithHoles m.toRootedMap) :
    (cutoffLayerAlgorithm cutoff).next m e = firstMin (fun d => exploredHeight e (m.edge d))
      (layerCandidates (fun d => exploredHeight e (m.edge d))
        (e.holes.filter (fun c => decide (cutoff < c.length / 2)))) := by
  simp only [cutoffLayerAlgorithm]

theorem cutoffLayerAlgorithm_peels_large {m : BMap} {e : WithHoles m.toRootedMap}
    {cutoff : ℕ} {d : m.Dart} (hd : (cutoffLayerAlgorithm cutoff).next m e = some d) :
    ∃ c ∈ e.holes, d ∈ c ∧ cutoff < c.length / 2 := by
  let l := e.holes.filter (fun c => decide (cutoff < c.length / 2))
  have hh := firstMin_spec (fun a => exploredHeight e (m.edge a))
    (layerCandidates (fun a => exploredHeight e (m.edge a)) l)
  change firstMin _ (layerCandidates _ l) = some d at hd
  rw [hd] at hh
  obtain ⟨c,hc,hm⟩ := List.mem_flatten.mp ((mem_layerCandidates ..).mp hh.1)
  exact ⟨c,(List.mem_filter.mp hc).1,hm,of_decide_eq_true (List.mem_filter.mp hc).2⟩

theorem cutoffLayerAlgorithm_none_iff {m : BMap} {e : WithHoles m.toRootedMap}
    (he : EdgeReachable e) (cutoff : ℕ) :
    (cutoffLayerAlgorithm cutoff).next m e = none ↔
      ∀ c ∈ e.holes, c.length / 2 ≤ cutoff := by
  let h (d : m.Dart) := exploredHeight e (m.edge d)
  let l := e.holes.filter (fun c => decide (cutoff < c.length / 2))
  change firstMin h (layerCandidates h l) = none ↔ _
  constructor
  · intro hn c hc
    by_contra! hcut
    have H := firstMin_spec h (layerCandidates h l)
    rw [hn] at H
    obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil c
      ((P63.valid_of_edgeReachable (P63.perimeter_pos m) he).nonempty c hc)
    have hm := (mem_layerCandidates h l d).mpr (List.mem_flatten.mpr
      ⟨c,List.mem_filter.mpr ⟨hc,decide_eq_true hcut⟩,hd⟩)
    rw [H] at hm
    exact List.not_mem_nil hm
  · intro hh
    have hl : l = [] := List.filter_eq_nil_iff.mpr fun c hc => fun h => (not_lt_of_ge (hh c hc)) (of_decide_eq_true h)
    rw [hl]
    rfl

private theorem pickLargest_map {D D' : Type} (f : D → D') (l : List (List D)) :
    EdgePeelingAlgorithm.pickLargest (l.map (List.map f)) =
      (EdgePeelingAlgorithm.pickLargest l).map (List.map f) := by
  rw [EdgePeelingAlgorithm.pickLargest, EdgePeelingAlgorithm.pickLargest, List.find?_map]
  congr 2
  funext c
  have hh : (∀ c' ∈ l.map (List.map f), c'.length ≤ (c.map f).length) ↔
      (∀ c' ∈ l, c'.length ≤ c.length) := by
    constructor
    · intro h d hd
      simpa only [List.length_map] using h (d.map f) (List.mem_map_of_mem hd)
    · intro h d hd
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd
      simpa only [List.length_map] using h b hb
  simp only [Function.comp_apply]
  by_cases h : ∀ c' ∈ l, c'.length ≤ c.length
  · rw [decide_eq_true (hh.mpr h), decide_eq_true h]
  · rw [decide_eq_false (fun h' => h (hh.mp h')), decide_eq_false h]

/-- Apply the clockwise layer rule within the largest current hole. On a
relative perimeter window this freezes every discarded daughter. -/
noncomputable def largestLayerAlgorithm : EdgePeelingAlgorithm where
  next := fun m e => (EdgePeelingAlgorithm.pickLargest e.holes).bind fun c =>
    firstMin (fun d => exploredHeight e (m.edge d))
      (layerCandidates (fun d => exploredHeight e (m.edge d)) [c])
  mem_hole := by
    intro m e d hd
    cases hc : EdgePeelingAlgorithm.pickLargest e.holes with
    | none => simp [hc] at hd
    | some c =>
      simp only [hc, Option.bind_some] at hd
      have hh := firstMin_spec (fun a => exploredHeight e (m.edge a))
        (layerCandidates (fun a => exploredHeight e (m.edge a)) [c])
      rw [hd] at hh
      have hdc := (mem_layerCandidates _ _ _).mp hh.1
      refine ⟨c, List.mem_of_find?_eq_some hc, ?_⟩
      simpa only [List.flatten_cons, List.flatten_nil, List.append_nil] using hdc
  next_eq := by
    intro m u e s f he _ hf
    let ve := P63.valid_of_edgeReachable (P63.perimeter_pos m) he
    have H (d : m.Dart) (hd : d ∈ e.holes.flatten) :
        exploredHeight s (u.edge (across f d)) = exploredHeight e (m.edge d) := by
      obtain ⟨c, hc, hdc⟩ := List.mem_flatten.mp hd
      exact exploredHeight_across hf ve (ve.right_side c hc d hdc)
    have hL : EdgePeelingAlgorithm.pickLargest s.holes =
        (EdgePeelingAlgorithm.pickLargest e.holes).map (List.map (across f)) := by
      rw [hf.holes, pickLargest_map]
    rw [hL]
    cases hc : EdgePeelingAlgorithm.pickLargest e.holes with
    | none => rfl
    | some c =>
      have hmem : c ∈ e.holes := List.mem_of_find?_eq_some hc
      simp only [Option.map_some, Option.bind_some]
      have HR (d : m.Dart) (hd : d ∈ [c].flatten) :
          exploredHeight s (u.edge (across f d)) = exploredHeight e (m.edge d) :=
        H d (List.mem_flatten.mpr ⟨c, hmem, by simpa using hd⟩)
      have hh := layerCandidates_map (fun d => exploredHeight e (m.edge d))
        (fun d => exploredHeight s (u.edge d)) (across f) [c] HR
      change firstMin _ (layerCandidates _ ([c].map (List.map (across f)))) = _
      rw [hh]
      exact firstMin_map _ _ _ _ (fun d hd => HR d ((mem_layerCandidates ..).mp hd))

/-- The locally focused algorithm peels the prescribed cycle whenever it is
strictly larger than all the other cycles. -/
theorem largestLayerAlgorithm_next_mem_of_strict {m : BMap} {e : WithHoles m.toRootedMap}
    {c : List m.Dart} (hc : c ∈ e.holes) (hn : c ≠ [])
    (hlt : ∀ b ∈ e.holes, b ≠ c → b.length < c.length) :
    ∃ d ∈ c, largestLayerAlgorithm.next m e = some d := by
  have hL : EdgePeelingAlgorithm.pickLargest e.holes = some c := by
    cases h : EdgePeelingAlgorithm.pickLargest e.holes with
    | none =>
      have H := List.find?_eq_none.mp h c hc
      exfalso
      apply H
      apply decide_eq_true
      intro b hb
      by_cases he : b = c
      · exact he ▸ le_rfl
      · exact (hlt b hb he).le
    | some b =>
      have hh := List.find?_eq_some_iff_append.mp h
      by_cases he : b = c
      · exact congrArg some he
      · have hb := List.mem_of_find?_eq_some h
        have hle : c.length ≤ b.length := of_decide_eq_true hh.1 c hc
        exact False.elim ((not_lt_of_ge hle) (hlt b hb he))
  let h (a : m.Dart) := exploredHeight e (m.edge a)
  have he : layerCandidates h [c] ≠ [] := by
    intro he
    have hf : [c].flatten ≠ [] := by simpa using hn
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hf
    have H := (mem_layerCandidates h [c] a).mpr ha
    rw [he] at H
    exact List.not_mem_nil H
  have hs := firstMin_spec h (layerCandidates h [c])
  cases hd : firstMin h (layerCandidates h [c]) with
  | none =>
    rw [hd] at hs
    exact (he hs).elim
  | some d =>
    rw [hd] at hs
    refine ⟨d, ?_, ?_⟩
    · simpa only [List.flatten_cons, List.flatten_nil, List.append_nil] using
        (mem_layerCandidates h [c] d).mp hs.1
    · change (EdgePeelingAlgorithm.pickLargest e.holes).bind _ = _
      rw [hL, Option.bind_some]
      exact hd

theorem largestLayerAlgorithm_exhaustive : largestLayerAlgorithm.IsExhaustive := by
  classical
  intro m e he hn
  have hv := P63.valid_of_edgeReachable (P63.perimeter_pos m) he
  have hl : EdgePeelingAlgorithm.pickLargest e.holes ≠ none := by
    intro he
    have hex : e.holes.toFinset.Nonempty := by
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hn
      exact ⟨a, List.mem_toFinset.mpr ha⟩
    obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image e.holes.toFinset List.length hex
    exact (List.find?_eq_none.mp he c (List.mem_toFinset.mp hc))
      (decide_eq_true fun a ha => hmax a (List.mem_toFinset.mpr ha))
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hl
  have hmem : c ∈ e.holes := List.mem_of_find?_eq_some hc
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hv.nonempty c hmem)
  let h (x : m.Dart) := exploredHeight e (m.edge x)
  have han : a ∈ layerCandidates h [c] := (mem_layerCandidates _ _ _).mpr (by simpa using ha)
  change (EdgePeelingAlgorithm.pickLargest e.holes).bind _ ≠ none
  rw [hc, Option.bind_some]
  intro hz
  have H := firstMin_spec h (layerCandidates h [c])
  rw [hz] at H
  exact List.not_mem_nil (H ▸ han)

/-- A rise at the minimum height takes precedence over every non-rise with
that height. The successor is taken cyclically in the stored boundary order. -/
theorem layerAlgorithm_prefers_rise {m : BMap} {e : WithHoles m.toRootedMap} {a d : m.Dart}
    (hd : layerAlgorithm.next m e = some d) (c : List m.Dart) (hc : c ∈ e.holes)
    (ha : a ∈ boundaryRises (fun x => exploredHeight e (m.edge x)) c)
    (hle : exploredHeight e (m.edge a) ≤ exploredHeight e (m.edge d)) :
    ∃ c ∈ e.holes, d ∈ boundaryRises (fun x => exploredHeight e (m.edge x)) c := by
  let h (x : m.Dart) := exploredHeight e (m.edge x)
  have hfirst : firstMin h (riseCandidates h e.holes ++ e.holes.flatten) = some d := by
    simpa only [layerAlgorithm, layerCandidates, h] using hd
  change ∃ c ∈ e.holes, d ∈ boundaryRises h c
  apply List.mem_flatMap.mp
  by_contra hn
  change d ∉ riseCandidates h e.holes at hn
  exact (not_lt_of_ge hle)
    (firstMin_prefers_prefix h _ _ hfirst hn a (List.mem_flatMap.mpr ⟨c, hc, ha⟩))


theorem firstMin_filter_of_selected {D : Type*} (h : D → WithTop ℕ) (keep : D → Bool)
    {l : List D} {d : D} (hd : firstMin h l = some d) (hk : keep d) :
    firstMin h (l.filter keep) = some d := by
  induction l with
  | nil => simp [firstMin] at hd
  | cons a l ih =>
    cases ht : firstMin h l with
    | none =>
      have he := firstMin_spec h l
      rw [ht] at he
      subst l
      simp only [firstMin, Option.some.injEq] at hd
      subst d
      simp [hk, firstMin]
    | some b =>
      by_cases hab : h a ≤ h b
      · have he : a = d := by simpa [firstMin, ht, hab] using hd
        subst d
        rw [List.filter_cons_of_pos hk, firstMin]
        cases hs : firstMin h (l.filter keep) with
        | none => rfl
        | some z =>
          have hm := firstMin_spec h (l.filter keep)
          rw [hs] at hm
          have hr := firstMin_spec h l
          rw [ht] at hr
          exact ite_eq_left (hab.trans (hr.2 z (List.mem_filter.mp hm.1).1))
      · have he : b = d := by simpa [firstMin, ht, hab] using hd
        subst b
        have hi := ih ht
        by_cases ha : keep a
        · simp only [List.filter_cons_of_pos ha, firstMin, hi, ite_eq_right hab]
        · rwa [List.filter_cons_of_neg ha]

theorem boundaryRises_mem {D : Type*} (h : D → WithTop ℕ) {c : List D} {a : D}
    (ha : a ∈ boundaryRises h c) : a ∈ c := by
  have H : a ∈ layerCandidates h [c] :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, List.mem_singleton_self _, ha⟩)
  simpa using (mem_layerCandidates h [c] a).mp H

/-- The order on the global candidate list restricts to the clockwise
order of a hole whenever the globally selected dart is in that hole. -/
private theorem firstMin_on_watched_hole {m : BMap} {e : WithHoles m.toRootedMap}
    (F : P63.Frontier e) {c : List m.Dart} {d : m.Dart}
    (hc : c ∈ e.holes) (hdc : d ∈ c) (hd : layerAlgorithm.next m e = some d) :
    let h := fun a => exploredHeight e (m.edge a)
    firstMin h (layerCandidates h [c]) = some d := by
  classical
  let h (a : m.Dart) := exploredHeight e (m.edge a)
  let keep (a : m.Dart) := decide (a ∈ c)
  obtain ⟨l, r, hr⟩ := List.append_of_mem hc
  have H : (l.flatten ++ c ++ r.flatten).Nodup := by
    simpa only [hr, List.flatten_append, List.flatten_cons, List.append_assoc] using F.nodup
  have HL := (List.nodup_append'.mp (List.nodup_append'.mp H).1).2.2
  have HR := (List.nodup_append'.mp H).2.2
  have hl (a : m.Dart) (ha : a ∈ l.flatten) : keep a = false := by
    exact decide_eq_false (List.disjoint_left.mp HL ha)
  have he (a : m.Dart) (ha : a ∈ r.flatten) : keep a = false := by
    exact decide_eq_false (fun h => List.disjoint_left.mp HR (List.mem_append_right _ h) ha)
  have hf (s : List (List m.Dart)) (hs : ∀ a ∈ s.flatten, keep a = false) :
      (riseCandidates h s).filter keep = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    obtain ⟨z, hz, ha⟩ := List.mem_flatMap.mp ha
    rw [hs a (List.mem_flatten.mpr ⟨z, hz, boundaryRises_mem h ha⟩)]
    decide
  have hC : (boundaryRises h c).filter keep = boundaryRises h c :=
    List.filter_eq_self.mpr fun _ ha => decide_eq_true (boundaryRises_mem h ha)
  have hh : (layerCandidates h e.holes).filter keep = layerCandidates h [c] := by
    rw [hr]
    simp only [layerCandidates, List.filter_append, List.flatten_append, List.flatten_cons,
      riseCandidates, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.flatten_nil]
    have hfl : (l.flatMap (boundaryRises h)).filter keep = [] := hf l hl
    have hfr : (r.flatMap (boundaryRises h)).filter keep = [] := hf r he
    have hal : l.flatten.filter keep = [] := List.filter_eq_nil_iff.mpr (fun x hx => by rw [hl x hx]; decide)
    have har : r.flatten.filter keep = [] := List.filter_eq_nil_iff.mpr (fun x hx => by rw [he x hx]; decide)
    have hac : c.filter keep = c := List.filter_eq_self.mpr (fun x hx => decide_eq_true hx)
    simp [hfl, hfr, hal, har, hac, hC]
  have hlocal := firstMin_filter_of_selected h keep hd (decide_eq_true hdc)
  rw [hh] at hlocal
  exact hlocal

/-- The selected dart in an ambient cycle agrees with the focused selection
in a relabelled disk once the order of its boundary heights agrees. -/
theorem largestLayerAlgorithm_next_map_of_global {m u : BMap} {e : WithHoles m.toRootedMap}
    {s : WithHoles u.toRootedMap} (F : P63.Frontier e) (g : u.Dart → m.Dart)
    {b : List u.Dart} {d : u.Dart} (hb : b.map g ∈ e.holes) (hd : d ∈ b)
    (hn : layerAlgorithm.next m e = some (g d))
    (hpick : EdgePeelingAlgorithm.pickLargest s.holes = some b)
    (hinj : Function.Injective g)
    (horder : ∀ a ∈ b, ∀ z ∈ b, exploredHeight e (m.edge (g a)) ≤ exploredHeight e (m.edge (g z)) ↔
      exploredHeight s (u.edge a) ≤ exploredHeight s (u.edge z)) :
    largestLayerAlgorithm.next u s = some d := by
  let h (a : u.Dart) := exploredHeight s (u.edge a)
  let h' (a : m.Dart) := exploredHeight e (m.edge a)
  have he : layerCandidates h' [b.map g] = (layerCandidates h [b]).map g := by
    simp only [layerCandidates, riseCandidates, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.flatten_cons, List.flatten_nil, List.map_append]
    congr 1
    cases b with
    | nil => rfl
    | cons a l =>
      change clockwiseRises h' (g a) ((a :: l).map g) = (clockwiseRises h a (a :: l)).map g
      apply clockwiseRises_map_order
      intro x hx y hy
      have H (z : u.Dart) (hz : z ∈ a :: a :: l) : z ∈ a :: l :=
        (List.mem_cons.mp hz).elim (fun he => he ▸ List.mem_cons_self ..) id
      simpa only [h, h', lt_iff_not_ge] using not_congr (horder y (H y hy) x (H x hx))
  have hmin := firstMin_on_watched_hole F hb (List.mem_map_of_mem hd) hn
  change firstMin h' (layerCandidates h' [b.map g]) = some (g d) at hmin
  rw [he, firstMin_map_order h h' g _ (fun a ha z hz =>
    horder a (by simpa using (mem_layerCandidates h [b] a).mp ha)
      z (by simpa using (mem_layerCandidates h [b] z).mp hz))] at hmin
  change (EdgePeelingAlgorithm.pickLargest s.holes).bind _ = _
  rw [hpick, Option.bind_some]
  change firstMin h (layerCandidates h [b]) = some d
  cases hsel : firstMin h (layerCandidates h [b]) with
  | none => simp [hsel] at hmin
  | some a => exact congrArg some (hinj (Option.some.inj (by simpa [hsel] using hmin)))

/-- An interleaved global step and a focused step agree on their selected
dart whenever both states give the same heights to the sides of the
watched hole. This applies when the focused state already contains
geodesics to all explored faces touching that hole. -/
theorem largestLayerAlgorithm_next_eq_of_global {m : BMap} {e s : WithHoles m.toRootedMap}
    (F : P63.Frontier e) {c : List m.Dart} {d : m.Dart}
    (hc : c ∈ e.holes) (hdc : d ∈ c) (hd : layerAlgorithm.next m e = some d)
    (hc' : c ∈ s.holes) (hlt : ∀ b ∈ s.holes, b ≠ c → b.length < c.length)
    (heq : ∀ a ∈ c, exploredHeight s (m.edge a) = exploredHeight e (m.edge a)) :
    largestLayerAlgorithm.next m s = some d := by
  classical
  have hlocal := firstMin_on_watched_hole F hc hdc hd
  let h (a : m.Dart) := exploredHeight e (m.edge a)
  let h' (a : m.Dart) := exploredHeight s (m.edge a)
  have heq' (a : m.Dart) (ha : a ∈ [c].flatten) : h' a = h a :=
    heq a (by simpa using ha)
  have hC : layerCandidates h' [c] = layerCandidates h [c] := by
    simpa using layerCandidates_map h h' id [c] heq'
  have hM : firstMin h' (layerCandidates h [c]) = firstMin h (layerCandidates h [c]) := by
    simpa using firstMin_map h h' id (layerCandidates h [c]) (fun a ha =>
      heq' a ((mem_layerCandidates ..).mp ha))
  have hp : EdgePeelingAlgorithm.pickLargest s.holes = some c := by
    cases hp : EdgePeelingAlgorithm.pickLargest s.holes with
    | none =>
      exact False.elim ((List.find?_eq_none.mp hp c hc') (decide_eq_true (fun b hb => by
        by_cases he : b = c
        · exact he ▸ le_rfl
        · exact (hlt b hb he).le)))
    | some b =>
      have hb := List.mem_of_find?_eq_some hp
      have hh := of_decide_eq_true ((List.find?_eq_some_iff_append.mp hp).1) c hc'
      by_cases he : b = c
      · exact congrArg some he
      · exact False.elim ((not_lt_of_ge hh) (hlt b hb he))
  change (EdgePeelingAlgorithm.pickLargest s.holes).bind _ = _
  rw [hp, Option.bind_some]
  change firstMin h' (layerCandidates h' [c]) = _
  rw [hC, hM]
  exact hlocal

theorem ExploredPath.height_le {m : RootedMap} {e : WithHoles m} {n : ℕ} {d : m.Dart}
    (h : ExploredPath e n d) : faceHeight m (m.leftFace d) ≤ n := by
  induction h with
  | root => exact (faceHeight_eq_zero _ _).mpr rfl |>.le
  | face _ ih => simpa only [leftFace_face] using ih
  | @cross n d _ _ ih =>
    have H := faceHeight_edge_le m (m.edge d)
    rw [m.edge_edge] at H
    exact H.trans (Nat.add_le_add_right ih 1)

theorem exploredHeight_eq {m : RootedMap} {e : WithHoles m} {d : m.Dart}
    (h : ExploredPath e (faceHeight m (m.leftFace d)) d) :
    exploredHeight e d = (faceHeight m (m.leftFace d) : WithTop ℕ) := by
  classical
  unfold exploredHeight
  apply le_antisymm
  · exact (iInf_le _ (faceHeight m (m.leftFace d))).trans_eq (ite_eq_left h)
  · apply le_iInf
    intro n
    split
    · rename_i hn
      exact WithTop.coe_le_coe.mpr hn.height_le
    · exact le_top

theorem ExploredPath.rotate {m : BMap} {e : WithHoles m.toRootedMap} {n : ℕ} {a b : m.Dart}
    (h : ExploredPath e n a) (hab : m.leftFace b = m.leftFace a) : ExploredPath e n b := by
  obtain ⟨k, hk, rfl⟩ := P63.exists_face_pow hab
  clear hk hab
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.face

theorem ExploredPath.peel {m : BMap} [Finite m.Dart] {e : WithHoles m.toRootedMap}
    (hf : P63.Frontier e) (d : m.Dart) {a : m.Dart} {n : ℕ} (h : ExploredPath e n a) :
    ExploredPath (edgePeel e d) n a := by
  induction h with
  | root => exact .root
  | face _ ih => exact ih.face
  | @cross n a h ha ih =>
    have hg := (P63.isGlued_iff hf (h.mem_sides hf.valid)).mpr ha
    exact ih.cross (hf.isGlued_peel d a hg).2.2

theorem layerAlgorithm_min {m : BMap} {e : WithHoles m.toRootedMap} {d : m.Dart}
    (hh : layerAlgorithm.next m e = some d) :
    ∀ c ∈ e.holes, ∀ a ∈ c, exploredHeight e (m.edge d) ≤ exploredHeight e (m.edge a) := by
  have H := firstMin_spec (fun a => exploredHeight e (m.edge a))
    (layerCandidates (fun a => exploredHeight e (m.edge a)) e.holes)
  change firstMin _ _ = _ at hh
  rw [hh] at H
  exact fun c hc a ha => H.2 a ((mem_layerCandidates ..).mpr (List.mem_flatten.mpr ⟨c, hc, ha⟩))

theorem layerAlgorithm_exhaustive : layerAlgorithm.IsExhaustive := by
  intro m e he hholes hn
  have H := firstMin_spec (fun a => exploredHeight e (m.edge a))
    (layerCandidates (fun a => exploredHeight e (m.edge a)) e.holes)
  change firstMin _ _ = _ at hn
  rw [hn] at H
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil e.holes hholes
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil c
    ((P63.valid_of_edgeReachable (P63.perimeter_pos m) he).nonempty c hc)
  have hm := (mem_layerCandidates (fun a => exploredHeight e (m.edge a)) e.holes a).mpr
    (List.mem_flatten.mpr ⟨c, hc, ha⟩)
  rw [H] at hm
  exact List.not_mem_nil hm

/-- The shortest explored route to each reached face certifies its ambient height
throughout the exploration of a finite map. -/
theorem layerAlgorithm_exploredPath (m : BMap) [Finite m.Dart] (n : ℕ) :
    ∀ a ∈ (layerAlgorithm.explore m n).sides,
      ExploredPath (layerAlgorithm.explore m n) (faceHeight m.toRootedMap (m.leftFace a)) a := by
  induction n with
  | zero =>
    intro a ha
    have he : m.leftFace a = m.externalFace := ha
    rw [he, (faceHeight_eq_zero _ _).mpr rfl]
    exact (ExploredPath.root (e := WithHoles.start m.toRootedMap)).rotate he
  | succ n ih =>
    let e := layerAlgorithm.explore m n
    have hf := P63.frontier_of_reachable (P63.perimeter_pos m) (P63.explore_reachable layerAlgorithm m n)
    rw [EdgePeelingAlgorithm.explore]
    change ∀ a ∈ (match layerAlgorithm.next m e with
      | some d => edgePeel e d
      | none => e).sides, ExploredPath (match layerAlgorithm.next m e with
        | some d => edgePeel e d
        | none => e) (faceHeight m.toRootedMap (m.leftFace a)) a
    cases hd : layerAlgorithm.next m e with
    | none => exact ih
    | some d =>
      intro a ha
      by_cases hold : a ∈ e.sides
      · exact (ih a hold).peel hf d
      · have hface := (Set.mem_insert_iff.mp ha).resolve_right hold
        have hnew : m.leftFace d ∉ e.faces := fun h =>
          hold (show m.leftFace a ∈ e.faces by rwa [hface])
        obtain ⟨c, hc, hdc⟩ := layerAlgorithm.mem_hole m e d hd
        have hright := hf.valid.right_side c hc d hdc
        have hmin (b : List m.Dart) (hb : b ∈ e.holes) (v : m.Dart) (hv : v ∈ b) :
            faceHeight m.toRootedMap (m.leftFace (m.edge d)) ≤
              faceHeight m.toRootedMap (m.leftFace (m.edge v)) := by
          have H := layerAlgorithm_min hd b hb v hv
          rw [exploredHeight_eq (ih _ hright),
            exploredHeight_eq (ih _ (hf.valid.right_side b hb v hv))] at H
          exact WithTop.coe_le_coe.mp H
        have hheight := faceHeight_discovery (P63.explore_reachable layerAlgorithm m n) hnew hmin
        rw [hface, hheight]
        have hpath := (ih _ hright).peel hf d
        have hnot := (hf.peeled_glued ⟨c, hc, hdc⟩).2.2
        rw [m.edge_edge] at hnot
        have hstep := hpath.cross (by rwa [m.edge_edge])
        rw [m.edge_edge] at hstep
        exact hstep.rotate hface

theorem layerAlgorithm_next_min_height (m : BMap) [Finite m.Dart] (n : ℕ) {d : m.Dart}
    (hd : layerAlgorithm.next m (layerAlgorithm.explore m n) = some d) :
    ∀ c ∈ (layerAlgorithm.explore m n).holes, ∀ b ∈ c,
    faceHeight m.toRootedMap (m.leftFace (m.edge d)) ≤
      faceHeight m.toRootedMap (m.leftFace (m.edge b)) := by
  let e := layerAlgorithm.explore m n
  have hv := P63.valid_of_edgeReachable (P63.perimeter_pos m) (P63.explore_reachable layerAlgorithm m n)
  obtain ⟨c, hc, hdc⟩ := layerAlgorithm.mem_hole m e d hd
  intro b hb a ha
  have H := layerAlgorithm_min hd b hb a ha
  rw [exploredHeight_eq (layerAlgorithm_exploredPath m n _ (hv.right_side c hc d hdc)),
    exploredHeight_eq (layerAlgorithm_exploredPath m n _ (hv.right_side b hb a ha))] at H
  exact WithTop.coe_le_coe.mp H

/-- The state-based layer algorithm realizes the frozen ball at each finite radius
on a finite map. -/
theorem layerAlgorithm_attains_dualBall (m : BMap) [Finite m.Dart] (r : ℕ) :
    ∃ n : ℕ, (layerAlgorithm.explore m n).faces = {f | faceHeight m.toRootedMap f ≤ r} ∧
      dualBallCycles m.toRootedMap r =
        {s | ∃ c ∈ (layerAlgorithm.explore m n).holes, s = {d | d ∈ c}} := by
  classical
  let : Fintype m.Dart := Fintype.ofFinite _
  let E := layerAlgorithm.explore m
  let size (n : ℕ) := (Finset.univ.filter fun d : m.Dart => ¬ P63.IsGlued (E n) d).card
  have go (k n : ℕ) (hk : size n = k) (hn : LayerReachable m r (E n)) :
      ∃ j : ℕ, (E j).faces = {f | faceHeight m.toRootedMap f ≤ r} ∧
        dualBallCycles m.toRootedMap r = {s | ∃ c ∈ (E j).holes, s = {d | d ∈ c}} := by
    induction k using Nat.strong_induction_on generalizing n with
    | h k ih =>
      by_cases hstop : ∀ c ∈ (E n).holes, ∀ a ∈ c,
          r ≤ faceHeight m.toRootedMap (m.leftFace (m.edge a))
      · exact ⟨n, hn.faces_eq hstop, hn.cycles_eq hstop⟩
      · simp only [not_forall, not_le, exists_prop] at hstop
        obtain ⟨c, hc, a, ha, hlow⟩ := hstop
        have hholes : (E n).holes ≠ [] := List.ne_nil_of_mem hc
        obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp
          (layerAlgorithm_exhaustive m (E n) hn.edgeReachable hholes)
        have hnext : E (n + 1) = edgePeel (E n) d := by
          exact (by simp only [E, EdgePeelingAlgorithm.explore, hd])
        have hd' := layerAlgorithm.mem_hole m (E n) d hd
        have hmin := layerAlgorithm_next_min_height m n hd
        have hlow' := (hmin c hc a ha).trans_lt hlow
        have hf := P63.frontier_of_reachable (P63.perimeter_pos m) hn.edgeReachable
        have hcard : size (n + 1) < size n := by
          apply Finset.card_lt_card
          rw [hnext]
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨?_, ?_⟩
          · intro b hb
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
            exact hb ∘ hf.isGlued_peel d b
          · intro heq
            have hdmem : m.edge d ∈ Finset.univ.filter fun b => ¬ P63.IsGlued (E n) b := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              intro hg
              exact hg.2.2 (by simpa only [m.edge_edge] using List.mem_flatten.mpr hd')
            rw [← heq] at hdmem
            exact (Finset.mem_filter.mp hdmem).2 (hf.peeled_glued hd')
        rw [hk] at hcard
        exact ih _ hcard _ rfl (hnext ▸ LayerReachable.peel hn hd' hlow' hmin)
  exact go _ 0 rfl .start

/-- The frozen cycles agree with a settled frontier in any completion in which
the explored state has a finite reachable representative. -/
theorem LayerReachable.cycles_eq_of_finite_representative {u m : BMap} [Finite m.Dart] {r : ℕ}
    {e : WithHoles m.toRootedMap} {s : WithHoles u.toRootedMap} {f : m.Dart → u.Dart}
    (hm : EdgeReachable e) (hf : IsIso f e s) (h : LayerReachable u r s)
    (hstop : ∀ c ∈ s.holes, ∀ d ∈ c, r ≤ faceHeight u.toRootedMap (u.leftFace (u.edge d))) :
    dualBallCycles u.toRootedMap r = {t | ∃ c ∈ s.holes, t = {d | d ∈ c}} := by
  have he := P63.frontier_of_reachable (P63.perimeter_pos m) hm
  refine h.cycles_eq_of_links hstop ?_
    (P63.frontier_links_of_same hf he (P63.frontier_chain_of_reachable hm))
  intro a ha has
  obtain ⟨b, hb, rfl⟩ := hf.bijOn.surjOn has
  by_contra hn
  have hno := (cross_allowed_iff hf he.valid hb).mp hn
  have hgl := (P63.isGlued_iff he hb).mpr hno
  rw [across_flatten hf] at ha
  obtain ⟨x, hx, hxa⟩ := List.mem_map.mp ha
  obtain ⟨c, hc, hxc⟩ := List.mem_flatten.mp hx
  have hxb : f (m.edge x) = f (m.edge b) := by
    change u.edge (f (m.edge x)) = f b at hxa
    rw [map_cross hf hb hno, ← hxa, u.edge_edge]
  have hxs := he.valid.right_side c hc x hxc
  have hbs := ((P63.isGlued_edge he b).mpr hgl).1
  exact hgl.2.1 (m.edge.injective (hf.bijOn.injOn hxs hbs hxb) ▸ hx)

end GrowthFragmentationMartingales.T68
