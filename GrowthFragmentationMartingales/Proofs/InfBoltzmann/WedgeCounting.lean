/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.WedgeProgress
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.AdjacentSupport
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.AdjacentGeometry
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.AdjacentLaw

public section

open Set Function Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped Classical ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.InfBoltzmann

open P63

/-- A word agrees with every later exploration once it can be read. -/
theorem readWord_explore_mono {m : BMap} [Finite m.Dart] (A : EdgePeelingAlgorithm)
    {n N : ℕ} (hN : n ≤ N) (w : List Bool) {a b : m.Dart}
    (ha : a ∈ (A.explore m n).sides) (hb : readWord (A.explore m n) w a = some b) :
    readWord (A.explore m N) w a = some b := by
  let e := A.explore m n
  have he := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
  induction w generalizing a with
  | nil => exact hb
  | cons x w ih =>
    cases x
    · exact ih (face_mem_sides.mpr ha) hb
    · have hp : m.edge a ∉ e.holes.flatten := by
        intro h
        simp [readWord, e, h] at hb
      have hg := explore_isGlued_mono (perimeter_pos m) A hN a ((isGlued_iff he ha).mpr hp)
      rw [readWord, ite_eq_right hg.2.2]
      exact ih (he.valid.edge_mem_of_no_hole ha
        (fun _ hc hd => hp (List.mem_flatten.mpr ⟨_, hc, hd⟩)))
        (by simpa only [readWord, ite_eq_right (show m.edge a ∉ (A.explore m n).holes.flatten from hp)] using hb)

theorem vertexTarget_not_internal {m : BMap} {e : WithHoles m.toRootedMap} {a d : m.Dart}
    (h : VertexTarget e a d) : m.origin a ∉ internalVertexSet e := by
  obtain ⟨i, _, rfl, hm⟩ := h
  intro hi
  have hor := origin_vertex_iterate m.toRootedMap a i
  exact ((internalVertexSet_iff_glued.mp hi) _ hor).2.2 hm

/-- Completion of a priority depends only on the explored state. -/
@[expose] def ClosedPriority {m : BMap} (e : WithHoles m.toRootedMap) (k : ℕ) : Prop :=
  ∃ (w : List Bool) (a : m.Dart), Encodable.encode w = k ∧
    readWord e w (m.edge m.root) = some a ∧ m.origin a ∈ internalVertexSet e

theorem closedPriority_explore_mono {m : BMap} [Finite m.Dart] (A : EdgePeelingAlgorithm)
    {n N : ℕ} (hN : n ≤ N) {k : ℕ} :
    ClosedPriority (A.explore m n) k → ClosedPriority (A.explore m N) k := by
  rintro ⟨w, a, rfl, hw, hc⟩
  have h := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
  exact ⟨w, a, rfl, readWord_explore_mono A hN w h.valid.root_side hw,
    internalVertexSet_iff_glued.mpr (fun d hd =>
      explore_isGlued_mono (perimeter_pos m) A hN d ((internalVertexSet_iff_glued.mp hc) d hd))⟩

theorem closedPriority_of_same {m u : BMap} [Finite m.Dart] [Finite u.Dart]
    {e : WithHoles m.toRootedMap} {s : WithHoles u.toRootedMap}
    (he : Frontier e) (hs : Frontier s) (h : e.Same s) {k : ℕ} :
    ClosedPriority e k → ClosedPriority s k := by
  obtain ⟨f, hf⟩ := h
  rintro ⟨w, a, hw, ha, hc⟩
  have hr := readWord_map hf he.valid w he.valid.root_side
  rw [hf.root, ha, Option.map_some] at hr
  refine ⟨w, f a, hw, hr, ?_⟩
  by_contra hn
  obtain ⟨d, hd⟩ := exists_vertexTarget hs (readWord_side hs.valid w hs.valid.root_side hr) hn
  have ht := candidate_map (same_symm he.valid hs.valid ⟨f, hf⟩).choose_spec hs.valid
    (show WedgeCandidate s k d from ⟨w, f a, hw, hr, hd⟩)
  obtain ⟨v, b, hv, hb, ht⟩ := ht
  have hew : v = w := Encodable.encode_injective (hv.trans hw.symm)
  subst v
  have hea : b = a := Option.some.inj (hb.symm.trans ha)
  subst b
  exact vertexTarget_not_internal ht hc

/-- The selected adjacent identification closes its priority and has a
uniform probability whenever the chosen hole has half-perimeter at least two. -/
theorem exists_child_closing_priority {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (ν : Measure (HistoryPath wedgeAlgorithm ℓ))
    (hlim : ∀ n e, Tendsto (fun N => boltzmannSized q ℓ N e.val) atTop (𝓝 (ν {x | x.val n = e})))
    {m : BMap} [Finite m.Dart] (hp : m.perimeter = 2 * ℓ) (n : ℕ)
    {k : ℕ} {d : m.Dart} (hk : WedgeCandidate (wedgeAlgorithm.explore m n) k d)
    (hd : wedgeAlgorithm.next m (wedgeAlgorithm.explore m n) = some d)
    {i : Fin (wedgeAlgorithm.explore m n).holes.length}
    (hi : d ∈ (wedgeAlgorithm.explore m n).holes[i])
    (hl : 2 ≤ (wedgeAlgorithm.explore m n).holes[i].length / 2) :
    ∃ (u : BMap) (_ : Finite u.Dart) (hu : u.perimeter = 2 * ℓ),
      historyParent wedgeAlgorithm n ℓ (finiteHistory wedgeAlgorithm (n + 1) u hu) =
        finiteHistory wedgeAlgorithm n m hp ∧
      ClosedPriority (wedgeAlgorithm.explore u (n + 1)) k ∧
      ENNReal.ofReal (γ / 2) * ν {x | x.val n = finiteHistory wedgeAlgorithm n m hp} ≤
        ν {x | x.val (n + 1) = finiteHistory wedgeAlgorithm (n + 1) u hu} := by
  obtain ⟨u, hfin, hu, f, hf, d', i', l, rfl, hnext, hmem, hafter, hlen⟩ :=
    exists_adjacent_child wedgeAlgorithm n hd hi (by omega)
  let : Finite u.Dart := hfin
  have hu' := hu.trans hp
  have hm := frontier_of_reachable (perimeter_pos m) (explore_reachable wedgeAlgorithm m n)
  obtain ⟨w, a, rfl, hw, ht⟩ := candidate_map hf hm.valid hk
  have he := explore_reachable wedgeAlgorithm u n
  have hfront := frontier_of_reachable (perimeter_pos u) he
  have hclosed := vertexTarget_closed_of_adjacent he ht (List.getElem_mem i'.isLt) hmem hafter
  have heq : wedgeAlgorithm.explore u (n + 1) =
      edgePeel (wedgeAlgorithm.explore u n) (across f d) := by
    rw [EdgePeelingAlgorithm.explore, hnext]
  have hparent := finiteHistory_eq_of_same wedgeAlgorithm n hp hu' ⟨f, hf⟩
  refine ⟨u, hfin, hu', (historyParent_finiteHistory wedgeAlgorithm n u hu').trans hparent.symm,
    ⟨w, a, rfl, readWord_explore_mono wedgeAlgorithm (Nat.le_succ n) w hfront.valid.root_side hw,
      heq.symm ▸ hclosed⟩, ?_⟩
  have hlong : 2 ≤ (wedgeAlgorithm.explore u n).holes[i'].length / 2 := by rwa [hlen]
  obtain ⟨hn, hper⟩ := adjacent_hole_lengths hfront hmem hafter hlong
  have hOpp : u.edge (across f d) ∈ (wedgeAlgorithm.explore u n).holes[i'] := by
    have H := cons_after hmem
    rw [hafter] at H
    have hh : u.edge (across f d) ∈ across f d :: u.edge (across f d) :: l :=
      List.mem_cons_of_mem _ List.mem_cons_self
    rwa [H, List.mem_rotate] at hh
  have hside := hfront.valid.right_side _ (List.getElem_mem i'.isLt) _ hOpp
  rw [u.edge_edge] at hside
  have hweight := tildeWeight_identification q hside
  rw [hparent]
  let H (s : WithHoles u.toRootedMap) : Prop :=
    ∃ hn : s.holes.length = (wedgeAlgorithm.explore u n).holes.length,
      ∀ j : Fin s.holes.length, s.holes[j].length / 2 =
        if Fin.cast hn j = i' then (wedgeAlgorithm.explore u n).holes[i'].length / 2 - 1
        else (wedgeAlgorithm.explore u n).holes[Fin.cast hn j].length / 2
  have hh : H (edgePeel (wedgeAlgorithm.explore u n) (across f d)) := ⟨hn, hper⟩
  obtain ⟨hn', hper'⟩ := show H (wedgeAlgorithm.explore u (n + 1)) from heq.symm ▸ hh
  exact shorter_hole_path_mass_lower_bound hq ν hlim n hu' hn' i' hlong hper'
    (by simpa only [heq] using hweight)

/-- Realize a fixed positive-weight discovery in a hole of half-perimeter
one with a uniform lower bound on its limiting probability. -/
theorem exists_discovery_child_with_mass {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {k : ℕ} (hk : 0 < k) (hqk : q k ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {A : EdgePeelingAlgorithm} {ℓ : ℕ} (ν : Measure (HistoryPath A ℓ))
        (_ : ∀ n e, Tendsto (fun N => boltzmannSized q ℓ N e.val) atTop (𝓝 (ν {x | x.val n = e})))
        {m : BMap} [Finite m.Dart] (hp : m.perimeter = 2 * ℓ) (n : ℕ)
        {d : m.Dart} (_ : A.next m (A.explore m n) = some d)
        {i : Fin (A.explore m n).holes.length} (_ : d ∈ (A.explore m n).holes[i])
        (_ : (A.explore m n).holes[i].length = 2),
        ∃ (u : BMap) (_ : Finite u.Dart) (hu : u.perimeter = 2 * ℓ)
            (f : m.Dart → u.Dart), IsIso f (A.explore m n) (A.explore u n) ∧
          ∃ i' : Fin (A.explore u n).holes.length,
            A.next u (A.explore u n) = some (across f d) ∧
            across f d ∈ (A.explore u n).holes[i'] ∧
            (A.explore u n).holes[i'].length = 2 ∧
            across f d ∉ (A.explore u n).sides ∧
            minimalPeriod u.face (across f d) = 2 * k ∧
            historyParent A n ℓ (finiteHistory A (n + 1) u hu) = finiteHistory A n m hp ∧
            ENNReal.ofReal δ * ν {x | x.val n = finiteHistory A n m hp} ≤
              ν {x | x.val (n + 1) = finiteHistory A (n + 1) u hu} := by
  obtain ⟨δ, hδ, hBound⟩ := discovery_one_path_mass_lower_bound hq hk hqk
  refine ⟨δ, hδ, ?_⟩
  intro A ℓ ν hlim m _ hp n d hd i hi hlen
  obtain ⟨u, hfin, hu, f, hf, i', hnext, hmem, hlen', hnew, hdegree⟩ :=
    exists_discovery_child_of_two A n hd hi hlen hk
  let : Finite u.Dart := hfin
  have hu' := hu.trans hp
  have hs : A.explore u (n + 1) = edgePeel (A.explore u n) (across f d) := by
    rw [EdgePeelingAlgorithm.explore, hnext]
  have hfront := frontier_of_reachable (perimeter_pos u) (explore_reachable A u n)
  obtain ⟨hn, hper⟩ := discovery_hole_lengths hfront hnew hmem
  have hweight := tildeWeight_discovery q hfront hnew
  rw [hdegree, show 2 * k / 2 = k by omega] at hweight
  have hparent := finiteHistory_eq_of_same A n hp hu' ⟨f, hf⟩
  refine ⟨u, hfin, hu', f, hf, i', hnext, hmem, hlen', hnew, hdegree,
    (historyParent_finiteHistory A n u hu').trans hparent.symm, ?_⟩
  rw [hparent]
  let H (s : WithHoles u.toRootedMap) : Prop :=
    ∃ hn : s.holes.length = (A.explore u n).holes.length,
      ∀ j : Fin s.holes.length, s.holes[j].length / 2 =
        if Fin.cast hn j = i' then k else (A.explore u n).holes[Fin.cast hn j].length / 2
  have hh : H (edgePeel (A.explore u n) (across f d)) := by
    refine ⟨hn, fun j => ?_⟩
    rw [hper j, hdegree]
    split
    · rename_i he
      have hh := congrArg (fun t : Fin (A.explore u n).holes.length =>
        (A.explore u n).holes[t].length) he
      change (A.explore u n).holes[Fin.cast hn j].length = _ at hh
      rw [hh, hlen']
      omega
    · rw [Nat.add_zero]
  obtain ⟨hn', hper'⟩ := show H (A.explore u (n + 1)) from hs.symm ▸ hh
  exact hBound ν hlim n hu' hn' i' (by rw [hlen']) hper' (by simpa only [hs] using hweight)

/-- After a discovery the first unsettled crossing at the same vertex
is along the next dart of the new face. -/
theorem vertexTarget_discovery {m : BMap} [Finite m.Dart] {e : WithHoles m.toRootedMap}
    (h : Frontier e) {a d : m.Dart} (ha : a ∈ e.sides) (ht : VertexTarget e a d)
    {c : List m.Dart} (hc : c ∈ e.holes) (hd : d ∈ c) (hnew : d ∉ e.sides)
    (hdeg : 2 ≤ minimalPeriod m.face d) :
    VertexTarget (edgePeel e d) a (m.edge (m.face d)) := by
  obtain ⟨j, hj, heq, _⟩ := ht
  have H (i : ℕ) (hi : i ≤ j) : m.vertex^[i] a ∈ e.sides := by
    induction i with
    | zero => exact ha
    | succ i ih =>
      have hside := ih (by omega)
      have hno : ∀ l ∈ e.holes, m.edge (m.vertex^[i] a) ∉ l :=
        fun l hl hmem => hj i (by omega) (List.mem_flatten.mpr ⟨l, hl, hmem⟩)
      have hstep : m.vertex (m.vertex^[i] a) = m.face (m.edge (m.vertex^[i] a)) := by
        change _ = m.vertex (m.edge (m.edge _))
        rw [m.edge_edge]
      rw [Function.iterate_succ_apply', hstep]
      exact face_mem_sides.mpr (h.valid.edge_mem_of_no_hole hside hno)
  have he : m.vertex^[j] a = m.edge d := by rw [heq, m.edge_edge]
  have hstep : m.vertex^[j + 1] a = m.face d := by
    rw [Function.iterate_succ_apply', he]
    rfl
  have hne : m.face d ≠ d := by
    intro he'
    have hper : IsPeriodicPt m.face 1 d := he'
    have hh := Nat.dvd_one.mp hper.minimalPeriod_dvd
    omega
  refine ⟨j + 1, fun i hi => ?_, by rw [hstep], ?_⟩
  · by_cases hie : i = j
    · rw [hie, he]
      exact (h.peeled_glued ⟨c, hc, hd⟩).2.2
    · exact (h.isGlued_peel _ _ ((isGlued_iff h (H i (by omega))).mpr
        (hj i (by omega)))).2.2
  · exact opposite_mem_after_discovery hc hd hnew (leftFace_face d) hne

/-- The newly exposed wedge lies in the enlarged hole. -/
theorem discovery_wedge_hole {m : BMap} {e : WithHoles m.toRootedMap} {d : m.Dart}
    {i : Fin e.holes.length} (hi : d ∈ e.holes[i]) (hnew : d ∉ e.sides)
    (hdeg : 2 ≤ minimalPeriod m.face d) :
    ∃ j : Fin (edgePeel e d).holes.length,
      m.edge (m.face d) ∈ (edgePeel e d).holes[j] ∧
      (edgePeel e d).holes[j].length =
        e.holes[i].length + (minimalPeriod m.face d - 2) := by
  let L := minimalPeriod m.face d - 1
  let rep (l : List m.Dart) : List m.Dart := if d ∈ l then
      (List.range L).map (fun a => m.edge ((m.face ^ (L - a)) d)) ++ after d l else l
  have hlist : (edgePeel e d).holes = e.holes.map rep := by
    change e.holes.flatMap _ = _
    rw [List.map_eq_flatMap]
    apply List.flatMap_congr
    intro c _
    by_cases h : d ∈ c
    · simp only [rep, ite_eq_left h, peelHole, ite_eq_right (show m.leftFace d ∉ e.faces from hnew), L]
    · simp only [rep, ite_eq_right h]
  have hn := (congrArg List.length hlist).trans (List.length_map _)
  let j := Fin.cast hn.symm i
  have hget : (edgePeel e d).holes[j] = rep e.holes[i] := by
    have H := congrArg (fun l : List (List m.Dart) => l[i.val]?) hlist
    rw [List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < (edgePeel e d).holes.length from j.isLt)] at H
    exact Option.some.inj H
  refine ⟨j, ?_, ?_⟩
  · rw [hget]
    dsimp only [rep]
    rw [ite_eq_left hi]
    apply List.mem_append_left
    apply List.mem_map.mpr
    refine ⟨L - 1, List.mem_range.mpr (by dsimp [L]; omega), ?_⟩
    rw [show L - (L - 1) = 1 by dsimp [L]; omega, pow_one]
  · rw [hget]
    dsimp only [rep]
    rw [ite_eq_left hi, List.length_append, List.length_map, List.length_range]
    have hlen := congrArg List.length (cons_after hi)
    simp only [List.length_cons, List.length_rotate] at hlen
    have hh (a b p : ℕ) (hab : a + 1 = b) (hp : 2 ≤ p) :
        p - 1 + a = b + (p - 2) := by omega
    exact hh _ _ _ hlen hdeg

/-- The critical first-moment identity forces positive weight at some
half-degree at least two. -/
theorem exists_positive_nondigon_weight {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) :
    ∃ k : ℕ, 2 ≤ k ∧ q k ≠ 0 := by
  by_contra hn
  push Not at hn
  have hcrit := hq.2.2.2.2.2.2.2.2
  have hz (j : ℕ) :
      ((Nat.choose (2 * j + 1) (j + 1) : ℝ≥0∞) * (q (j + 1) : ℝ≥0∞) * (j : ℝ≥0∞) *
          ENNReal.ofReal (1 / (4 * γ)) ^ (j + 1)) = 0 := by
    cases j with
    | zero => simp
    | succ j => simp [hn _ (by omega : 2 ≤ j + 1 + 1)]
  simp only [hz, tsum_zero, zero_ne_one] at hcrit

/-- A priority is readable once its word can be followed using settled
crossings. -/
@[expose] def ReadablePriority {m : BMap} (e : WithHoles m.toRootedMap) (k : ℕ) : Prop :=
  ∃ (w : List Bool) (a : m.Dart), Encodable.encode w = k ∧ readWord e w (m.edge m.root) = some a

theorem readablePriority_explore_mono {m : BMap} [Finite m.Dart] (A : EdgePeelingAlgorithm)
    {n N : ℕ} (hN : n ≤ N) {k : ℕ} (hk : ReadablePriority (A.explore m n) k) :
    ReadablePriority (A.explore m N) k := by
  obtain ⟨w, a, rfl, hw⟩ := hk
  have h := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
  exact ⟨w, a, rfl, readWord_explore_mono A hN w h.valid.root_side hw⟩

theorem readablePriority_of_same {m u : BMap} {e : WithHoles m.toRootedMap}
    {s : WithHoles u.toRootedMap} (he : Valid e) (h : e.Same s) {k : ℕ}
    (hk : ReadablePriority e k) : ReadablePriority s k := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨w, a, rfl, hw⟩ := hk
  have hr := readWord_map hf he w he.root_side
  rw [hf.root, hw, Option.map_some] at hr
  exact ⟨w, f a, rfl, hr⟩

/-- Count both readable and completed priorities so that a newly readable
word also gives progress. -/
noncomputable def priorityCount {m : BMap} (e : WithHoles m.toRootedMap) (B : ℕ) : ℕ :=
  ((Finset.range (B + 1)).filter (ReadablePriority e)).card +
    ((Finset.range (B + 1)).filter (ClosedPriority e)).card

theorem priorityCount_le {m : BMap} (e : WithHoles m.toRootedMap) (B : ℕ) :
    priorityCount e B ≤ 2 * (B + 1) := by
  have h₁ := Finset.card_filter_le (s := Finset.range (B + 1)) (p := ReadablePriority e)
  have h₂ := Finset.card_filter_le (s := Finset.range (B + 1)) (p := ClosedPriority e)
  simp only [Finset.card_range] at h₁ h₂
  unfold priorityCount
  omega

theorem priorityCount_explore_mono {m : BMap} [Finite m.Dart] (A : EdgePeelingAlgorithm)
    {n N : ℕ} (hn : n ≤ N) (B : ℕ) :
    priorityCount (A.explore m n) B ≤ priorityCount (A.explore m N) B := by
  apply add_le_add <;> apply Finset.card_le_card
  · exact Finset.monotone_filter_right _ fun _ _ h => readablePriority_explore_mono A hn h
  · exact Finset.monotone_filter_right _ fun _ _ h => closedPriority_explore_mono A hn h

theorem priorityCount_eq_of_same {m u : BMap} [Finite m.Dart] [Finite u.Dart]
    {e : WithHoles m.toRootedMap} {s : WithHoles u.toRootedMap}
    (he : Frontier e) (hs : Frontier s) (h : e.Same s) (B : ℕ) :
    priorityCount e B = priorityCount s B := by
  have h' := same_symm he.valid hs.valid h
  have hr : ReadablePriority e = ReadablePriority s := by
    funext k
    exact propext ⟨readablePriority_of_same he.valid h, readablePriority_of_same hs.valid h'⟩
  have hc : ClosedPriority e = ClosedPriority s := by
    funext k
    exact propext ⟨closedPriority_of_same he hs h, closedPriority_of_same hs he h'⟩
  simp only [priorityCount, hr, hc]

theorem priorityCount_lt_of_readable {m : BMap} [Finite m.Dart] (A : EdgePeelingAlgorithm)
    {n N B k : ℕ} (hn : n ≤ N) (hk : k ≤ B)
    (h₁ : ¬ ReadablePriority (A.explore m n) k) (h₂ : ReadablePriority (A.explore m N) k) :
    priorityCount (A.explore m n) B < priorityCount (A.explore m N) B := by
  apply add_lt_add_of_lt_of_le
  · apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.monotone_filter_right _ (fun _ _ h =>
      readablePriority_explore_mono A hn h), ?_⟩
    intro he
    have hh := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), h₂⟩
    rw [← he] at hh
    exact h₁ (Finset.mem_filter.mp hh).2
  · exact Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h =>
      closedPriority_explore_mono A hn h)

theorem priorityCount_lt_of_closed {m : BMap} [Finite m.Dart] (A : EdgePeelingAlgorithm)
    {n N B k : ℕ} (hn : n ≤ N) (hk : k ≤ B)
    (h₁ : ¬ ClosedPriority (A.explore m n) k) (h₂ : ClosedPriority (A.explore m N) k) :
    priorityCount (A.explore m n) B < priorityCount (A.explore m N) B := by
  apply add_lt_add_of_le_of_lt
  · exact Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h =>
      readablePriority_explore_mono A hn h)
  · apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.monotone_filter_right _ (fun _ _ h =>
      closedPriority_explore_mono A hn h), ?_⟩
    intro he
    have hh := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), h₂⟩
    rw [← he] at hh
    exact h₁ (Finset.mem_filter.mp hh).2

/-- If discovery does not make a smaller priority readable, the algorithm
continues to work on the same vertex, now in the enlarged hole. -/
theorem nextWedge_after_discovery {m : BMap} [Finite m.Dart] {n k : ℕ} {d : m.Dart}
    (hk : WedgeCandidate (wedgeAlgorithm.explore m n) k d)
    (hmin : ∀ j < k, ¬ ∃ b, WedgeCandidate (wedgeAlgorithm.explore m n) j b)
    {i : Fin (wedgeAlgorithm.explore m n).holes.length}
    (hi : d ∈ (wedgeAlgorithm.explore m n).holes[i])
    (hnew : d ∉ (wedgeAlgorithm.explore m n).sides)
    (hdeg : 2 ≤ minimalPeriod m.face d)
    (hread : ∀ j < k, ReadablePriority (wedgeAlgorithm.explore m (n + 1)) j →
      ReadablePriority (wedgeAlgorithm.explore m n) j) :
    WedgeCandidate (wedgeAlgorithm.explore m (n + 1)) k (m.edge (m.face d)) ∧
      wedgeAlgorithm.next m (wedgeAlgorithm.explore m (n + 1)) = some (m.edge (m.face d)) := by
  let e := wedgeAlgorithm.explore m n
  let s := wedgeAlgorithm.explore m (n + 1)
  have he := frontier_of_reachable (perimeter_pos m) (explore_reachable wedgeAlgorithm m n)
  have hnext : wedgeAlgorithm.next m e = some d := nextWedge_eq_some_of_minimal hk hmin
  have heq : s = edgePeel e d := by
    change wedgeAlgorithm.explore m (n + 1) = _
    rw [EdgePeelingAlgorithm.explore, hnext]
  obtain ⟨w, a, rfl, hw, ht⟩ := hk
  have hs : WedgeCandidate s (Encodable.encode w) (m.edge (m.face d)) :=
    ⟨w, a, rfl, readWord_explore_mono wedgeAlgorithm (Nat.le_succ n) w he.valid.root_side hw,
      heq.symm ▸ vertexTarget_discovery he (readWord_side he.valid w he.valid.root_side hw)
        ht (List.getElem_mem i.isLt) hi hnew hdeg⟩
  refine ⟨hs, nextWedge_eq_some_of_minimal hs ?_⟩
  intro j hj
  rintro ⟨b, v, t, hv, ht, hbt⟩
  obtain ⟨v', t', hv', ht'⟩ := hread j hj ⟨v, t, hv, ht⟩
  have hvv := Encodable.encode_injective (hv'.trans hv.symm)
  subst v'
  have htt := Option.some.inj ((readWord_explore_mono wedgeAlgorithm (Nat.le_succ n) v
    he.valid.root_side ht').symm.trans ht)
  subst t'
  have hun : m.origin t ∉ internalVertexSet e := fun hc =>
    vertexTarget_not_internal hbt
      (internalVertexSet_iff_glued.mpr (fun x hx =>
        explore_isGlued_mono (perimeter_pos m) wedgeAlgorithm (Nat.le_succ n) x
          ((internalVertexSet_iff_glued.mp hc) x hx)))
  obtain ⟨d', hd'⟩ := exists_vertexTarget he (readWord_side he.valid v he.valid.root_side ht') hun
  exact hmin j hj ⟨d', v, t, hv, ht', hd'⟩

end GrowthFragmentationMartingales.InfBoltzmann
