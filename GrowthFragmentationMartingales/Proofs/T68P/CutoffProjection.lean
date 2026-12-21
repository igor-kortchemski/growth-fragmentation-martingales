/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.LocalRewrite
public import GrowthFragmentationMartingales.Proofs.T68P.LayerProjection
public import GrowthFragmentationMartingales.Proofs.T68P.LargestWatch

/-!
While the root has only one retained daughter, the cutoff layer peels
the same darts as the root watch in the full layer. It leaves all the
small siblings on its frontier. Their predicted volume is therefore
available after any later cutoff-layer peel.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68P

open T68 P63 T68W

/-- Small holes persist throughout the cutoff exploration. -/
theorem mem_cutoff_holes_of_small {m : BMap} [Finite m.Dart] {K i j : ℕ}
    (hij : i ≤ j) {c : List m.Dart} (hc : c ∈ ((cutoffLayerAlgorithm K).explore m i).holes)
    (hK : c.length / 2 ≤ K) :
    c ∈ ((cutoffLayerAlgorithm K).explore m j).holes := by
  induction j, hij using Nat.le_induction with
  | base => exact hc
  | succ j _ ih =>
    apply hole_mem_until_watched_peel (Nat.le_succ j) ih
    intro n hnj hn d hdc hd
    have he : n = j := by omega
    subst n
    exact (Nat.not_lt_of_ge hK)
      (localDart_of_cutoffLayerAlgorithm K j hd ih hdc).1

private theorem cutoff_next_eq_of_unique_large {m : BMap} [Finite m.Dart] {K i j : ℕ}
    {c : List m.Dart} {d : m.Dart} (hC : c ∈ ((cutoffLayerAlgorithm K).explore m i).holes)
    (hG : c ∈ (layerAlgorithm.explore m j).holes)
    (hlarge : K < c.length / 2)
    (hunique : ∀ b ∈ ((cutoffLayerAlgorithm K).explore m i).holes,
      K < b.length / 2 → b = c)
    (hdc : d ∈ c) (hd : layerAlgorithm.next m (layerAlgorithm.explore m j) = some d) :
    (cutoffLayerAlgorithm K).next m ((cutoffLayerAlgorithm K).explore m i) = some d := by
  let C := cutoffLayerAlgorithm K
  have hn := (cutoffLayerAlgorithm_none_iff (explore_reachable C m i) K).not.mpr
    (fun h => hlarge.not_ge (h c hC))
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hn
  obtain ⟨b, hb, hab, hs⟩ := cutoffLayerAlgorithm_peels_large ha
  have hac : a ∈ c := hunique b hb hs ▸ hab
  have H := (localDart_of_cutoffLayerAlgorithm K i ha hC hac).2
  rw [localDart_of_layerAlgorithm j hd hG hdc] at H
  exact ha.trans (congrArg some (Option.some.inj H).symm)

/-- Every noncontinuing daughter in a live largest step contributes
exactly the perimeter decrement less the consumed edge. -/
theorem root_sibling_halfPerimeter_eq_drop {m : BMap} [Finite m.Dart] {i : ℕ}
    (W : WatchedPeel layerAlgorithm m EdgePeelingAlgorithm.pickLargest i) {b : List m.Dart}
    (hb : b ∈ T68W.localDaughters m W.cycle W.dart) (hne : b ≠ W.daughter) :
    layerAlgorithm.perimLargest m i =
      layerAlgorithm.perimLargest m (i + 1) + b.length / 2 + 1 := by
  let A := layerAlgorithm
  let e := A.explore m W.time
  have hpick (l : List (List m.Dart)) (c : List m.Dart) :
      EdgePeelingAlgorithm.pickLargest l = some c → c ∈ l := fun h => List.mem_of_find?_eq_some h
  have hc := W.cycle_mem hpick
  have F := frontier_of_reachable (perimeter_pos m) (explore_reachable A m W.time)
  have hD := hpick _ _ W.daughter_eq
  rw [localDaughters_eq F hc W.dart_mem] at hb
  have hb' : b ∈ (A.explore m (W.time + 1)).holes := by
    rw [EdgePeelingAlgorithm.explore, W.next_eq]
    exact List.mem_flatMap.mpr ⟨W.cycle, hc, by rwa [ite_eq_left W.dart_mem]⟩
  have F' := frontier_of_reachable (perimeter_pos m) (explore_reachable A m (W.time + 1))
  have hEven (c : List m.Dart) (hc : c ∈ (A.explore m (W.time + 1)).holes) :
      ∃ k : ℕ, c.length = 2 * k := by
    obtain ⟨k, hk⟩ := cutRootedMap_even_perimeter F' hc
    rw [cutRootedMap_perimeter] at hk
    exact ⟨k, by omega⟩
  obtain ⟨u, hu⟩ := hEven b hb'
  obtain ⟨v, hv⟩ := hEven W.daughter (W.daughter_mem hpick)
  have hf : m.leftFace W.dart ∈ e.faces := by
    by_contra hn
    rw [peelHole, ite_eq_right hn] at hb hD
    exact hne ((List.mem_singleton.mp hb).trans (List.mem_singleton.mp hD).symm)
  have hop : m.edge W.dart ∈ after W.dart W.cycle := by
    have H : m.edge W.dart ∈ W.dart :: after W.dart W.cycle := by
      rw [cons_after W.dart_mem, List.mem_rotate]
      exact F.opposite_mem hc W.dart_mem hf
    exact (List.mem_cons.mp H).resolve_left (m.edge_ne _)
  have hlen := congrArg List.length (show after W.dart W.cycle =
    gluingFront W.dart W.cycle ++ m.edge W.dart :: gluingBack W.dart W.cycle from split_arc_at hop)
  have hlen' := congrArg List.length (cons_after W.dart_mem)
  simp only [List.length_append, List.length_cons] at hlen
  simp only [List.length_cons, List.length_rotate] at hlen'
  rw [peelHole_eq_gluingDaughters hf] at hb hD
  have hb'' := (List.mem_filter.mp hb).1
  have hD' := (List.mem_filter.mp hD).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'' hD'
  have hsize : W.cycle.length = b.length + W.daughter.length + 2 := by
    rcases hb'' with h | h <;> rcases hD' with h' | h'
    · exact (hne (h.trans h'.symm)).elim
    · rw [h, h']; omega
    · rw [h, h']; omega
    · exact (hne (h.trans h'.symm)).elim
  simp only [EdgePeelingAlgorithm.perimLargest, EdgePeelingAlgorithm.distHalfPerim,
    W.start_eq, W.succ_eq, Option.map_some, Option.getD_some]
  omega

/-- The unique-above-cutoff conditions used by the cutoff replay can
be read from the raw largest perimeter before the first retained split. -/
theorem exists_watchedPeel_of_retained_perimeter_step {m : BMap} [Finite m.Dart]
    {i K : ℕ} (hpre : K < layerAlgorithm.perimLargest m i)
    (hpost : K < layerAlgorithm.perimLargest m (i + 1))
    (hdrop : layerAlgorithm.perimLargest m i ≤ layerAlgorithm.perimLargest m (i + 1) + K + 1) :
    ∃ W : WatchedPeel layerAlgorithm m EdgePeelingAlgorithm.pickLargest i,
      K < W.daughter.length / 2 ∧
        ∀ b ∈ T68W.localDaughters m W.cycle W.dart, K < b.length / 2 → b = W.daughter := by
  let A := layerAlgorithm
  cases he : A.distSeq m EdgePeelingAlgorithm.pickLargest i with
  | mk r opt =>
    cases opt with
    | none =>
      simp [A, EdgePeelingAlgorithm.perimLargest, EdgePeelingAlgorithm.distHalfPerim, he] at hpre
    | some c =>
      obtain ⟨j, ⟨T⟩⟩ := P66.exists_largestPeel layerAlgorithm_exhaustive he
      let out := peelHole (A.explore m j).faces T.dart (after T.dart T.cycle)
      have hnext : A.distSeq m EdgePeelingAlgorithm.pickLargest (i + 1) =
          (j + 1, EdgePeelingAlgorithm.pickLargest out) :=
        distSeq_succ_of_first A m _ T.start_eq T.start_le T.next_eq T.dart_mem T.first
      have hn : EdgePeelingAlgorithm.pickLargest out ≠ none := by
        intro hz
        rw [hz] at hnext
        simp [A, EdgePeelingAlgorithm.perimLargest, EdgePeelingAlgorithm.distHalfPerim, hnext] at hpost
      obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp hn
      let W : WatchedPeel A m EdgePeelingAlgorithm.pickLargest i :=
        ⟨T.start, j, T.cycle, T.dart, d, T.start_eq, T.start_le, T.next_eq, T.dart_mem, T.first, hd⟩
      have hsize : A.perimLargest m (i + 1) = W.daughter.length / 2 := by
        simp only [EdgePeelingAlgorithm.perimLargest, EdgePeelingAlgorithm.distHalfPerim, W.succ_eq,
          Option.map_some, Option.getD_some]
      refine ⟨W, hsize ▸ hpost, fun b hb hbig => ?_⟩
      by_contra hne
      have h := root_sibling_halfPerimeter_eq_drop W hb hne
      omega

/-- Every largest-watch drop greater than the single-edge contribution
has a positive-perimeter sibling in the actual layer geometry. -/
theorem exists_root_sibling_of_live_drop {m : BMap} [Finite m.Dart] {i : ℕ}
    (W : WatchedPeel layerAlgorithm m EdgePeelingAlgorithm.pickLargest i)
    (hdrop : layerAlgorithm.perimLargest m (i + 1) + 1 < layerAlgorithm.perimLargest m i) :
    ∃ b ∈ T68W.localDaughters m W.cycle W.dart, b ≠ W.daughter := by
  let A := layerAlgorithm
  have hpick (l : List (List m.Dart)) (c : List m.Dart) :
      EdgePeelingAlgorithm.pickLargest l = some c → c ∈ l := fun h => List.mem_of_find?_eq_some h
  have hc := W.cycle_mem hpick
  have F := frontier_of_reachable (perimeter_pos m) (explore_reachable A m W.time)
  obtain ⟨o, ho⟩ := P66.exists_orderedPeel W.next_eq hc W.dart_mem
  have hnext := ho.perimLargest_succ W.start_eq W.start_le W.next_eq W.dart_mem W.first
  have hpre : A.perimLargest m i = W.cycle.length / 2 := by
    change layerAlgorithm.perimLargest m i = _
    simp only [EdgePeelingAlgorithm.perimLargest, EdgePeelingAlgorithm.distHalfPerim, W.start_eq,
      Option.map_some, Option.getD_some]
  cases o with
  | discovery k =>
    change A.perimLargest m (i + 1) = W.cycle.length / 2 + k at hnext
    change A.perimLargest m (i + 1) + 1 < A.perimLargest m i at hdrop
    omega
  | gluing a b =>
    obtain ⟨hsum, hl⟩ := ho
    have hdata {p a b : ℕ} (H : RealizedLetter (m := m) A W.time p a (.gluing b true)) :
        ∃ (d : m.Dart) (cy : List m.Dart),
          A.next m (A.explore m W.time) = some d ∧ cy ∈ (A.explore m W.time).holes ∧
          d ∈ cy ∧ m.leftFace d ∈ (A.explore m W.time).faces ∧
          (gluingFront d cy).length = 2 * a ∧ (gluingBack d cy).length = 2 * b := by
      cases H with
      | front hd hcy hdc hf _ ha hb =>
        exact ⟨_, _, hd, hcy.symm ▸ List.mem_append_right _ (List.mem_cons_self ..), hdc, hf, ha, hb⟩
    obtain ⟨d, cy, hd, hcy, hdc, hf, ha, hb⟩ := hdata hl
    have he := Option.some.inj (W.next_eq.symm.trans hd)
    subst d
    have he := P66.frontier_hole_eq_of_common_dart F hc hcy W.dart_mem hdc
    subst cy
    change A.perimLargest m (i + 1) = max a b at hnext
    change A.perimLargest m (i + 1) + 1 < A.perimLargest m i at hdrop
    have hpa : 0 < a := by
      have := le_max_right a b
      omega
    have hpb : 0 < b := by
      have := le_max_left a b
      omega
    let c₀ := gluingFront W.dart W.cycle
    let c₁ := gluingBack W.dart W.cycle
    have hc₀ : c₀ ≠ [] := fun h => by
      change c₀.length = _ at ha
      simp [h, hpa.ne'] at ha
    have hc₁ : c₁ ≠ [] := fun h => by
      change c₁.length = _ at hb
      simp [h, hpb.ne'] at hb
    have hloc : T68W.localDaughters m W.cycle W.dart = [c₀, c₁] := by
      rw [localDaughters_eq F hc W.dart_mem, peelHole_eq_gluingDaughters hf]
      change [c₀, c₁].filter (· ≠ []) = [c₀, c₁]
      simp [hc₀, hc₁]
    have hne : c₀ ≠ c₁ := by
      have hh : (A.explore m (W.time + 1)).holes.flatten.Nodup :=
        (frontier_of_reachable (perimeter_pos m) (explore_reachable A m (W.time + 1))).nodup
      rw [EdgePeelingAlgorithm.explore, W.next_eq] at hh
      obtain ⟨l, r, hholes⟩ := List.append_of_mem hc
      rw [holes_peel_at F hholes W.dart_mem, ← localDaughters_eq F hc W.dart_mem, hloc] at hh
      have hh' : List.Sublist [c₀, c₁] (l ++ [c₀, c₁] ++ r) :=
        (List.sublist_append_right l _).trans (List.sublist_append_left _ r)
      have hs := (List.nodup_flatten.mp (hh'.flatten.nodup hh)).2
      intro he
      obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hc₀
      exact (List.pairwise_cons.mp hs).1 _ (List.mem_singleton_self _) hz (he ▸ hz)
    rw [hloc]
    by_cases h : c₀ = W.daughter
    · exact ⟨c₁, by simp, fun h' => hne (h.trans h'.symm)⟩
    · exact ⟨c₀, by simp, h⟩

/-- Before a retained split or a cutoff hit, the cutoff exploration
has exactly the same active cycle as the full root watch. A step on
this prefix may create additional small frozen holes. -/
theorem cutoff_root_frontier_of_single_retained
    {m : BMap} [Finite m.Dart] {K N : ℕ} (hK : K < m.boundary.length / 2)
    (hwatch : ∀ i < N, ∃ W : WatchedPeel layerAlgorithm m
      EdgePeelingAlgorithm.pickLargest i,
      K < W.daughter.length / 2 ∧
        ∀ b ∈ T68W.localDaughters m W.cycle W.dart, K < b.length / 2 → b = W.daughter) :
    ∀ i ≤ N, ∃ j c, layerAlgorithm.distSeq m EdgePeelingAlgorithm.pickLargest i = (j, some c) ∧
      c ∈ ((cutoffLayerAlgorithm K).explore m i).holes ∧ K < c.length / 2 ∧
      ∀ b ∈ ((cutoffLayerAlgorithm K).explore m i).holes, K < b.length / 2 → b = c := by
  let C := cutoffLayerAlgorithm K
  let G := layerAlgorithm
  have hm := finite_hasFiniteApproximants m
  have hpick (l : List (List m.Dart)) (c : List m.Dart) :
      EdgePeelingAlgorithm.pickLargest l = some c → c ∈ l := fun h => List.mem_of_find?_eq_some h
  intro i hi
  induction i with
  | zero =>
    exact ⟨0, m.boundary, rfl, List.mem_singleton_self _, hK,
      fun b hb _ => List.mem_singleton.mp hb⟩
  | succ i ih =>
    obtain ⟨j, c, hj, hc, hlarge, huniq⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨W, hW, hsmall⟩ := hwatch i (Nat.lt_of_succ_le hi)
    have hcy : W.cycle = c := Option.some.inj (Prod.mk.inj (W.start_eq.symm.trans hj)).2
    have hc' : c ∈ (G.explore m W.time).holes := hcy ▸ W.cycle_mem hpick
    have hdc : W.dart ∈ c := hcy ▸ W.dart_mem
    have hnext := cutoff_next_eq_of_unique_large hc hc' hlarge huniq hdc W.next_eq
    have hcut := peelHole_eq_of_common_cycle hm C G hc hc' hdc
    have H := hpick _ _ W.daughter_eq
    rw [hcy, ← hcut] at H
    refine ⟨W.time + 1, W.daughter, W.succ_eq, ?_, hW, ?_⟩
    · rw [EdgePeelingAlgorithm.explore, hnext]
      exact List.mem_flatMap.mpr ⟨c, hc, by rwa [ite_eq_left hdc]⟩
    · rw [EdgePeelingAlgorithm.explore, hnext]
      intro b hb hbig
      obtain ⟨a, ha, hab⟩ := List.mem_flatMap.mp hb
      by_cases hda : W.dart ∈ a
      · have he := P66.frontier_hole_eq_of_common_dart
          (frontier_of_reachable (perimeter_pos m) (explore_reachable C m i)) ha hc hda hdc
        subst a
        rw [ite_eq_left hdc] at hab
        apply hsmall b _ hbig
        rw [hcy, localDaughters_eq
          (frontier_of_reachable (perimeter_pos m) (explore_reachable C m i)) hc hdc]
        exact hab
      · rw [ite_eq_right hda, List.mem_singleton] at hab
        subst b
        exact (hda (huniq a ha hbig ▸ hdc)).elim

/-- The first drop after a sole retained prefix is replayed even if the
largest watch has no surviving daughter. The two ordered gluing sides replace
the active cycle, and all other holes are already at or below the cutoff. -/
theorem cutoff_root_gluing_of_strict_drop
    {m : BMap} [Finite m.Dart] {K N : ℕ}
    (hlarge : ∀ i ≤ N, K < layerAlgorithm.perimLargest m i)
    (hstep : ∀ i < N, layerAlgorithm.perimLargest m i ≤
      layerAlgorithm.perimLargest m (i + 1) + K + 1)
    (hdrop : layerAlgorithm.perimLargest m (N + 1) < layerAlgorithm.perimLargest m N) :
    ∃ (l r : List (List m.Dart)) (c front back : List m.Dart) (a b : ℕ),
      ((cutoffLayerAlgorithm K).explore m N).holes = l ++ c :: r ∧
      ((cutoffLayerAlgorithm K).explore m (N + 1)).holes =
        l ++ [front, back].filter (· ≠ []) ++ r ∧
      K < c.length / 2 ∧ (∀ z ∈ l ++ r, z.length / 2 ≤ K) ∧
      front.length = 2 * a ∧ back.length = 2 * b ∧
      layerAlgorithm.perimLargest m N = a + b + 1 ∧
      layerAlgorithm.perimLargest m (N + 1) = max a b := by
  let G := layerAlgorithm
  let C := cutoffLayerAlgorithm K
  have hK : K < m.boundary.length / 2 := by
    simpa [EdgePeelingAlgorithm.perimLargest, EdgePeelingAlgorithm.distHalfPerim,
      EdgePeelingAlgorithm.distSeq] using hlarge 0 (Nat.zero_le _)
  have hwatch (i : ℕ) (hi : i < N) :=
    exists_watchedPeel_of_retained_perimeter_step (hlarge i hi.le) (hlarge (i + 1) hi) (hstep i hi)
  obtain ⟨j, c, hj, hc, hbig, huniq⟩ :=
    cutoff_root_frontier_of_single_retained hK hwatch N le_rfl
  obtain ⟨t, ⟨T⟩⟩ := P66.exists_largestPeel layerAlgorithm_exhaustive hj
  have hcycle : T.cycle = c := Option.some.inj (Prod.mk.inj (T.start_eq.symm.trans hj)).2
  have hdc : T.dart ∈ c := hcycle ▸ T.dart_mem
  have hcG := P66.mem_holes_of_unpeeled G m T.start_le
    (P66.distSeq_some_mem_holes G m _ (fun h => List.mem_of_find?_eq_some h) N T.start_eq) T.first
  have hcG' : c ∈ (G.explore m t).holes := hcycle ▸ hcG
  have hnext := cutoff_next_eq_of_unique_large hc hcG' hbig huniq hdc T.next_eq
  have hfG := frontier_of_reachable (perimeter_pos m) (explore_reachable G m t)
  have hfC := frontier_of_reachable (perimeter_pos m) (explore_reachable C m N)
  have hpre : G.perimLargest m N = c.length / 2 := by
    simp [G, EdgePeelingAlgorithm.perimLargest, EdgePeelingAlgorithm.distHalfPerim, hj]
  obtain ⟨o, ho⟩ := P66.exists_orderedPeel T.next_eq hcG' hdc
  have hpost := ho.perimLargest_succ T.start_eq T.start_le T.next_eq T.dart_mem T.first
  cases o with
  | discovery k =>
    change G.perimLargest m (N + 1) = c.length / 2 + k at hpost
    change G.perimLargest m (N + 1) < G.perimLargest m N at hdrop
    omega
  | gluing a b =>
    obtain ⟨hsum, hl⟩ := ho
    have geometry {p a b : ℕ} (H : RealizedLetter (m := m) G t p a (.gluing b true)) :
        ∃ (d : m.Dart) (z : List m.Dart),
          G.next m (G.explore m t) = some d ∧ z ∈ (G.explore m t).holes ∧
          d ∈ z ∧ m.leftFace d ∈ (G.explore m t).faces ∧
          (gluingFront d z).length = 2 * a ∧ (gluingBack d z).length = 2 * b := by
      cases H with
      | front hd hz hdz hf _ ha hb =>
        exact ⟨_, _, hd, hz.symm ▸ List.mem_append_right _ (List.mem_cons_self ..), hdz, hf, ha, hb⟩
    obtain ⟨d, z, hd, hz, hdz, hf, ha, hb⟩ := geometry hl
    have he := Option.some.inj (T.next_eq.symm.trans hd)
    subst d
    have he := P66.frontier_hole_eq_of_common_dart hfG hcG' hz hdc hdz
    subst z
    obtain ⟨l, r, hholes⟩ := List.append_of_mem hc
    refine ⟨l, r, c, _, _, a, b, hholes, ?_, hbig, ?_, ha, hb, hpre.trans hsum, hpost⟩
    · change (C.explore m (N + 1)).holes = _
      rw [EdgePeelingAlgorithm.explore, hnext, holes_peel_at hfC hholes hdc,
        peelHole_eq_of_common_cycle (finite_hasFiniteApproximants m) C G hc hcG' hdc,
        peelHole_eq_gluingDaughters hf]
    · intro z hz
      have hm : z ∈ (C.explore m N).holes := by
        rw [hholes]
        rcases List.mem_append.mp hz with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
      by_contra! h
      have he := huniq z hm h
      rw [he] at hz
      have hn := hfC.nodup
      rw [hholes, List.flatten_append, List.flatten_cons] at hn
      obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil c (hfC.valid.nonempty c hc)
      rcases List.mem_append.mp hz with h | h
      · exact (List.nodup_append'.mp hn).2.2
          (List.mem_flatten.mpr ⟨c, h, hd⟩) (List.mem_append_left _ hd)
      · exact (List.nodup_append'.mp (List.nodup_append'.mp hn).2.1).2.2
          hd (List.mem_flatten.mpr ⟨c, h, hd⟩)

/-- Every small sibling discarded on the sole surviving root branch
is a new frozen hole at that cutoff peel and persists to every later
cutoff frontier. -/
theorem cutoff_root_discard_birth {m : BMap} [Finite m.Dart] {K N : ℕ}
    (hK : K < m.boundary.length / 2)
    (hwatch : ∀ i < N, ∃ W : WatchedPeel layerAlgorithm m
      EdgePeelingAlgorithm.pickLargest i,
      K < W.daughter.length / 2 ∧
        ∀ b ∈ T68W.localDaughters m W.cycle W.dart, K < b.length / 2 → b = W.daughter)
    {i j : ℕ} (hi : i < N) (hij : i + 1 ≤ j)
    (W : WatchedPeel layerAlgorithm m EdgePeelingAlgorithm.pickLargest i)
    {b : List m.Dart} (hb : b ∈ T68W.localDaughters m W.cycle W.dart)
    (hsmall : b.length / 2 ≤ K) (hnot : b ≠ W.daughter) :
    b ∈ ((cutoffLayerAlgorithm K).explore m j).holes ∧
      b ∉ ((cutoffLayerAlgorithm K).explore m i).holes := by
  let C := cutoffLayerAlgorithm K
  let G := layerAlgorithm
  have hm := finite_hasFiniteApproximants m
  have hpick (l : List (List m.Dart)) (c : List m.Dart) :
      EdgePeelingAlgorithm.pickLargest l = some c → c ∈ l := fun h => List.mem_of_find?_eq_some h
  obtain ⟨k, c, hk, hc, hlarge, huniq⟩ :=
    cutoff_root_frontier_of_single_retained hK hwatch i hi.le
  have hcy : W.cycle = c := Option.some.inj (Prod.mk.inj (W.start_eq.symm.trans hk)).2
  have hc' : c ∈ (G.explore m W.time).holes := hcy ▸ W.cycle_mem hpick
  have hdc : W.dart ∈ c := hcy ▸ W.dart_mem
  have hnext := cutoff_next_eq_of_unique_large hc hc' hlarge huniq hdc W.next_eq
  have hF := frontier_of_reachable (perimeter_pos m) (explore_reachable C m i)
  have hb' : b ∈ peelHole (C.explore m i).faces W.dart (after W.dart c) := by
    rw [← localDaughters_eq hF hc hdc, ← hcy]
    exact hb
  have hborn : b ∈ (C.explore m (i + 1)).holes := by
    rw [EdgePeelingAlgorithm.explore, hnext]
    exact List.mem_flatMap.mpr ⟨c, hc, by rwa [ite_eq_left hdc]⟩
  refine ⟨mem_cutoff_holes_of_small hij hborn hsmall, fun hprev => ?_⟩
  have hcut := peelHole_eq_of_common_cycle hm C G hc hc' hdc
  have hglue : m.leftFace W.dart ∈ (C.explore m i).faces := by
    by_contra hn
    have H := hpick _ _ W.daughter_eq
    rw [hcy, ← hcut] at H
    rw [peelHole, ite_eq_right hn] at H hb'
    exact hnot ((List.mem_singleton.mp hb').trans (List.mem_singleton.mp H).symm)
  have hnonempty := (frontier_of_reachable (perimeter_pos m) (explore_reachable C m (i + 1))).valid.nonempty b hborn
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hnonempty
  have hdc' : d ∈ c := (daughter_dart_old_or_new hdc hb' hd).resolve_right (fun h => h.2 hglue)
  have he := P66.frontier_hole_eq_of_common_dart hF hprev hc hd hdc'
  exact (not_lt_of_ge hsmall) (he.symm ▸ hlarge)

/-- Small siblings born at distinct steps on the sole retained
branch occupy distinct slots on any later cutoff frontier. -/
theorem cutoff_root_discards_injective {m : BMap} [Finite m.Dart] {K N M : ℕ}
    (hK : K < m.boundary.length / 2)
    (hwatch : ∀ i < N, ∃ W : WatchedPeel layerAlgorithm m
      EdgePeelingAlgorithm.pickLargest i,
      K < W.daughter.length / 2 ∧
        ∀ b ∈ T68W.localDaughters m W.cycle W.dart, K < b.length / 2 → b = W.daughter)
    {I : Type*} (i : I ↪ ℕ) (hi : ∀ a, i a < N) (hM : ∀ a, i a + 1 ≤ M)
    (W : ∀ a, WatchedPeel layerAlgorithm m EdgePeelingAlgorithm.pickLargest (i a))
    (b : I → List m.Dart) (hb : ∀ a, b a ∈ T68W.localDaughters m (W a).cycle (W a).dart)
    (hsmall : ∀ a, (b a).length / 2 ≤ K) (hnot : ∀ a, b a ≠ (W a).daughter) :
    Function.Injective b ∧ ∀ a, b a ∈ ((cutoffLayerAlgorithm K).explore m M).holes := by
  have H (a : I) := cutoff_root_discard_birth hK hwatch (hi a) (hM a)
    (W a) (hb a) (hsmall a) (hnot a)
  refine ⟨fun a a' he => ?_, fun a => (H a).1⟩
  have hn (a a' : I) (hlt : i a < i a') : b a ≠ b a' := fun he =>
    (H a').2 (he ▸ (cutoff_root_discard_birth hK hwatch (hi a) hlt
      (W a) (hb a) (hsmall a) (hnot a)).1)
  rcases lt_trichotomy (i a) (i a') with h | h | h
  · exact (hn a a' h he).elim
  · exact i.injective h
  · exact (hn a' a h he.symm).elim

/-- The volume projection allocated to the ordinary product when
the selected fillings are the cycles in `S`. It includes all
revealed vertices and every other filling. -/
noncomputable def outsideFillingDensity (q : ℕ → NNReal) (γ : ℝ) (ℓ : ℕ)
    {m : BMap} (e : WithHoles m.toRootedMap) (S : Set (List m.Dart)) : ℝ≥0∞ :=
  ENNReal.ofReal ((internalVertices e +
    ((e.holes.filter fun b => decide (b ∉ S)).map fun b => fDown q γ (b.length / 2)).sum) / fDown q γ ℓ)

/-- Frozen siblings contribute to the ordinary product coefficient
when the selected restart slots are all still active. -/
theorem sum_holeWeights_le_outsideFillingDensity {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ) {m : BMap}
    (e : WithHoles m.toRootedMap) (S : Set (List m.Dart)) {I : Type*} [Fintype I] (b : I ↪ List m.Dart)
    (hb : ∀ a, b a ∈ e.holes ∧ b a ∉ S) :
    (∑ a, ENNReal.ofReal (fDown q γ ((b a).length / 2) / fDown q γ ℓ)) ≤
      outsideFillingDensity q γ ℓ e S := by
  have hg := hq.2.2.1
  have hf (k : ℕ) : 0 ≤ fDown q γ k := by
    unfold fDown hDown
    positivity
  have hdiv := (fDown_pos hq hℓ).le
  rw [outsideFillingDensity, ← ENNReal.ofReal_sum_of_nonneg
    (fun a _ => div_nonneg (hf _) hdiv), ← Finset.sum_div]
  apply ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right _ hdiv)
  have hmem (a : I) : b a ∈ e.holes.filter (fun z => decide (z ∉ S)) :=
    List.mem_filter.mpr ⟨(hb a).1, decide_eq_true (hb a).2⟩
  exact (sum_le_list_sum _ b hmem (fun z => fDown q γ (z.length / 2))
    (fun z => hf (z.length / 2))).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

/-- At a later cutoff history every initial frozen sibling
contributes to the outside coefficient for any selected active
restart slots. -/
theorem sum_rootDiscardWeights_le_cutoff_outsideFillingDensity
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ)
    {m : BMap} [Finite m.Dart] {K N M : ℕ} (hK : K < m.boundary.length / 2)
    (hwatch : ∀ i < N, ∃ W : WatchedPeel layerAlgorithm m
      EdgePeelingAlgorithm.pickLargest i,
      K < W.daughter.length / 2 ∧
        ∀ b ∈ T68W.localDaughters m W.cycle W.dart, K < b.length / 2 → b = W.daughter)
    {I : Type*} [Fintype I] (i : I ↪ ℕ) (hi : ∀ a, i a < N) (hM : ∀ a, i a + 1 ≤ M)
    (W : ∀ a, WatchedPeel layerAlgorithm m EdgePeelingAlgorithm.pickLargest (i a))
    (b : I → List m.Dart) (hb : ∀ a, b a ∈ T68W.localDaughters m (W a).cycle (W a).dart)
    (hsmall : ∀ a, (b a).length / 2 ≤ K) (hnot : ∀ a, b a ≠ (W a).daughter)
    (S : Set (List m.Dart)) (hS : ∀ c ∈ S, K < c.length / 2) :
    (∑ a, ENNReal.ofReal (fDown q γ (layerAlgorithm.perimLargest m (i a) -
        layerAlgorithm.perimLargest m (i a + 1) - 1) / fDown q γ ℓ)) ≤
      outsideFillingDensity q γ ℓ ((cutoffLayerAlgorithm K).explore m M) S := by
  obtain ⟨hinj, hmem⟩ := cutoff_root_discards_injective hK hwatch i hi hM W b hb hsmall hnot
  refine (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)).trans
    (sum_holeWeights_le_outsideFillingDensity hq hℓ _ S ⟨b, hinj⟩
      (fun a => ⟨hmem a, fun ha => (hS _ ha).not_ge (hsmall a)⟩))
  have he := root_sibling_halfPerimeter_eq_drop (W a) (hb a) (hnot a)
  have he' : layerAlgorithm.perimLargest m (i a) - layerAlgorithm.perimLargest m (i a + 1) - 1 =
      (b a).length / 2 := by omega
  exact congrArg (fun n => ENNReal.ofReal (fDown q γ n / fDown q γ ℓ)) he'

/-- On a raw watch prefix with a single retained cycle, any finite
collection of its macroscopic drops gives a volume lower bound in
terms of the walk alone. -/
theorem sum_rootDropWeights_le_cutoff_outsideFillingDensity {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ) {m : BMap} [Finite m.Dart]
    {K N M : ℕ}
    (hlarge : ∀ i ≤ N, K < layerAlgorithm.perimLargest m i)
    (hstep : ∀ i < N, layerAlgorithm.perimLargest m i ≤
      layerAlgorithm.perimLargest m (i + 1) + K + 1)
    {I : Type*} [Fintype I] (i : I ↪ ℕ) (hi : ∀ a, i a < N) (hM : ∀ a, i a + 1 ≤ M)
    (hdrop : ∀ a, layerAlgorithm.perimLargest m (i a + 1) + 1 < layerAlgorithm.perimLargest m (i a))
    (S : Set (List m.Dart)) (hS : ∀ c ∈ S, K < c.length / 2) :
    (∑ a, ENNReal.ofReal (fDown q γ (layerAlgorithm.perimLargest m (i a) -
        layerAlgorithm.perimLargest m (i a + 1) - 1) / fDown q γ ℓ)) ≤
      outsideFillingDensity q γ ℓ ((cutoffLayerAlgorithm K).explore m M) S := by
  have hK : K < m.boundary.length / 2 := by
    simpa [EdgePeelingAlgorithm.perimLargest, EdgePeelingAlgorithm.distHalfPerim,
      EdgePeelingAlgorithm.distSeq] using hlarge 0 (Nat.zero_le _)
  have hwatch (j : ℕ) (hj : j < N) :=
    exists_watchedPeel_of_retained_perimeter_step (hlarge j hj.le) (hlarge (j + 1) hj) (hstep j hj)
  choose W hW hu using fun a => hwatch (i a) (hi a)
  choose b hb hne using fun a => exists_root_sibling_of_live_drop (W a) (hdrop a)
  have hs (a : I) : (b a).length / 2 ≤ K := le_of_not_gt (fun h => hne a (hu a _ (hb a) h))
  exact sum_rootDiscardWeights_le_cutoff_outsideFillingDensity hq hℓ hK hwatch i hi hM W b hb hs hne S hS

theorem outsideFillingDensity_empty_eq_areaDensity {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ) {m : BMap}
    (A : EdgePeelingAlgorithm) (n : ℕ) :
    outsideFillingDensity q γ ℓ (A.explore m n) ∅ = areaDensity q γ ℓ A n m := by
  rw [areaDensity_eq_ofReal hq hℓ]
  simp [outsideFillingDensity, EdgePeelingAlgorithm.areaMart]

/-- A finite collection of distinct frozen holes outside the two children contributes to
the ordinary term of the pointed filling mixture. -/
theorem sum_holeWeights_le_twoFillingOutsideWeight
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {p : ℕ} (hp : 0 < p) {m : BMap} (e : WithHoles m.toRootedMap)
    (i j : Fin e.holes.length) {I : Type*} [Fintype I] (b : I ↪ List m.Dart)
    (hb : ∀ a, b a ∈ e.holes ∧ b a ≠ e.holes[i.val] ∧ b a ≠ e.holes[j.val]) :
    let D := ENNReal.ofReal (fDown q γ p)
    (∑ a, ENNReal.ofReal (fDown q γ ((b a).length / 2) / fDown q γ p)) ≤
      (internalVertices e : ℝ≥0∞) / D +
        ∑ k ∈ (Finset.univ.erase i).erase j, ENNReal.ofReal (fDown q γ (e.holes[k.val].length / 2)) / D := by
  intro D
  have H (a : I) := List.mem_iff_get.mp (hb a).1
  choose k hk using H
  have hinj : Function.Injective k := fun a a' he => b.injective ((hk a).symm.trans (he ▸ hk a'))
  have hnot (a : I) : k a ≠ i ∧ k a ≠ j := by
    refine ⟨fun h => (hb a).2.1 ?_, fun h => (hb a).2.2 ?_⟩
    · simpa only [h, List.get_eq_getElem] using (hk a).symm
    · simpa only [h, List.get_eq_getElem] using (hk a).symm
  let W (a : I) := ENNReal.ofReal (fDown q γ ((b a).length / 2) / fDown q γ p)
  let V (n : Fin e.holes.length) := ENNReal.ofReal (fDown q γ (e.holes[n.val].length / 2)) / D
  have hle : (∑ a, W a) ≤ ∑ a ∈ (Finset.univ.erase i).erase j, V a :=
    Finset.sum_le_sum_of_injOn (f := W) (g := V) k hinj.injOn
    (fun a ha => by
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_erase.mpr ⟨(hnot z).2, Finset.mem_erase.mpr ⟨(hnot z).1, Finset.mem_univ _⟩⟩)
    (fun a _ => by
      dsimp only [W, V]
      have hh := hk a
      rw [List.get_eq_getElem] at hh
      rw [← hh, ENNReal.ofReal_div_of_pos (fDown_pos hq hp)])
    (fun _ _ _ => zero_le)
  exact hle.trans (by simp [V])

end GrowthFragmentationMartingales.T68P
