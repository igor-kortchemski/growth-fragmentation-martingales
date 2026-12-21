/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.WatchedRealization
public import GrowthFragmentationMartingales.Proofs.T68.DualFinite

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles GrowthFragmentationMartingales.P63
open scoped Classical

namespace GrowthFragmentationMartingales.T68

/-- Whether a peel glues is intrinsic to the watched cycle. Other explored
holes can change the state without changing this classification. -/
theorem mem_exploredFaces_iff_opposite_mem {m : BMap} (hm : HasFiniteApproximants m)
    (A : EdgePeelingAlgorithm) {n : ℕ} {c : List m.Dart} {d : m.Dart}
    (hc : c ∈ (A.explore m n).holes) (hd : d ∈ c) :
    m.leftFace d ∈ (A.explore m n).faces ↔ m.edge d ∈ c := by
  constructor
  · intro h
    obtain ⟨v, hfin, f, hiso⟩ := exists_finite_explore_same A m hm n
    let : Finite v.Dart := hfin
    have H := explored_disjoint_inside A n ⟨f, hiso⟩ hm hc
    by_contra hn
    exact Set.disjoint_left.mp H h ⟨d, hd, hn, .refl⟩
  · intro h
    have H := (valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m n)).right_side
      c hc (m.edge d) h
    change m.leftFace (m.edge (m.edge d)) ∈ (A.explore m n).faces at H
    simpa only [m.edge_edge] using H

/-- Peeling the same dart in a common frontier cycle exposes the same ordered
daughter cycles, regardless of earlier peels in other holes. -/
theorem peelHole_eq_of_common_cycle {m : BMap} (hm : HasFiniteApproximants m)
    (A B : EdgePeelingAlgorithm) {n k : ℕ} {c : List m.Dart} {d : m.Dart}
    (ha : c ∈ (A.explore m n).holes) (hb : c ∈ (B.explore m k).holes) (hd : d ∈ c) :
    peelHole (A.explore m n).faces d (after d c) =
      peelHole (B.explore m k).faces d (after d c) := by
  have H := (mem_exploredFaces_iff_opposite_mem hm A ha hd).trans
    (mem_exploredFaces_iff_opposite_mem hm B hb hd).symm
  unfold peelHole
  rw [propext H]

/-- At a watched peel of the global layer rule, a focused state containing the
same cycle reproduces both its dart and its daughter when the heights on
that cycle agree and the cycle is strictly largest in the focused state. -/
theorem WatchedPeel.focused_step_eq {m : BMap} (hm : HasFiniteApproximants m)
    {pick : List (List m.Dart) → Option (List m.Dart)} {i k : ℕ}
    (T : WatchedPeel layerAlgorithm m pick i) (hpick : ∀ l c, pick l = some c → c ∈ l)
    (hc : T.cycle ∈ (largestLayerAlgorithm.explore m k).holes)
    (hlt : ∀ b ∈ (largestLayerAlgorithm.explore m k).holes, b ≠ T.cycle → b.length < T.cycle.length)
    (hh : ∀ a ∈ T.cycle, exploredHeight (largestLayerAlgorithm.explore m k) (m.edge a) =
      exploredHeight (layerAlgorithm.explore m T.time) (m.edge a)) :
    largestLayerAlgorithm.next m (largestLayerAlgorithm.explore m k) = some T.dart ∧
      pick (peelHole (largestLayerAlgorithm.explore m k).faces T.dart (after T.dart T.cycle)) =
        some T.daughter := by
  have hc' := T.cycle_mem hpick
  obtain ⟨v, hfin, f, hiso⟩ := exists_finite_explore_same layerAlgorithm m hm T.time
  let : Finite v.Dart := hfin
  have hr := explore_reachable layerAlgorithm v T.time
  have F := frontier_of_same hiso (frontier_of_reachable (perimeter_pos v) hr)
    (valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m T.time))
    (frontier_chain_of_reachable hr)
  exact ⟨largestLayerAlgorithm_next_eq_of_global F hc' T.dart_mem T.next_eq hc hlt hh,
    (congrArg pick (peelHole_eq_of_common_cycle hm largestLayerAlgorithm layerAlgorithm hc hc'
      T.dart_mem)).trans T.daughter_eq⟩

/-- A nonempty cycle on the global frontier is eventually peeled. The
argument uses only finitely many darts up to the height of one of its sides,
so the map may be infinite. -/
theorem exists_global_peel_on_hole {m : BMap} (hm : HasFiniteApproximants m)
    {start : ℕ} {c : List m.Dart} (hc : c ∈ (layerAlgorithm.explore m start).holes) :
    ∃ t, start ≤ t ∧ ∃ d ∈ c, layerAlgorithm.next m (layerAlgorithm.explore m t) = some d := by
  let A := layerAlgorithm
  let E := A.explore m
  have hn := (valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m start)).nonempty c hc
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hn
  let r := faceHeight m.toRootedMap (m.leftFace (m.edge a))
  let C := (finite_right_faces_below m r).toFinset
  let pending (t : ℕ) := C.filter fun d => ¬ IsGlued (E t) (m.edge d)
  by_contra! h
  have H (t : ℕ) (ht : start ≤ t) : (pending (t+1)).card < (pending t).card := by
    have hc' := hole_mem_until_watched_peel ht hc (fun j hj _ d hd => h j hj d hd)
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp
      (layerAlgorithm_exhaustive m (E t) (explore_reachable A m t) (List.ne_nil_of_mem hc'))
    obtain ⟨b, hb, hdb⟩ := A.mem_hole m _ _ hd
    have hmin := layerAlgorithm_next_min_height_of_approximants m hm t hd c hc' a ha
    obtain ⟨hstep, hglued⟩ := explore_glued_step A hm t hd
    have hmem : d ∈ pending t := by
      refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hmin, ?_⟩
      intro hg
      exact hg.2.2 (by simpa only [m.edge_edge] using List.mem_flatten.mpr ⟨b, hb, hdb⟩)
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨hz', hzg⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hz', hzg ∘ hstep _⟩
    · intro he
      rw [← he] at hmem
      exact (Finset.mem_filter.mp hmem).2 hglued
  have hcount (j : ℕ) : (pending (start+j)).card + j ≤ (pending start).card := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := H (start+j) (Nat.le_add_right _ _)
      rw [Nat.add_assoc] at h
      omega
  have := hcount ((pending start).card + 1)
  omega

theorem daughter_dart_old_or_new {m : BMap} {e : WithHoles m.toRootedMap}
    {d a : m.Dart} {c b : List m.Dart} (hd : d ∈ c)
    (hb : b ∈ peelHole e.faces d (after d c)) (ha : a ∈ b) :
    a ∈ c ∨ m.leftFace (m.edge a) = m.leftFace d ∧ m.leftFace d ∉ e.faces := by
  have old {z : m.Dart} (hz : z ∈ after d c) : z ∈ c := by
    have H := List.mem_cons_of_mem d hz
    rwa [cons_after hd, List.mem_rotate] at H
  unfold peelHole at hb
  split at hb
  · have H := List.mem_flatten.mpr ⟨b, (List.mem_filter.mp hb).1, ha⟩
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at H
    left
    apply old
    rw [← List.takeWhile_append_dropWhile (p := fun x => decide (x ≠ m.edge d)) (l := after d c)]
    exact List.mem_append.mpr (H.imp_right List.mem_of_mem_drop)
  · next hn =>
    rw [List.mem_singleton] at hb
    rw [hb, List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
      refine Or.inr ⟨?_, hn⟩
      rw [m.edge_edge]
      exact Quotient.sound (Equiv.Perm.sameCycle_pow_right.mpr (.refl _ _)).symm
    · exact Or.inl (old ha)

/-- Peeling a common cycle preserves explored geodesics on the focused side
of its retained daughter. The fresh right face receives its geodesic by
crossing the dart also selected by the global layer rule. -/
theorem WatchedPeel.focused_daughter_geodesics {m : BMap} (hm : HasFiniteApproximants m)
    {pick : List (List m.Dart) → Option (List m.Dart)} {i k : ℕ}
    (T : WatchedPeel layerAlgorithm m pick i) (hpick : ∀ l c, pick l = some c → c ∈ l)
    (hc : T.cycle ∈ (largestLayerAlgorithm.explore m k).holes)
    (hnext : largestLayerAlgorithm.next m (largestLayerAlgorithm.explore m k) = some T.dart)
    (hpath : ∀ a ∈ T.cycle, ExploredPath (largestLayerAlgorithm.explore m k)
      (faceHeight m.toRootedMap (m.leftFace (m.edge a))) (m.edge a)) :
    ∀ a ∈ T.daughter, ExploredPath (largestLayerAlgorithm.explore m (k+1))
      (faceHeight m.toRootedMap (m.leftFace (m.edge a))) (m.edge a) := by
  let A := largestLayerAlgorithm
  let G := layerAlgorithm
  have hc' := T.cycle_mem hpick
  have H := peelHole_eq_of_common_cycle hm A G hc hc' T.dart_mem
  have hD : T.daughter ∈ peelHole (A.explore m k).faces T.dart (after T.dart T.cycle) :=
    H.symm ▸ hpick _ _ T.daughter_eq
  intro a ha
  rcases daughter_dart_old_or_new T.dart_mem hD ha with hold | ⟨he, hn⟩
  · exact exploredPath_step A hm k hnext (hpath a hold)
  · have hnew : m.leftFace T.dart ∉ (G.explore m T.time).faces := by
      intro h
      exact hn ((mem_exploredFaces_iff_opposite_mem hm A hc T.dart_mem).mpr
        ((mem_exploredFaces_iff_opposite_mem hm G hc' T.dart_mem).mp h))
    have hg := faceHeight_discovery (explore_reachable G m T.time) hnew
      (layerAlgorithm_next_min_height_of_approximants m hm T.time T.next_eq)
    rw [he, hg]
    have hp := exploredPath_step A hm k hnext (hpath T.dart T.dart_mem)
    have hnot := (explore_glued_step A hm k hnext).2.2.2
    have hcross := hp.cross hnot
    rw [m.edge_edge] at hcross
    exact hcross.rotate he

/-- On an admissible focused word, the global and focused watches have
the same cycle at every index and record the same letters. The global
watch can wait while other holes are peeled. -/
theorem global_watched_prefix_eq_of_focused {m : BMap} (hm : HasFiniteApproximants m)
    {anchor n : ℕ} (h0 : 0 < anchor) (P : ℕ → ℕ) (word : ℕ → OrientedStep)
    (hper : m.perimeter = 2*anchor) (hP : P 0 = anchor)
    (hw : ∀ i ≤ n, 3*anchor ≤ 4*P i ∧ 4*P i ≤ 5*anchor)
    (hinc : ∀ i < n, (P (i+1) : ℤ) = P i + (word i).increment)
    (pick : List (List m.Dart) → Option (List m.Dart))
    (hmem : ∀ l c, pick l = some c → c ∈ l)
    (hobs : orientedPrefix largestLayerAlgorithm m pick n = fun i => some (word i.val)) :
    orientedPrefix layerAlgorithm m pick n = fun i => some (word i.val) := by
  let A := largestLayerAlgorithm
  let G := layerAlgorithm
  obtain ⟨he, hseq⟩ := geometricWordEvent_of_watched hm h0 P word hper hP hw hinc pick hmem hobs
  have move (i : ℕ) (hi : i < n) {t : ℕ} {c : List m.Dart}
      (hsA : A.distSeq m pick i = (i, some c)) (hsG : G.distSeq m pick i = (t, some c))
      (hpath : ∀ a ∈ c, ExploredPath (A.explore m i)
        (faceHeight m.toRootedMap (m.leftFace (m.edge a))) (m.edge a)) :
      orientedObservation G m pick i = some (word i) ∧
        ∃ s b, A.distSeq m pick (i+1) = (i+1, some b) ∧
          G.distSeq m pick (i+1) = (s, some b) ∧
          ∀ a ∈ b, ExploredPath (A.explore m (i+1))
            (faceHeight m.toRootedMap (m.leftFace (m.edge a))) (m.edge a) := by
    have hcA := distSeq_mem_at_start A m pick hmem i hsA
    have hcG := distSeq_mem_at_start G m pick hmem i hsG
    obtain ⟨b, hb, hlen, hs⟩ := hseq i hi.le
    have hcb : c = b := Option.some.inj (Prod.mk.inj (hsA.symm.trans hs)).2
    have hclen := hcb.symm ▸ hlen
    obtain ⟨v, hfin, hp, hv, hfocus⟩ := exists_realized_word h0 i P word hP
      (fun j hj => hw j (hj.trans hi.le)) (fun j hj => hinc j (hj.trans hi))
    let : Finite v.Dart := hfin
    obtain ⟨f, hf⟩ := same_history_of_realized_word A (hp.trans hper.symm) i P word hv
      (fun j hj => he.2 j (hj.trans hi))
    obtain ⟨big, hb', hbig, hside⟩ := hfocus.map hf
    have hlarge : anchor < 2 * P i := by have H := (hw i hi.le).1; omega
    have hcbig : c = big := by
      by_contra H
      have hh := hside c hcA H
      omega
    have hstrict (z : List m.Dart) (hz : z ∈ (A.explore m i).holes)
        (hn : z ≠ c) : z.length < c.length := by
      have H := hside z hz (fun h => hn (h.trans hcbig.symm))
      omega
    let used := exists_global_peel_on_hole hm hcG
    let j := Nat.find used
    obtain ⟨htj, d, hdc, hd⟩ := Nat.find_spec used
    have hfirst (k : ℕ) (htk : t ≤ k) (hkj : k < j) (a : m.Dart) (ha : a ∈ c) :
        G.next m (G.explore m k) ≠ some a :=
      fun he' => Nat.find_min used hkj ⟨htk, a, ha, he'⟩
    have hcy := hole_mem_until_watched_peel htj hcG hfirst
    obtain ⟨v', hfin', f', hf'⟩ := exists_finite_explore_same G m hm j
    let : Finite v'.Dart := hfin'
    have hr := explore_reachable G v' j
    have F := frontier_of_same hf' (frontier_of_reachable (perimeter_pos v') hr)
      (valid_of_edgeReachable (perimeter_pos m) (explore_reachable G m j))
      (frontier_chain_of_reachable hr)
    have hchoice : A.next m (A.explore m i) = some d :=
      largestLayerAlgorithm_next_eq_of_global F hcy hdc hd hcA hstrict (fun a ha =>
        (exploredHeight_eq (hpath a ha)).trans
          (exploredHeight_eq (layerAlgorithm_exploredPath_of_approximants m hm j _
            (F.valid.right_side c hcy a ha))).symm)
    obtain ⟨child, _, _, hschild⟩ := hseq (i+1) hi
    have hdA := distSeq_succ_of_first A m pick hsA le_rfl hchoice hdc (by omega)
    rw [hschild] at hdA
    have hpickA := (Prod.mk.inj hdA).2.symm
    have hpickG : pick (peelHole (G.explore m j).faces d (after d c)) = some child :=
      (congrArg pick (peelHole_eq_of_common_cycle hm G A hcy hcA hdc)).trans hpickA
    let W : WatchedPeel G m pick i := ⟨t, j, c, d, child, hsG, htj, hd, hdc, hfirst, hpickG⟩
    let V : WatchedPeel A m pick i := ⟨i, i, c, d, child, hsA, le_rfl, hchoice, hdc, by omega, hpickA⟩
    have hface : m.leftFace d ∈ (G.explore m j).faces ↔ m.leftFace d ∈ (A.explore m i).faces :=
      (mem_exploredFaces_iff_opposite_mem hm G hcy hdc).trans
        (mem_exploredFaces_iff_opposite_mem hm A hcA hdc).symm
    have hwv : W.letter = V.letter := by
      simp only [WatchedPeel.letter, W, V, hface]
    have hObs : orientedObservation A m pick i = some (word i) := congrFun hobs ⟨i, hi⟩
    exact ⟨W.observe.trans ((congrArg some hwv).trans (V.observe.symm.trans hObs)),
      j+1, child, hschild, W.succ_eq, W.focused_daughter_geodesics hm hmem hcA hchoice hpath⟩
  have states (i : ℕ) (hi : i ≤ n) : ∃ t c, A.distSeq m pick i = (i, some c) ∧
      G.distSeq m pick i = (t, some c) ∧ ∀ a ∈ c, ExploredPath (A.explore m i)
        (faceHeight m.toRootedMap (m.leftFace (m.edge a))) (m.edge a) := by
    induction i with
    | zero =>
      refine ⟨0, m.boundary, rfl, rfl, ?_⟩
      intro a ha
      have h := (boundary_mem (perimeter_pos m) _).mp ha
      rw [h, (faceHeight_eq_zero _ _).mpr rfl]
      exact (ExploredPath.root (e := WithHoles.start m.toRootedMap)).rotate h
    | succ i ih =>
      have hil : i < n := Nat.lt_of_succ_le hi
      obtain ⟨t, c, hsA, hsG, hpath⟩ := ih hil.le
      exact (move i hil hsA hsG hpath).2
  funext i
  obtain ⟨_, _, hsA, hsG, hpath⟩ := states i i.isLt.le
  exact (move i i.isLt hsA hsG hpath).1

end GrowthFragmentationMartingales.T68
