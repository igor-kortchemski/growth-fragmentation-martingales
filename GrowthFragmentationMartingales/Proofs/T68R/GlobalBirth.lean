/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.SettledLayer
public import GrowthFragmentationMartingales.Proofs.T68R.RestartHeights
public import GrowthFragmentationMartingales.Proofs.T68.LiveLayerClock

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles K4InverseSampling
open scoped NNReal Classical

namespace GrowthFragmentationMartingales.T68R

open T68

/-- After the layer reaches a given height, all future frontier sides
have height at least that value. -/
theorem layerSettled_mono_time {m : BMap} (hm : HasFiniteApproximants m)
    {r i j : ℕ} (hij : i ≤ j) (hi : LayerSettled r (layerAlgorithm.explore m i)) :
    LayerSettled r (layerAlgorithm.explore m j) := by
  induction j, hij using Nat.le_induction with
  | base => exact hi
  | succ n _ ih =>
    let e := layerAlgorithm.explore m n
    cases hd : layerAlgorithm.next m e with
    | none =>
      rw [EdgePeelingAlgorithm.explore, show layerAlgorithm.next m (layerAlgorithm.explore m n) = none from hd]
      exact ih
    | some d =>
      have hd' : layerAlgorithm.next m (layerAlgorithm.explore m n) = some d := hd
      let F := valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m n)
      have old (c : List m.Dart) (hc : c ∈ e.holes) (a : m.Dart) (ha : a ∈ c) :
          r ≤ boundarySideHeight m a := by
        have h := ih c hc a ha
        rw [exploredHeight_eq (layerAlgorithm_exploredPath_of_approximants m hm n _
          (F.right_side c hc a ha))] at h
        exact WithTop.coe_le_coe.mp h
      rw [EdgePeelingAlgorithm.explore, hd']
      intro c hc a ha
      have ha' : r ≤ boundarySideHeight m a := by
        rcases frontier_dart_before_or_new_face hc ha with ⟨b, hb, hab⟩ | ⟨he, hn⟩
        · exact old b hb a hab
        · obtain ⟨b, hb, hdb⟩ := layerAlgorithm.mem_hole m e d hd
          have hd₀ := old b hb d hdb
          change r ≤ faceHeight m.toRootedMap (m.leftFace (m.edge a))
          rw [he, faceHeight_discovery (explore_reachable layerAlgorithm m n) hn
            (layerAlgorithm_next_min_height_of_approximants m hm n hd')]
          exact hd₀.trans (Nat.le_succ _)
      have F' := valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m (n + 1))
      have H := layerAlgorithm_exploredPath_of_approximants m hm (n + 1)
      rw [EdgePeelingAlgorithm.explore, hd'] at F' H
      rw [exploredHeight_eq (H _ (F'.right_side c hc a ha))]
      exact WithTop.coe_le_coe.mpr ha'

/-- The selected dart is below radius r precisely when its peel precedes
the first frontier readout at radius r. -/
theorem peel_before_firstSettled_iff {m : BMap} (hm : HasFiniteApproximants m)
    {r k n : ℕ} {d : m.Dart} (hk : FirstSettled m r k)
    (hd : layerAlgorithm.next m (layerAlgorithm.explore m n) = some d) :
    n < k ↔ boundarySideHeight m d < r := by
  let e := layerAlgorithm.explore m n
  let F := valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m n)
  have he (c : List m.Dart) (hc : c ∈ e.holes) (a : m.Dart) (ha : a ∈ c) :
      exploredHeight e (m.edge a) = (boundarySideHeight m a : WithTop ℕ) :=
    exploredHeight_eq (layerAlgorithm_exploredPath_of_approximants m hm n _
      (F.right_side c hc a ha))
  constructor
  · intro hn
    by_contra! h
    apply hk.2 n hn
    intro c hc a ha
    rw [he c hc a ha]
    exact WithTop.coe_le_coe.mpr
      (h.trans (layerAlgorithm_next_min_height_of_approximants m hm n hd c hc a ha))
  · intro hn
    by_contra! h
    obtain ⟨c, hc, hdc⟩ := layerAlgorithm.mem_hole m e d hd
    have H := layerSettled_mono_time hm h hk.1 c hc d hdc
    rw [he c hc d hdc] at H
    exact hn.not_ge (WithTop.coe_le_coe.mp H)

/-- A hole already at the required height survives the remaining peels
before that radius is read. -/
theorem hole_mem_firstSettled_of_height {m : BMap} (hm : HasFiniteApproximants m)
    {r start k : ℕ} (hk : FirstSettled m r k) (hst : start ≤ k)
    {c : List m.Dart} (hc : c ∈ (layerAlgorithm.explore m start).holes)
    (hh : ∀ a ∈ c, r ≤ boundarySideHeight m a) :
    c ∈ (layerAlgorithm.explore m k).holes := by
  apply hole_mem_until_watched_peel hst hc
  intro t _ ht a ha hnext
  exact ((peel_before_firstSettled_iff hm hk hnext).mp ht).not_ge (hh a ha)

/-- Both daughters of a peel are eligible for the same first dual-ball
readout. A daughter already at that level survives to that readout. -/
theorem peel_daughter_mem_firstSettled_of_height {m : BMap} (hm : HasFiniteApproximants m)
    {n k : ℕ} {d : m.Dart}
    (hd : layerAlgorithm.next m (layerAlgorithm.explore m n) = some d)
    (hk : FirstSettled m (boundarySideHeight m d + 1) k)
    {c : List m.Dart} (hc : c ∈ (layerAlgorithm.explore m n).holes) (hdc : d ∈ c)
    {b : List m.Dart} (hb : b ∈ peelHole (layerAlgorithm.explore m n).faces d (after d c))
    (hh : ∀ a ∈ b, boundarySideHeight m d + 1 ≤ boundarySideHeight m a) :
    b ∈ (layerAlgorithm.explore m k).holes := by
  have hn := (peel_before_firstSettled_iff hm hk hd).mpr (Nat.lt_succ_self _)
  apply hole_mem_firstSettled_of_height hm hk (Nat.succ_le_of_lt hn) _ hh
  rw [EdgePeelingAlgorithm.explore, hd]
  exact List.mem_flatMap.mpr ⟨c, hc, by simpa only [ite_eq_left hdc] using hb⟩

/-- The ambient heights on every daughter after a by-layer peel lie on
the layer of the peel or the next layer. -/
theorem peel_daughter_height_band {m : BMap} (hm : HasFiniteApproximants m)
    {n : ℕ} {d : m.Dart} (hd : layerAlgorithm.next m (layerAlgorithm.explore m n) = some d)
    {b : List m.Dart} (hb : b ∈ (layerAlgorithm.explore m (n + 1)).holes) :
    ∀ a ∈ b, boundarySideHeight m d ≤ boundarySideHeight m a ∧
      boundarySideHeight m a ≤ boundarySideHeight m d + 1 := by
  let e := layerAlgorithm.explore m n
  have hmin := layerAlgorithm_next_min_height_of_approximants m hm n hd
  obtain ⟨r, hr⟩ := layerAlgorithm_cycleLayerBlocks_of_approximants m hm n
  have band (c : List m.Dart) (hc : c ∈ e.holes) (d : m.Dart) (hdc : d ∈ c) :
      r ≤ boundarySideHeight m d ∧ boundarySideHeight m d ≤ r + 1 := by
    obtain ⟨u, v, huv, hlu, hlv⟩ := hr c hc
    rcases List.mem_append.mp (huv.mem_iff.mp hdc) with hu | hv
    · simp [boundarySideHeight, hlu d hu]
    · simp [boundarySideHeight, hlv d hv]
  obtain ⟨c, hc, hdc⟩ := layerAlgorithm.mem_hole m e d hd
  rw [EdgePeelingAlgorithm.explore, hd] at hb
  intro a ha
  rcases frontier_dart_before_or_new_face hb ha with ⟨v, hv, hav⟩ | ⟨he, hn⟩
  · exact ⟨hmin v hv a hav, (band v hv a hav).2.trans (Nat.succ_le_succ (band c hc d hdc).1)⟩
  · change boundarySideHeight m d ≤ faceHeight m.toRootedMap (m.leftFace (m.edge a)) ∧
      faceHeight m.toRootedMap (m.leftFace (m.edge a)) ≤ boundarySideHeight m d + 1
    rw [he, faceHeight_discovery (explore_reachable layerAlgorithm m n) hn hmin]
    exact ⟨Nat.le_succ _, le_rfl⟩

/-- The intrinsic height in a filling cut immediately after a split,
shifted to the peel height, is within one layer of its ambient height. -/
theorem cut_height_between_after_peel {m : BMap} (hm : HasFiniteApproximants m)
    {n : ℕ} {d : m.Dart} (hd : layerAlgorithm.next m (layerAlgorithm.explore m n) = some d)
    (H : CutGeometry (layerAlgorithm.explore m (n + 1)))
    {c : List m.Dart} (hc : c ∈ (layerAlgorithm.explore m (n + 1)).holes)
    (a : (H.filling hc).Dart) :
    let h := boundarySideHeight m d +
      faceHeight (H.filling hc).toRootedMap ((H.filling hc).leftFace a)
    let h' := faceHeight m.toRootedMap (m.leftFace (H.incl hc a))
    h ≤ h' ∧ h' ≤ h + 1 :=
  cut_height_between H hc (peel_daughter_height_band hm hd hc) a

/-- The height recorded by the watched clock is the ambient height
of the face on the explored side of its selected dart. -/
theorem watchedPeel_height_eq {m : BMap} (hm : HasFiniteApproximants m)
    {pick : List (List m.Dart) → Option (List m.Dart)}
    (hpick : ∀ l c, pick l = some c → c ∈ l)
    {i : ℕ} (W : WatchedPeel layerAlgorithm m pick i) :
    boundarySideHeight m W.dart = layerWatchHeight m pick i := by
  let r := layerWatchHeight m pick i
  let k := layerWatchStart m pick r
  have ⟨hki, hi⟩ := layerWatchHeight_live hm pick hpick
    (show (layerAlgorithm.distSeq m pick i).2 ≠ none by rw [W.start_eq]; simp)
  change k ≤ i at hki
  have live : (layerAlgorithm.distSeq m pick k).2 ≠ none := by
    intro h
    exact (by rw [W.start_eq]; simp : (layerAlgorithm.distSeq m pick i).2 ≠ none)
      (P66.distSeq_none_of_le layerAlgorithm m pick hki h)
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp live
  have hu := (layerWatchStart_spec hm pick hpick r).1 c hc
  obtain ⟨d, _, hz, hbefore, _⟩ := exists_turn_completion_le_length hm pick hpick hc hu
  have hlt : i - k < d := by
    change i < k + layerTurnDuration m pick r k at hi
    rw [layerTurnDuration_eq hz hbefore] at hi
    omega
  have hlow (j : ℕ) :
      ∀ b, (layerAlgorithm.distSeq m pick (k + j)).2 = some b →
        ∀ a ∈ b, r ≤ boundarySideHeight m a := by
    induction j with
    | zero =>
      intro b hb a ha
      rw [Nat.add_zero, hc] at hb
      exact (hu a (Option.some.inj hb ▸ ha)).ge
    | succ j ih =>
      rw [← Nat.add_assoc]
      exact (watchedRemaining_succ_of_lower hm pick hpick ih).1
  have he : k + (i - k) = i := Nat.add_sub_of_le hki
  have hn := hbefore _ hlt
  rw [he, watchedRemaining, W.start_eq] at hn
  obtain ⟨a, ha, har⟩ := List.countP_pos_iff.mp (Nat.pos_of_ne_zero hn)
  have hmin := layerAlgorithm_next_min_height_of_approximants m hm W.time W.next_eq
  exact le_antisymm ((hmin _ (W.cycle_mem hpick) a ha).trans (of_decide_eq_true har).le)
    (hlow _ W.cycle (by rw [he, W.start_eq]) _ W.dart_mem)

/-- A split seen by any of the watches has its first possible effect
at the same dual-ball readout as the parent jump. -/
theorem watchedPeel_activation_firstSettled {m : BMap} (hm : HasFiniteApproximants m)
    {pick : List (List m.Dart) → Option (List m.Dart)}
    (hpick : ∀ l c, pick l = some c → c ∈ l)
    {i : ℕ} (W : WatchedPeel layerAlgorithm m pick i) (rate : ℝ≥0)
    {r k : ℕ} (hk : FirstSettled m r k) :
    activationLevel rate (layerWatchHeight m pick) (i + 1) =
      ((boundarySideHeight m W.dart + 1 : ℕ) : ℝ≥0) / rate ∧
      (W.time < k ↔ boundarySideHeight m W.dart < r) := by
  refine ⟨?_, peel_before_firstSettled_iff hm hk W.next_eq⟩
  simp [activationLevel, watchedPeel_height_eq hm hpick W]

/-- A positive gluing mark records an actual side daughter in the
post-peel frontier, regardless of which watch selected the continuation. -/
theorem watchedPeel_sideDaughter_of_gluing {m : BMap} {A : EdgePeelingAlgorithm}
    {pick : List (List m.Dart) → Option (List m.Dart)}
    (hpick : ∀ l c, pick l = some c → c ∈ l)
    {i j : ℕ} (W : WatchedPeel A m pick i) {front : Bool}
    (hletter : W.letter = .gluing j front) (hj : 0 < j) :
    ∃ b ∈ (A.explore m (W.time + 1)).holes, b.length / 2 = j := by
  let e := A.explore m W.time
  have hf : m.leftFace W.dart ∈ e.faces := by
    by_contra hn
    rw [WatchedPeel.letter, ite_eq_left hn] at hletter
    contradiction
  have insertDaughter (b : List m.Dart)
      (hb : b ∈ [gluingFront W.dart W.cycle, gluingBack W.dart W.cycle])
      (hlen : b.length / 2 = j) :
      ∃ b ∈ (A.explore m (W.time + 1)).holes, b.length / 2 = j := by
    have hne : b ≠ [] := by
      intro h
      subst b
      simp at hlen
      omega
    refine ⟨b, ?_, hlen⟩
    rw [EdgePeelingAlgorithm.explore, W.next_eq]
    refine List.mem_flatMap.mpr ⟨W.cycle, W.cycle_mem hpick, ?_⟩
    rw [ite_eq_left W.dart_mem, peelHole_eq_gluingDaughters hf]
    exact List.mem_filter.mpr ⟨hb, decide_eq_true hne⟩
  rw [WatchedPeel.letter, ite_eq_right (not_not_intro hf)] at hletter
  by_cases h : W.daughter = gluingFront W.dart W.cycle
  · rw [ite_eq_left h] at hletter
    exact insertDaughter _ (by simp) (OrientedStep.gluing.inj hletter).1
  · rw [ite_eq_right h] at hletter
    exact insertDaughter _ (by simp) (OrientedStep.gluing.inj hletter).1

end GrowthFragmentationMartingales.T68R
