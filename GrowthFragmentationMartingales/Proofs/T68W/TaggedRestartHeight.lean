/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.MarkedDaughterStop
public import GrowthFragmentationMartingales.Proofs.P66.InfiniteWatchCover
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedWatchReadout
public import GrowthFragmentationMartingales.Proofs.T68R.GlobalBirth
public import GrowthFragmentationMartingales.Proofs.T68R.BirthClock
public import GrowthFragmentationMartingales.Proofs.T68R.PartialDaughterTurn
public import GrowthFragmentationMartingales.Proofs.P66.InfiniteWatchCover
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedWatchReadout

public section

open Set Filter PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open PlanarMapsGrowthFragmentations.K4InverseSampling
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68W

open T68 T68R P66

private theorem frontier_height_eq {m : BMap} (hm : HasFiniteApproximants m)
    {n : ℕ} {b : List m.Dart} (hb : b ∈ (layerAlgorithm.explore m n).holes)
    {a : m.Dart} (ha : a ∈ b) :
    exploredHeight (layerAlgorithm.explore m n) (m.edge a) = (boundarySideHeight m a : WithTop ℕ) := by
  let V := valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m n)
  exact exploredHeight_eq (layerAlgorithm_exploredPath_of_approximants m hm n _
    (V.right_side b hb a ha))


/-- A live tagged split realizes the own-peel clock increment, even
when other holes were explored between the previous and current hits. -/
theorem exists_watchedPeel_of_tagged_trace {A : EdgePeelingAlgorithm} {m : BMap}
    {mark : List m.Dart → Prop} {j N : ℕ} (T : FrontierMark A m mark N) (hN : j+1 ≤ N)
    {d : m.Dart} (hd : d ∈ T.hole j) (hn : A.next m (A.explore m j) = some d) :
    let pick (l : List (List m.Dart)) := l.find? (fun b => decide (mark b))
    ∃ W : WatchedPeel A m pick (T.peels j),
      W.time = j ∧ W.dart = d ∧ W.cycle = T.hole j ∧ W.daughter = T.hole (j+1) := by
  intro pick
  obtain ⟨r,hr,hs,hfirst⟩ := T.distSeq_at ((Nat.le_succ j).trans hN)
  have hc := T.child_after_hit hN hd hn
  let L := peelHole (A.explore m j).faces d (after d (T.hole j))
  have hp : pick L = some (T.hole (j+1)) := by
    change L.find? (fun b => decide (mark b)) = _
    cases he : L.find? (fun b => decide (mark b)) with
    | none =>
      exact (List.find?_eq_none.mp he _ hc (decide_eq_true (T.marked _ hN))).elim
    | some b =>
      have hb : b ∈ (A.explore m (j+1)).holes := by
        rw [EdgePeelingAlgorithm.explore,hn]
        exact List.mem_flatMap.mpr ⟨_,T.mem j ((Nat.le_succ j).trans hN),
          by simpa only [ite_eq_left hd] using List.mem_of_find?_eq_some he⟩
      exact congrArg some (T.unique _ hN b hb (of_decide_eq_true (List.find?_some (p := fun b => decide (mark b)) he)))
  exact ⟨⟨r,j,T.hole j,d,T.hole (j+1),hs,hr,hn,hd,hfirst,hp⟩,rfl,rfl,rfl,rfl⟩

/-- The uniform exterior height at the marked daughter's stop is the
height activation level of its birth split in the original watch. -/
theorem tagged_daughter_stop_eq_activationLevel {m : BMap} (hm : HasFiniteApproximants m)
    {mark : List m.Dart → Prop} {j slot n z : ℕ}
    (T : FrontierMark layerAlgorithm m mark (j+1)) {d : m.Dart}
    (hd : d ∈ T.hole j) (hn : layerAlgorithm.next m (layerAlgorithm.explore m j) = some d)
    (hs : MarkedDaughterStop mark (j+1) slot (boundarySideHeight m d) n z)
    {b : List m.Dart} (hz : (layerAlgorithm.explore m n).holes[z]? = some b)
    (rate : ℝ≥0) :
    let pick (l : List (List m.Dart)) := l.find? (fun b => decide (mark b))
    ∀ a ∈ b, ((boundarySideHeight m a : ℕ) : ℝ≥0) / rate =
      activationLevel rate (layerWatchHeight m pick) (T.peels j+1) := by
  intro pick a ha
  obtain ⟨W,_,he,_,_⟩ := exists_watchedPeel_of_tagged_trace T le_rfl hd hn
  have hh := markedDaughterStop_height hm hn hs hz a ha
  have hw := watchedPeel_height_eq hm (fun _ _ => List.mem_of_find?_eq_some) W
  rw [he] at hw
  simp [pick,hh,activationLevel,hw]

/-- If the tagged daughter stays live for its own partial-turn budget,
it has a branch-local uniform restart within that budget. Other holes
can be peeled before this global stopping time. -/
theorem exists_markedDaughterStop_of_ownPeel_budget {m : BMap} (hm : HasFiniteApproximants m)
    {mark : List m.Dart → Prop} {j N slot : ℕ}
    (T : FrontierMark layerAlgorithm m mark N) (hN : j+1 ≤ N) {d : m.Dart}
    (hd : d ∈ T.hole j) (hn : layerAlgorithm.next m (layerAlgorithm.explore m j) = some d)
    (hslot : (layerAlgorithm.explore m (j+1)).holes[slot]? = some (T.hole (j+1)))
    (hbudget : T.peels j + 1 + (T.hole (j+1)).length ≤ T.peels N) :
    ∃ n ≤ N, ∃ z, MarkedDaughterStop mark (j+1) slot (boundarySideHeight m d) n z ∧
      T.peels n ≤ T.peels j + 1 + (T.hole (j+1)).length := by
  let A := layerAlgorithm
  let r := boundarySideHeight m d
  let pick (l : List (List m.Dart)) := l.find? (fun b => decide (mark b))
  have hmono : Monotone T.peels := monotone_nat_of_le_succ (fun i => by
    rw [FrontierMark.peels]
    exact Nat.le_add_right _ _)
  have he : T.peels (j+1) = T.peels j + 1 := by
    rw [FrontierMark.peels,ite_eq_left ⟨d,hd,hn⟩]
  obtain ⟨W,_,heD,_,heChild⟩ := exists_watchedPeel_of_tagged_trace T hN hd hn
  obtain ⟨L,hL,_,_,huniform⟩ := watchedPeel_exists_partial_turn hm
    (fun _ _ => List.mem_of_find?_eq_some) W
  rw [heChild,heD] at hL
  rw [heD] at huniform
  have hlen : L ≤ (T.hole (j+1)).length := hL.trans List.countP_le_length
  obtain ⟨s,hsN,hs⟩ : ∃ s ≤ N, T.peels s = T.peels j + 1 + L :=
    T.peels_attains (s := N) ((Nat.add_le_add_left hlen _).trans hbudget)
  let S := max s (j+1)
  have hSN : S ≤ N := max_le hsN hN
  have hSbirth : j+1 ≤ S := le_max_right _ _
  have hS : T.peels S = T.peels j + 1 + L := by
    by_cases h : s ≤ j+1
    · have h' := hmono h
      rw [he,hs] at h'
      rw [show S = j+1 from max_eq_right h,he]
      omega
    · rw [show S = s from max_eq_left (le_of_not_ge h),hs]
  obtain ⟨_,_,hseq,_⟩ := T.distSeq_at hSN
  have hseq' : (A.distSeq m pick (T.peels j + 1 + L)).2 = some (T.hole S) := by
    rw [← hS]
    exact congrArg Prod.snd hseq
  have huniform' : ∀ a ∈ T.hole S, boundarySideHeight m a = r+1 :=
    huniform _ hseq'
  let P (n : ℕ) := j+1 ≤ n ∧ n ≤ S ∧ ∀ a ∈ T.hole n,
    (r : WithTop ℕ) < exploredHeight (A.explore m n) (m.edge a)
  have hPS : P S := by
    refine ⟨hSbirth,le_rfl,fun a ha => ?_⟩
    rw [frontier_height_eq hm (T.mem S hSN) ha,huniform' a ha]
    exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_self _)
  let hP : ∃ n, P n := ⟨S,hPS⟩
  let n := Nat.find hP
  obtain ⟨hn₀,hnS,hheight⟩ := Nat.find_spec hP
  have hnN : n ≤ N := hnS.trans hSN
  obtain ⟨z,hz,hget⟩ := List.getElem_of_mem (T.mem n hnN)
  let V : FrontierMark A m mark n :=
    ⟨T.hole,fun l hl => T.frontier l (hl.trans hnN),fun l hl => T.mem l (hl.trans hnN),
      fun l hl => T.marked l (hl.trans hnN),fun l hl => T.unique l (hl.trans hnN)⟩
  refine ⟨n,hnN,z,⟨hn₀,V,hslot,?_,hheight,?_⟩,?_⟩
  · rw [List.getElem?_eq_getElem hz,hget]
  · intro l hl hln
    have H : ¬ ∀ a ∈ T.hole l, (r : WithTop ℕ) <
        exploredHeight (A.explore m l) (m.edge a) :=
      fun hp => Nat.find_min hP hln ⟨hl,hln.le.trans hnS,hp⟩
    push Not at H
    exact H
  · exact (hmono hnS).trans (hS.trans_le (Nat.add_le_add_left hlen _))


/-- The selected uniform restart heights on the actual tagged daughters
converge to the activation of the matched jump on the limiting clock. -/
theorem tendsto_tagged_daughter_stop_height_of_aligned_mesh
    {m : ℕ → BMap} (hm : ∀ i, HasFiniteApproximants (m i))
    {mark : ∀ i, List (m i).Dart → Prop} {j slot n z : ℕ → ℕ}
    (T : ∀ i, FrontierMark layerAlgorithm (m i) (mark i) (j i+1))
    {d e : ∀ i, (m i).Dart}
    (hd : ∀ i, d i ∈ (T i).hole (j i))
    (hn : ∀ i, layerAlgorithm.next (m i) (layerAlgorithm.explore (m i) (j i)) = some (d i))
    (hs : ∀ i, MarkedDaughterStop (mark i) (j i+1) (slot i)
      (boundarySideHeight (m i) (d i)) (n i) (z i))
    {b : ∀ i, List (m i).Dart}
    (hz : ∀ i, (layerAlgorithm.explore (m i) (n i)).holes[z i]? = some (b i))
    (he : ∀ i, e i ∈ b i)
    {a c : ℕ → ℝ≥0} (ha : Tendsto a atTop atTop) (hc : Tendsto c atTop atTop)
    {align : ℕ → ℝ≥0 ≃o ℝ≥0} (halign : TendstoUniformly (fun i t => align i t) id atTop)
    {s : ℝ≥0} (hs₀ : 0 < s) {ζ : ℝ≥0∞} (hsLive : s ∈ beforeAbsorption ζ)
    (hmatch : ∀ᶠ i in atTop, (T i).peels (j i)+1 = ⌈a i * align i s⌉₊)
    {u : ℕ → ℕ → ℝ} {g : Path} (hg : IsCadlag g) (hdrop : 0 < drop g s)
    (hu : ∀ V, TendstoUniformlyOn (fun i t => meshPath (a i) (u i) (align i t)) g atTop (Iic V))
    {clock : ℝ≥0 → ℝ≥0} (hcont : ContinuousOn clock (beforeAbsorption ζ))
    (hclock : ∀ V ∈ beforeAbsorption ζ, TendstoUniformlyOn
      (fun i => meshPath (a i) (fun k => (layerWatchHeight (m i)
        (fun l => l.find? (fun b => decide (mark i b))) k : ℝ≥0) / c i)) clock atTop (Iic V)) :
    Tendsto (fun i => (boundarySideHeight (m i) (e i) : ℝ≥0) / c i) atTop (𝓝 (clock s)) := by
  have H := tendsto_peelDrop_and_activationLevel ha hc hg halign hu hclock hcont hs₀ hsLive hdrop
  have hlim := (continuous_snd.tendsto (drop g s,clock s)).comp H
  refine hlim.congr' ?_
  filter_upwards [hmatch] with i hi
  have hh := tagged_daughter_stop_eq_activationLevel (hm i) (T i) (hd i) (hn i) (hs i) (hz i) (c i)
    (e i) (he i)
  rw [hi] at hh
  exact hh.symm


/-- Two live traces of a mark have the same frontier and count
through their common horizon. -/
theorem tagged_trace_agrees_on_overlap {A : EdgePeelingAlgorithm} {m : BMap}
    {mark : List m.Dart → Prop} {N M : ℕ} (T : FrontierMark A m mark N)
    (V : FrontierMark A m mark M) {j : ℕ} (hj : j ≤ N) (hj' : j ≤ M) :
    T.hole j = V.hole j ∧ T.peels j = V.peels j := by
  have he (i : ℕ) (hi : i ≤ N) (hi' : i ≤ M) : T.hole i = V.hole i :=
    V.unique i hi' _ (T.mem i hi) (T.marked i hi)
  refine ⟨he j hj hj',?_⟩
  induction j with
  | zero => rfl
  | succ i ih =>
    have hi := (Nat.le_succ i).trans hj
    have hi' := (Nat.le_succ i).trans hj'
    rw [FrontierMark.peels,FrontierMark.peels,ih hi hi',he i hi hi']

/-- The infinite tag always reaches its daughter's uniform restart
within the own-peel budget. -/
theorem exists_infinite_markedDaughterStop {m : BMap} {ℓ j slot : ℕ}
    (hm : InfiniteWatchGood layerAlgorithm ℓ m)
    (T : FrontierMark layerAlgorithm m (fun b => (m.inside b).Infinite) (j+1))
    {d : m.Dart} (hd : d ∈ T.hole j)
    (hn : layerAlgorithm.next m (layerAlgorithm.explore m j) = some d)
    (hslot : (layerAlgorithm.explore m (j+1)).holes[slot]? = some (T.hole (j+1))) :
    ∃ n z, MarkedDaughterStop (fun b => (m.inside b).Infinite) (j+1) slot
      (boundarySideHeight m d) n z := by
  let k := T.peels j + 1 + (T.hole (j+1)).length
  obtain ⟨N,hk,_⟩ := infiniteWatch_attains layerAlgorithm layerAlgorithm_exhaustive hm k
  let V := infiniteFrontierMark layerAlgorithm hm.approx hm.frontier (max N (j+1))
  have hNV : N ≤ max N (j+1) := le_max_left _ _
  have hjV : j+1 ≤ max N (j+1) := le_max_right _ _
  have H := tagged_trace_agrees_on_overlap T V (Nat.le_succ j) ((Nat.le_succ j).trans hjV)
  have H' := tagged_trace_agrees_on_overlap T V le_rfl hjV
  have he : V.peels N = k := (infiniteFrontierMark_peels_eq layerAlgorithm hm _ _ _).trans hk
  have hmono : Monotone V.peels := monotone_nat_of_le_succ (fun i => by
    rw [FrontierMark.peels]
    exact Nat.le_add_right _ _)
  have hbudget : V.peels j + 1 + (V.hole (j+1)).length ≤ V.peels (max N (j+1)) := by
    rw [← H.2,← H'.1]
    change k ≤ V.peels (max N (j+1))
    rw [← he]
    exact hmono hNV
  obtain ⟨n,_,z,hz,_⟩ := exists_markedDaughterStop_of_ownPeel_budget hm.approx V hjV
    (H.1 ▸ hd) hn (H'.1 ▸ hslot) hbudget
  exact ⟨n,z,hz⟩


/-- A pointed tag that is live at the end of the own-peel budget
reaches the actual branch-local uniform restart. -/
theorem exists_pointed_markedDaughterStop_of_positive_future (m : PMap) [Finite m.map.Dart]
    {j slot : ℕ}
    (T : FrontierMark layerAlgorithm m.map (fun b => m.pt ∈ fillingVertices b) (j+1))
    {d : m.map.Dart} (hd : d ∈ T.hole j)
    (hn : layerAlgorithm.next m.map (layerAlgorithm.explore m.map j) = some d)
    (hslot : (layerAlgorithm.explore m.map (j+1)).holes[slot]? = some (T.hole (j+1)))
    (hlive : 0 < layerAlgorithm.perimPointed m (T.peels j + 1 + (T.hole (j+1)).length + 1)) :
    ∃ n z, MarkedDaughterStop (fun b => m.pt ∈ fillingVertices b) (j+1) slot
      (boundarySideHeight m.map d) n z := by
  let k := T.peels j + 1 + (T.hole (j+1)).length
  obtain ⟨N,V,_,hN,hNV,_,_⟩ :=
    exists_pointed_tagged_trace_at_peel layerAlgorithm_exhaustive m (k := k) hlive
  have hjN : j+1 ≤ N+1 := by
    by_contra! h
    have H := tagged_trace_agrees_on_overlap T V (show N ≤ j+1 by omega) (Nat.le_succ N)
    have hmono : Monotone T.peels := monotone_nat_of_le_succ (fun i => by
      rw [FrontierMark.peels]
      exact Nat.le_add_right _ _)
    have hh := hmono (show N ≤ j by omega)
    rw [H.2,hN] at hh
    dsimp [k] at hh
    omega
  have H := tagged_trace_agrees_on_overlap T V (Nat.le_succ j) ((Nat.le_succ j).trans hjN)
  have H' := tagged_trace_agrees_on_overlap T V le_rfl hjN
  have hbudget : V.peels j + 1 + (V.hole (j+1)).length ≤ V.peels (N+1) := by
    rw [← H.2,← H'.1,hNV]
    exact Nat.le_succ k
  obtain ⟨n,_,z,hz,_⟩ := exists_markedDaughterStop_of_ownPeel_budget
    (finite_hasFiniteApproximants m.map) V hjN (H.1 ▸ hd) hn (H'.1 ▸ hslot) hbudget
  exact ⟨n,z,hz⟩


end GrowthFragmentationMartingales.T68W
