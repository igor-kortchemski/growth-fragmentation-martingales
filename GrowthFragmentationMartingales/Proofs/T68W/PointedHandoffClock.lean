/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.TaggedMeshReadout
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedStoppedMesh
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedRestartHeight
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedRows
public import GrowthFragmentationMartingales.Proofs.T68R.CodedSiblingUpdate

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68W

open T68 T68R P66

open K4InverseSampling

/-- If the mark is still visible at a settled layer, the trace has
performed exactly the number of pointed peels selected by the layer clock. -/
theorem layerWatchStart_pointed_eq_of_firstSettled {u : PMap} [Finite u.map.Dart] {r n : ℕ}
    (hn : FirstSettled u.map r n)
    (T : FrontierMark layerAlgorithm u.map (fun b => u.pt ∈ fillingVertices b) n) :
    layerWatchStart u.map (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt) r = T.peels n := by
  let m := u.map
  let A := layerAlgorithm
  let pick := EdgePeelingAlgorithm.pickPointed m.toRootedMap u.pt
  let S := A.distSeq m pick
  let k := layerWatchStart m pick r
  let hm := finite_hasFiniteApproximants m
  have H := layerWatchStart_spec hm pick (fun _ _ => List.mem_of_find?_eq_some) r
  have hcount : Monotone T.peels := monotone_nat_of_le_succ (fun j => by
    rw [FrontierMark.peels]
    exact Nat.le_add_right ..)
  obtain ⟨s, _, hSn, _⟩ := T.distSeq_at (le_rfl : n ≤ n)
  have hlo : k ≤ T.peels n := by
    by_contra! h
    obtain ⟨s', b, d, he, hd, hlt⟩ := H.2 _ h
    have hb : b = T.hole n := Option.some.inj (congrArg Prod.snd (he.symm.trans hSn))
    subst b
    have F := valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m n)
    have h := hn.1 _ (T.mem n le_rfl) d hd
    rw [exploredHeight_eq (layerAlgorithm_exploredPath m n _
      (F.right_side _ (T.mem n le_rfl) d hd))] at h
    exact hlt.not_ge (WithTop.coe_le_coe.mp h)
  refine le_antisymm hlo (le_of_not_gt fun h => ?_)
  obtain ⟨v, hv, hvk⟩ := T.peels_attains hlo
  obtain ⟨w, hw, hwk⟩ := T.peels_attains (Nat.succ_le_of_lt h)
  obtain ⟨s₀, _, hS₀, _⟩ := T.distSeq_at hv
  obtain ⟨s₁, hs₁, hS₁, _⟩ := T.distSeq_at hw
  change S (T.peels v) = (s₀, some (T.hole v)) at hS₀
  change S (T.peels w) = (s₁, some (T.hole w)) at hS₁
  rw [hvk] at hS₀
  rw [hwk] at hS₁
  have hmem := distSeq_some_mem_holes A m pick (fun h => List.mem_of_find?_eq_some h) k hS₀
  have hex := exists_peel_on_hole_of_finite A layerAlgorithm_exhaustive m hmem
  obtain ⟨hstart, d, hdc, hd⟩ := Nat.find_spec hex
  have hfirst (t : ℕ) (ht : s₀ ≤ t) (ht' : t < Nat.find hex) (b : m.Dart) (hb : b ∈ T.hole v) :
      A.next m (A.explore m t) ≠ some b :=
    fun hbad => ht'.not_ge (Nat.find_min' hex ⟨ht, b, hb, hbad⟩)
  have hnext := distSeq_succ_of_first A m pick hS₀ hstart hd hdc hfirst
  have htime : Nat.find hex + 1 = s₁ := congrArg Prod.fst (hnext.symm.trans hS₁)
  have ht : Nat.find hex < n := by
    apply Nat.lt_of_succ_le
    rw [show (Nat.find hex).succ = s₁ from htime]
    exact hs₁.trans hw
  have hlow := (peel_before_firstSettled_iff hm hn hd).mp ht
  have hheight := H.1 (T.hole v) (congrArg Prod.snd hS₀) d hdc
  exact hlow.ne hheight

/-- If the mark has a live peel after reaching a layer, the global
settling time of that layer lies within the same live marked trace. -/
theorem firstSettled_le_live_pointed_horizon
    {u : PMap} [Finite u.map.Dart] {r n N : ℕ} (hn : FirstSettled u.map r n)
    (T : FrontierMark layerAlgorithm u.map (fun b => u.pt ∈ fillingVertices b) N)
    (hbudget : layerWatchStart u.map (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt) r <
      T.peels N) : n ≤ N := by
  let m := u.map
  let A := layerAlgorithm
  let pick := EdgePeelingAlgorithm.pickPointed m.toRootedMap u.pt
  let S := A.distSeq m pick
  let k := layerWatchStart m pick r
  let hm := finite_hasFiniteApproximants m
  have H := layerWatchStart_spec hm pick (fun _ _ => List.mem_of_find?_eq_some) r
  obtain ⟨v, hv, hvk⟩ := T.peels_attains hbudget.le
  obtain ⟨w, hw, hwk⟩ := T.peels_attains (Nat.succ_le_of_lt hbudget)
  obtain ⟨s₀, _, hS₀, _⟩ := T.distSeq_at hv
  obtain ⟨s₁, hs₁, hS₁, _⟩ := T.distSeq_at hw
  change S (T.peels v) = (s₀, some (T.hole v)) at hS₀
  change S (T.peels w) = (s₁, some (T.hole w)) at hS₁
  rw [hvk] at hS₀
  rw [hwk] at hS₁
  have hmem := distSeq_some_mem_holes A m pick (fun h => List.mem_of_find?_eq_some h) k hS₀
  have hex := exists_peel_on_hole_of_finite A layerAlgorithm_exhaustive m hmem
  obtain ⟨hstart, d, hdc, hd⟩ := Nat.find_spec hex
  have hfirst (t : ℕ) (ht : s₀ ≤ t) (ht' : t < Nat.find hex) (b : m.Dart) (hb : b ∈ T.hole v) :
      A.next m (A.explore m t) ≠ some b :=
    fun hbad => ht'.not_ge (Nat.find_min' hex ⟨ht, b, hb, hbad⟩)
  have hnext := distSeq_succ_of_first A m pick hS₀ hstart hd hdc hfirst
  have htime : Nat.find hex + 1 = s₁ := congrArg Prod.fst (hnext.symm.trans hS₁)
  have hheight := H.1 (T.hole v) (congrArg Prod.snd hS₀) d hdc
  have hpeel : n ≤ Nat.find hex := by
    by_contra! h
    exact ((peel_before_firstSettled_iff hm hn hd).mp h).not_ge hheight.ge
  have hs : Nat.find hex + 1 ≤ N := htime.symm ▸ hs₁.trans hw
  exact hpeel.trans ((Nat.le_succ _).trans hs)

private theorem layerWatchStart_le_of_live_pointed_frontier
    {u : PMap} [Finite u.map.Dart] {r n N : ℕ}
    (T : FrontierMark layerAlgorithm u.map (fun b => u.pt ∈ fillingVertices b) N) (hn : n ≤ N)
    (hlevel : ∀ d ∈ T.hole n, (r : WithTop ℕ) ≤
      exploredHeight (layerAlgorithm.explore u.map n) (u.map.edge d)) :
    layerWatchStart u.map (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt) r ≤ T.peels n := by
  let pick := EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt
  have H := layerWatchStart_spec (finite_hasFiniteApproximants u.map) pick
    (fun _ _ => List.mem_of_find?_eq_some) r
  obtain ⟨s, _, hSn, _⟩ := T.distSeq_at hn
  by_contra! h
  obtain ⟨s', b, d, he, hd, hlt⟩ := H.2 _ h
  have hb : b = T.hole n := Option.some.inj (congrArg Prod.snd (he.symm.trans hSn))
  subst b
  have F := valid_of_edgeReachable (perimeter_pos u.map) (explore_reachable layerAlgorithm u.map n)
  have H' := hlevel d hd
  rw [exploredHeight_eq (layerAlgorithm_exploredPath u.map n _ (F.right_side _ (T.mem n hn) d hd))] at H'
  exact hlt.not_ge (WithTop.coe_le_coe.mp H')

/-- Positivity for the tagged daughter's partial turn and one more
own peel ensures that the mark is still live at the common settled layer. -/
theorem exists_firstSettled_live_pointed_of_positive_future
    {u : PMap} [Finite u.map.Dart] {j : ℕ}
    (T : FrontierMark layerAlgorithm u.map (fun b => u.pt ∈ fillingVertices b) (j+1))
    {d : u.map.Dart} (hd : d ∈ T.hole j)
    (hnext : layerAlgorithm.next u.map (layerAlgorithm.explore u.map j) = some d)
    (hlive : 0 < layerAlgorithm.perimPointed u (T.peels j + 1 + (T.hole (j+1)).length + 1)) :
    ∃ (n : ℕ) (V : FrontierMark layerAlgorithm u.map (fun b => u.pt ∈ fillingVertices b) n),
      j+1 ≤ n ∧ FirstSettled u.map (boundarySideHeight u.map d + 1) n ∧
        ∀ s ≤ j+1, V.hole s = T.hole s := by
  let k := T.peels j + 1 + (T.hole (j+1)).length
  obtain ⟨N,W,_,hN,hNW,_,_⟩ :=
    exists_pointed_tagged_trace_at_peel layerAlgorithm_exhaustive u (k := k) hlive
  have hjN : j+1 ≤ N+1 := by
    by_contra! h
    have H := tagged_trace_agrees_on_overlap T W (show N ≤ j+1 by omega) (Nat.le_succ N)
    have hmono : Monotone T.peels := monotone_nat_of_le_succ (fun i => by
      rw [FrontierMark.peels]
      exact Nat.le_add_right ..)
    have hh := hmono (show N ≤ j by omega)
    rw [H.2,hN] at hh
    dsimp [k] at hh
    omega
  have H := tagged_trace_agrees_on_overlap T W (Nat.le_succ j) ((Nat.le_succ j).trans hjN)
  have H' := tagged_trace_agrees_on_overlap T W le_rfl hjN
  let r := boundarySideHeight u.map d + 1
  let hm := finite_hasFiniteApproximants u.map
  obtain ⟨slot,hslot⟩ := List.getElem?_of_mem (W.mem _ hjN)
  have hbudget : W.peels j + 1 + (W.hole (j+1)).length < W.peels (N+1) := by
    rw [← H.2,← H'.1,hNW]
    exact Nat.lt_succ_self k
  obtain ⟨v,hvN,z,hstop,hv⟩ := exists_markedDaughterStop_of_ownPeel_budget hm W hjN
    (H.1 ▸ hd) hnext hslot hbudget.le
  obtain ⟨hvj,V,_,_,hlevel,_⟩ := hstop
  have hV : V.hole v = W.hole v := (tagged_trace_agrees_on_overlap V W le_rfl hvN).1
  have hstart := layerWatchStart_le_of_live_pointed_frontier (r := r) W hvN (by
    intro e he
    have H'' := hlevel e (hV.symm ▸ he)
    have F := valid_of_edgeReachable (perimeter_pos u.map) (explore_reachable layerAlgorithm u.map v)
    rw [exploredHeight_eq (layerAlgorithm_exploredPath u.map v _
      (F.right_side _ (W.mem v hvN) e he))] at H'' ⊢
    exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp H'')))
  obtain ⟨n,hn⟩ := exists_firstSettled u.map hm r
  have hnN := firstSettled_le_live_pointed_horizon hn W (hstart.trans_lt (hv.trans_lt hbudget))
  have hj : j+1 ≤ n := Nat.succ_le_of_lt ((peel_before_firstSettled_iff hm hn hnext).mpr
    (Nat.lt_succ_self _))
  let V' : FrontierMark layerAlgorithm u.map (fun b => u.pt ∈ fillingVertices b) n :=
    ⟨W.hole, fun i hi => W.frontier i (hi.trans hnN), fun i hi => W.mem i (hi.trans hnN),
      fun i hi => W.marked i (hi.trans hnN), fun i hi => W.unique i (hi.trans hnN)⟩
  exact ⟨n,V',hj,hn,fun s hs => (tagged_trace_agrees_on_overlap V' T (hs.trans hj) hs).1⟩

/-- At every earlier height the actual root coordinate agrees with
the stopped pointed mesh if the ambient marked prefix still carries
the root address and both peeling tests hold there. -/
theorem retainedLabelAt_root_eq_sampled_pointed_before_handoff
    {u : PMap} [Finite u.map.Dart] {n t r l cutoff : ℕ}
    (hl : 0 < l) (T : FrontierMark layerAlgorithm u.map (fun b => u.pt ∈ fillingVertices b) n)
    {k : ℕ} (hk : k ≤ t) (ht : t ≤ n) (hr : FirstSettled u.map r k)
    (hroot : retainedRootAtPeel layerAlgorithm u.map cutoff k = some (T.hole k))
    (hkeep : ∀ i ≤ T.peels t, cutoff < layerAlgorithm.perimPointed u i)
    (hdrop : ∀ i < T.peels t, layerAlgorithm.perimPointed u i ≤
      layerAlgorithm.perimPointed u (i + 1) + cutoff + 1)
    {rate time : ℝ≥0} (htime : ⌊rate * time⌋₊ = r) :
    retainedLabelAt l cutoff r u.map [] =
      sampledPath rate (layerWatchHeight u.map (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt))
        (stoppedMeshValues (((cutoff : ℝ) + 1) / l) ((cutoff : ℝ) / l)
          (fun i => (layerAlgorithm.perimPointed u i : ℝ) / l)) time := by
  let pick := EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt
  let P (i : ℕ) := (layerAlgorithm.perimPointed u i : ℝ) / l
  let U := stoppedMeshValues (((cutoff : ℝ) + 1) / l) ((cutoff : ℝ) / l) P
  have hU (i : ℕ) (hi : (layerAlgorithm.distSeq u.map pick i).2 = none) : U i = 0 := by
    have hz : layerAlgorithm.perimPointed u i = 0 := by
      change ((layerAlgorithm.distSeq u.map pick i).2.map List.length).getD 0 / 2 = 0
      rw [hi]
      simp
    simp [U, stoppedMeshValues, P, hz]
  let T' : FrontierMark layerAlgorithm u.map (fun b => u.pt ∈ fillingVertices b) k :=
    ⟨T.hole, fun j hj => T.frontier j (hj.trans (hk.trans ht)), fun j hj => T.mem j (hj.trans (hk.trans ht)),
      fun j hj => T.marked j (hj.trans (hk.trans ht)), fun j hj => T.unique j (hj.trans (hk.trans ht))⟩
  have he (j : ℕ) : T'.peels j = T.peels j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [FrontierMark.peels, FrontierMark.peels, ih]
  change retainedLabelAt l cutoff r u.map [] = sampledPath rate (layerWatchHeight u.map pick) U time
  rw [sampledPath_layerWatchHeight (finite_hasFiniteApproximants u.map) pick
    (fun _ _ => List.mem_of_find?_eq_some) U hU, htime, layerWatchStart_pointed_eq_of_firstSettled hr T', he]
  rw [retainedLabelAt_root_of_firstSettled hr, hroot, Option.map_some, Option.getD_some,
    ← perimPointed_eq_of_tagged_trace (finite_hasFiniteApproximants u.map) T (hk.trans ht)]
  change P (T.peels k) = U (T.peels k)
  have hcount : Monotone T.peels := monotone_nat_of_le_succ (fun j => by
    rw [FrontierMark.peels]
    exact Nat.le_add_right ..)
  have hl' : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hv (i : ℕ) (hi : i ≤ T.peels k) : (cutoff : ℝ) / l < P i :=
    (div_lt_div_iff_of_pos_right hl').mpr (by exact_mod_cast hkeep i (hi.trans (hcount hk)))
  have hd (i : ℕ) (hi : i < T.peels k) : P i - P (i + 1) ≤ ((cutoff : ℝ) + 1) / l := by
    dsimp only [P]
    rw [← sub_div, div_le_div_iff_of_pos_right hl', sub_le_iff_le_add]
    have H := hdrop i (hi.trans_le (hcount hk))
    exact_mod_cast (show layerAlgorithm.perimPointed u i ≤
      cutoff + 1 + layerAlgorithm.perimPointed u (i + 1) by omega)
  simp only [U, stoppedMeshValues, ite_eq_left (And.intro hv hd)]

/-- The actual root path before the matched activation time is the
pointed observation sampled on the ambient layer clock. -/
theorem retainedLabelPathAt_root_before_pointed_activation
    {u : PMap} [Finite u.map.Dart] {j n l cutoff : ℕ} (hl : 0 < l)
    (T : FrontierMark layerAlgorithm u.map (fun b => u.pt ∈ fillingVertices b) n) (hjn : j ≤ n)
    {d : u.map.Dart}
    (hd : layerAlgorithm.next u.map (layerAlgorithm.explore u.map j) = some d)
    (hroot : ∀ k ≤ j, retainedRootAtPeel layerAlgorithm u.map cutoff k = some (T.hole k))
    (hkeep : ∀ i ≤ T.peels j, cutoff < layerAlgorithm.perimPointed u i)
    (hdrop : ∀ i < T.peels j, layerAlgorithm.perimPointed u i ≤
      layerAlgorithm.perimPointed u (i + 1) + cutoff + 1)
    {θ : ℝ} {t : ℝ≥0}
    (ht : t < ((boundarySideHeight u.map d + 1 : ℕ) : ℝ≥0) / ((l : ℝ) ^ (θ - 1)).toNNReal) :
    retainedLabelPathAt θ cutoff l u.map t [] =
      sampledPath ((l : ℝ) ^ (θ - 1)).toNNReal
        (layerWatchHeight u.map (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt))
        (stoppedMeshValues (((cutoff : ℝ) + 1) / l) ((cutoff : ℝ) / l)
          (fun i => (layerAlgorithm.perimPointed u i : ℝ) / l)) t := by
  let rate := ((l : ℝ) ^ (θ - 1)).toNNReal
  let r := ⌊rate * t⌋₊
  let hfin := finite_hasFiniteApproximants u.map
  obtain ⟨k, hk⟩ := exists_firstSettled u.map hfin r
  have hpos : 0 < rate := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hl) _)
  have hlo : r < boundarySideHeight u.map d + 1 := by
    change ⌊rate * t⌋₊ < _
    rw [Nat.floor_lt zero_le, mul_comm]
    exact (lt_div_iff₀ hpos).mp ht
  have hkj : k ≤ j := le_of_not_gt fun hj =>
    (not_lt_of_ge (Nat.le_of_lt_succ hlo)) ((peel_before_firstSettled_iff hfin hk hd).mp hj)
  have H := retainedLabelAt_root_eq_sampled_pointed_before_handoff hl T hkj hjn hk
    (hroot k hkj) hkeep hdrop (rate := rate) (time := t) (r := r) rfl
  change retainedLabelAt l cutoff ⌊(l : ℝ) ^ (θ - 1) * (t : ℝ)⌋₊ u.map [] = _
  have hf : r = ⌊(l : ℝ) ^ (θ - 1) * (t : ℝ)⌋₊ := by
    change ⌊((rate * t : ℝ≥0) : ℝ)⌋₊ = _
    rw [NNReal.coe_mul, show (rate : ℝ) = (l : ℝ) ^ (θ - 1) from
      Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg l) _)]
  rw [← hf]
  exact H

/-- The restarted integer-height clock is the ambient clock with
the activation layer removed. The identity includes the activation time. -/
theorem floor_restart_clock {a : ℝ} (ha : 0 < a) {r : ℕ} {t : ℝ}
    (ht : (r : ℝ) / a ≤ t) :
    ⌊a * t⌋₊ = r + ⌊a * (t - r / a)⌋₊ := by
  have he : a * t = a * (t - r / a) + r := by
    rw [mul_sub, mul_comm a ((r : ℝ) / a), div_mul_cancel₀ _ ha.ne', sub_add_cancel]
  rw [he, Nat.floor_add_natCast (mul_nonneg ha.le (sub_nonneg.mpr ht)), Nat.add_comm]

/-- The height readout restored at a handoff gives the physical path
by concatenating the stopped prefix and the scaled restart. -/
theorem retainedLabelPathAt_eq_restored_restart {m : BMap} {l cutoff r : ℕ} {θ : ℝ}
    (hl : 0 < l) (P : ℕ → List Bool → ℝ) (Z : RetainedMarkedReadout) (mass : ℝ)
    (hZ : retainedMarkedReadout l cutoff 0 0 [] m =
      restoreRestartPrefix r P (scaleMarkedReadoutMass mass Z))
    (t : ℝ≥0) (v : List Bool) :
    let a := (l : ℝ) ^ (θ - 1)
    retainedLabelPathAt θ cutoff l m t v =
      if (t : ℝ) < r / a then P ⌊a * t⌋₊ v else
        mass * Z.1 ⌊a * ((t : ℝ) - r / a)⌋₊ v := by
  intro a
  have ha : 0 < a := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hl) _
  have he := congrFun (congrFun (congrArg Prod.fst hZ) ⌊a * (t : ℝ)⌋₊) v
  have hv : retainedLabelPathAt θ cutoff l m t v =
      (retainedMarkedReadout l cutoff 0 0 [] m).1 ⌊a * (t : ℝ)⌋₊ v := by
    simp only [retainedLabelPathAt, retainedMarkedReadout, zero_add, List.nil_append, a]
  rw [hv, he]
  have hdate : ⌊a * (t : ℝ)⌋₊ < r ↔ (t : ℝ) < r / a := by
    rw [Nat.floor_lt (mul_nonneg ha.le t.coe_nonneg), lt_div_iff₀ ha, mul_comm]
  by_cases ht : (t : ℝ) < r / a
  · simp only [restoreRestartPrefix, ite_eq_left (hdate.mpr ht), ite_eq_left ht]
  · have hh : r ≤ ⌊a * (t : ℝ)⌋₊ := le_of_not_gt (hdate.not.mpr ht)
    simp only [restoreRestartPrefix, ite_eq_right (not_lt.mpr hh), ite_eq_right ht,
      ambientizeMarkedReadout, ite_eq_left hh, scaleMarkedReadoutMass]
    rw [floor_restart_clock ha (le_of_not_gt ht), Nat.add_sub_cancel_left]

/-- Sampling the stopped pointed mesh gives the erased root prefix
exactly on both sides of the common activation layer. -/
theorem erased_retainedLabelPathAt_root_eq_sampled_pointed_handoff
    {u : PMap} [Finite u.map.Dart] {j n l cutoff : ℕ} (hl : 0 < l)
    (T : FrontierMark layerAlgorithm u.map (fun b => u.pt ∈ fillingVertices b) n) (hjn : j+1 ≤ n)
    {d : u.map.Dart}
    (hd : layerAlgorithm.next u.map (layerAlgorithm.explore u.map j) = some d)
    (hn : FirstSettled u.map (boundarySideHeight u.map d + 1) n)
    (hroot : ∀ k ≤ j, retainedRootAtPeel layerAlgorithm u.map cutoff k = some (T.hole k))
    (hkeep : ∀ i ≤ T.peels j, cutoff < layerAlgorithm.perimPointed u i)
    (hdrop : ∀ i < T.peels j, layerAlgorithm.perimPointed u i ≤
      layerAlgorithm.perimPointed u (i + 1) + cutoff + 1)
    (hstop : layerAlgorithm.perimPointed u (T.peels (j+1)) ≤ cutoff ∨
      T.peels j < T.peels (j+1) ∧ layerAlgorithm.perimPointed u (T.peels (j+1)) + cutoff + 1 <
        layerAlgorithm.perimPointed u (T.peels j)) (θ : ℝ) :
    let rate := ((l : ℝ) ^ (θ - 1)).toNNReal
    let r := boundarySideHeight u.map d + 1
    let date := ((r : ℝ≥0) / rate)
    (fun t => if t < date then retainedLabelPathAt θ cutoff l u.map t [] else 0) =
      sampledPath rate
        (layerWatchHeight u.map (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt))
        (stoppedMeshValues (((cutoff : ℝ) + 1) / l) ((cutoff : ℝ) / l)
          (fun i => (layerAlgorithm.perimPointed u i : ℝ) / l)) := by
  intro rate r date
  let pick := EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt
  let P (i : ℕ) := (layerAlgorithm.perimPointed u i : ℝ) / l
  let U := stoppedMeshValues (((cutoff : ℝ) + 1) / l) ((cutoff : ℝ) / l) P
  have hU (i : ℕ) (hi : (layerAlgorithm.distSeq u.map pick i).2 = none) : U i = 0 := by
    have hz : layerAlgorithm.perimPointed u i = 0 := by
      change ((layerAlgorithm.distSeq u.map pick i).2.map List.length).getD 0 / 2 = 0
      rw [hi]
      simp
    simp [U, stoppedMeshValues, P, hz]
  funext t
  by_cases ht : t < date
  · rw [ite_eq_left ht]
    exact retainedLabelPathAt_root_before_pointed_activation hl T (Nat.le_of_succ_le hjn)
      hd hroot hkeep hdrop ht
  · rw [ite_eq_right ht]
    change 0 = sampledPath rate (layerWatchHeight u.map pick) U t
    rw [sampledPath_layerWatchHeight (finite_hasFiniteApproximants u.map) pick
      (fun _ _ => List.mem_of_find?_eq_some) U hU]
    have hpos : 0 < rate := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hl) _)
    have hfloor : r ≤ ⌊rate * t⌋₊ :=
      (Nat.le_floor_iff zero_le).mpr (by rw [mul_comm]; exact (div_le_iff₀ hpos).mp (le_of_not_gt ht))
    have hcount : Monotone T.peels := monotone_nat_of_le_succ (fun i => by
      rw [FrontierMark.peels]
      exact Nat.le_add_right ..)
    have hi : T.peels (j+1) ≤ layerWatchStart u.map pick ⌊rate * t⌋₊ := by
      have H := layerWatchStart_pointed_eq_of_firstSettled hn T
      exact ((hcount hjn).trans_eq H.symm).trans (layerWatchStart_monotone u.map pick hfloor)
    change 0 = U (layerWatchStart u.map pick ⌊rate * t⌋₊)
    unfold U stoppedMeshValues
    rw [ite_eq_right]
    intro H
    have hl' : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
    rcases hstop with hs | ⟨hstep,hbad⟩
    · exact (H.1 _ hi).not_ge ((div_le_div_iff_of_pos_right hl').mpr (by exact_mod_cast hs))
    · have hstep' : T.peels (j+1) = T.peels j + 1 := by
        apply le_antisymm _ (Nat.succ_le_of_lt hstep)
        rw [FrontierMark.peels]
        split <;> omega
      have hh := H.2 _ (hstep.trans_le hi)
      change (layerAlgorithm.perimPointed u (T.peels j) : ℝ) / l -
        (layerAlgorithm.perimPointed u (T.peels j + 1) : ℝ) / l ≤ ((cutoff : ℝ)+1) / l at hh
      rw [← hstep', ← sub_div, div_le_div_iff_of_pos_right hl', sub_le_iff_le_add] at hh
      have H' : (layerAlgorithm.perimPointed u (T.peels (j+1)) : ℝ) + cutoff + 1 <
          layerAlgorithm.perimPointed u (T.peels j) := by exact_mod_cast hbad
      linarith

end GrowthFragmentationMartingales.T68W
