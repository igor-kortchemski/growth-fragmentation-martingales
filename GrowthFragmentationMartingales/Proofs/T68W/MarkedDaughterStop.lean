/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.MarkedLayerStop
public import GrowthFragmentationMartingales.Proofs.T68W.DaughterHeight

public section

open MeasureTheory Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

open T68

/-- A marked branch starts in the specified birth slot and first clears
the birth height at the terminal slot. -/
@[expose] def MarkedDaughterStop {m : BMap} (mark : List m.Dart → Prop)
    (birth slot r n j : ℕ) : Prop :=
  birth ≤ n ∧ ∃ T : P66.FrontierMark layerAlgorithm m mark n,
    (layerAlgorithm.explore m birth).holes[slot]? = some (T.hole birth) ∧
    (layerAlgorithm.explore m n).holes[j]? = some (T.hole n) ∧
    (∀ a ∈ T.hole n, (r : WithTop ℕ) < exploredHeight (layerAlgorithm.explore m n) (m.edge a)) ∧
    ∀ s, birth ≤ s → s < n → ∃ a ∈ T.hole s,
      exploredHeight (layerAlgorithm.explore m s) (m.edge a) ≤ (r : WithTop ℕ)

theorem markedDaughterStop_transfer {u v : BMap} {mu : List u.Dart → Prop}
    {mv : List v.Dart → Prop} {birth slot r n j : ℕ} (hu : HasFiniteApproximants u)
    (h : (layerAlgorithm.explore u n).Same (layerAlgorithm.explore v n))
    (V : P66.FrontierMark layerAlgorithm v mv n)
    (hV : (layerAlgorithm.explore v n).holes[j]? = some (V.hole n))
    (hU : MarkedDaughterStop mu birth slot r n j) :
    MarkedDaughterStop mv birth slot r n j := by
  let A := layerAlgorithm
  obtain ⟨hb,T,hbirth,hT,hheight,hbefore⟩ := hU
  obtain ⟨m,hm,f,hf⟩ := exists_finite_explore_same A u hu n
  let : Finite m.Dart := hm
  have valid (s : ℕ) := valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m s)
  obtain ⟨f',hf'⟩ := same_trans (valid n) (show (A.explore m n).Same (A.explore u n) from ⟨f,hf⟩) h
  obtain ⟨g,H,hg⟩ := P66.exists_peelHistoryMap_of_common_reference A hf hf'
  have he : (T.hole n).map g = V.hole n := by
    rw [H.holes n le_rfl, List.getElem?_map, hT, Option.map_some] at hV
    exact Option.some.inj hV
  have hmap (s : ℕ) (hs : s ≤ n) := T.map_of_terminal H V he s hs
  have hcompare (s : ℕ) (hs : s ≤ n) (a : u.Dart) (ha : a ∈ T.hole s) :
      exploredHeight (layerAlgorithm.explore u s) (u.edge a) =
        exploredHeight (layerAlgorithm.explore v s) (v.edge (g a)) := by
    have hsU := finite_history_prefix_iso A hs hf
    have hsV := finite_history_prefix_iso A hs hf'
    obtain ⟨c,hc,hcU⟩ := List.mem_map.mp (hsU.holes ▸ T.mem s hs)
    obtain ⟨b,hb,hba⟩ := List.mem_map.mp (hcU.symm ▸ ha)
    have hga : g a = across f' b := by
      have hh := hg s hs c hc
      rw [List.map_map] at hh
      obtain ⟨i,hi,he⟩ := List.getElem_of_mem hb
      have hh' := congrArg (fun l : List v.Dart => l[i]?) hh
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, he, Option.map_some,
        Option.some.injEq, Function.comp_apply] at hh'
      exact hba ▸ hh'
    have hside := (valid s).right_side c hc b hb
    calc
      _ = exploredHeight (A.explore m s) (m.edge b) := by
        rw [← hba]
        exact exploredHeight_across hsU (valid s) hside
      _ = _ := by
        rw [hga]
        exact (exploredHeight_across hsV (valid s) hside).symm
  refine ⟨hb,V,?_,hV,fun b hb => ?_,fun s hbs hs => ?_⟩
  · rw [H.holes birth hb, List.getElem?_map, hbirth, Option.map_some, hmap birth hb]
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (he.symm ▸ hb)
    exact (hheight a ha).trans_eq (hcompare n le_rfl a ha)
  · obtain ⟨a,ha,hl⟩ := hbefore s hbs hs
    exact ⟨g a, hmap s hs.le ▸ List.mem_map_of_mem ha, (hcompare s hs.le a ha) ▸ hl⟩

theorem isMarkedHistoryStop_markedDaughter {Ω : Type*} (map : Ω → BMap)
    (mark : (w : Ω) → List (map w).Dart → Prop) (terminal : Ω → ℕ → ℕ → Prop)
    (htrace : ∀ w n j, terminal w n j → HasFiniteApproximants (map w) ∧
      ∃ T : P66.FrontierMark layerAlgorithm (map w) (mark w) n,
        (layerAlgorithm.explore (map w) n).holes[j]? = some (T.hole n))
    (birth slot r : ℕ) :
    IsMarkedHistoryStop layerAlgorithm map terminal
      (fun w n j => MarkedDaughterStop (mark w) birth slot r n j) := by
  refine ⟨?_,?_,?_⟩
  · intro w v n j h hw hv
    have valid (u : BMap) := valid_of_edgeReachable (perimeter_pos u)
      (explore_reachable layerAlgorithm u n)
    obtain ⟨hwu,T,hT⟩ := htrace w n j hw
    obtain ⟨hvu,U,hU⟩ := htrace v n j hv
    exact ⟨markedDaughterStop_transfer hwu h U hU,
      markedDaughterStop_transfer hvu (same_symm (valid _) (valid _) h) T hT⟩
  · intro w n j n' j' _ ⟨hb,T,_,ht,hu,hbefore⟩ _ ⟨hb',U,_,hs,hv,hbefore'⟩
    have agree (s : ℕ) (hs : s ≤ n) (hs' : s ≤ n') : T.hole s = U.hole s :=
      U.unique s hs' _ (T.mem s hs) (T.marked s hs)
    have hle : n ≤ n' := by
      by_contra! h
      obtain ⟨a,ha,hl⟩ := hbefore n' hb' h
      exact (not_lt_of_ge hl) (hv a (agree n' h.le le_rfl ▸ ha))
    have hge : n' ≤ n := by
      by_contra! h
      obtain ⟨a,ha,hl⟩ := hbefore' n hb h
      exact (not_lt_of_ge hl) (hu a ((agree n le_rfl h.le).symm ▸ ha))
    have hEq := le_antisymm hle hge
    subst n'
    rw [← agree n le_rfl le_rfl] at hs
    exact ⟨rfl,slot_unique_of_frontier (T.frontier n le_rfl) ht hs⟩
  · intro w n j h
    obtain ⟨_,T,hT⟩ := htrace w n j h
    exact (List.getElem?_eq_some_iff.mp hT).1

theorem isMarkedHistoryStop_infiniteDaughter (birth slot r : ℕ) :
    IsMarkedHistoryStop layerAlgorithm id
      (fun u n j => InfiniteLayerSupport u ∧ infiniteSlot layerAlgorithm u n j)
      (fun u n j => MarkedDaughterStop (fun d => (u.inside d).Infinite) birth slot r n j) := by
  apply isMarkedHistoryStop_markedDaughter
  intro u n j h
  obtain ⟨happ,huniq⟩ := h.1
  let T := P66.infiniteFrontierMark layerAlgorithm happ huniq n
  let d := (layerAlgorithm.explore u n).holes[j]'h.2.1
  have hd : (layerAlgorithm.explore u n).holes[j]? = some d := List.getElem?_eq_getElem h.2.1
  have he := T.unique n le_rfl d (List.mem_of_getElem? hd) (h.2.2 d hd)
  exact ⟨happ,T,hd.trans (congrArg some he)⟩

theorem isMarkedHistoryStop_pointedDaughter (birth slot r : ℕ) :
    IsMarkedHistoryStop layerAlgorithm PMap.map
      (fun u n j => Finite u.map.Dart ∧ pointedSlot layerAlgorithm u n j)
      (fun u n j => MarkedDaughterStop (fun d => u.pt ∈ fillingVertices d) birth slot r n j) := by
  apply isMarkedHistoryStop_markedDaughter
  intro u n j h
  let : Finite u.map.Dart := h.1
  let d := (layerAlgorithm.explore u.map n).holes[j]'h.2.1
  have hd : (layerAlgorithm.explore u.map n).holes[j]? = some d := List.getElem?_eq_getElem h.2.1
  have hmem := List.mem_of_getElem? hd
  have hm := (h.2.2 d hd).1
  let T := P66.pointedFrontierMark layerAlgorithm u hmem hm
  have he := T.unique n le_rfl d hmem hm
  exact ⟨finite_hasFiniteApproximants u.map,T,hd.trans (congrArg some he)⟩

theorem markedDaughterStop_height {m : BMap} (hm : HasFiniteApproximants m)
    {mark : List m.Dart → Prop} {t slot n j : ℕ} {d : m.Dart}
    (hd : layerAlgorithm.next m (layerAlgorithm.explore m t) = some d)
    (hs : MarkedDaughterStop mark (t+1) slot (boundarySideHeight m d) n j)
    {b : List m.Dart} (hb : (layerAlgorithm.explore m n).holes[j]? = some b) :
    ∀ a ∈ b, boundarySideHeight m a = boundarySideHeight m d + 1 := by
  obtain ⟨hle,T,_,hj,hstop,hprev⟩ := hs
  have he := Option.some.inj (hj.symm.trans hb)
  subst b
  let k := n - (t+1)
  have hn : t+1+k = n := by omega
  have hc : T.hole n ∈ (layerAlgorithm.explore m (t+1+k)).holes :=
    hn.symm ▸ T.mem n le_rfl
  refine daughter_height_of_partial_stop hm hd hc (hn.symm ▸ hstop) ?_
  intro i hi
  have hit : t+1+i < n := by omega
  obtain ⟨a,ha,hl⟩ := hprev (t+1+i) (by omega) hit
  exact ⟨T.hole (t+1+i),T.mem _ hit.le,a,ha,hl⟩

/-- The infinite restart law on a marked daughter stop. A completion
with the specified stop identifies the terminal history cylinder. -/
theorem measure_infinite_markedDaughter_restart
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (U : ℕ → Measure BMap) (hU : ∀ k ≥ 1, IsInfiniteBoltzmann q k (U k))
    {ℓ birth slot r n : ℕ} (hℓ : 1 ≤ ℓ)
    {m : BMap} [Finite m.Dart] (hp : m.perimeter = 2*ℓ)
    (j : Fin (layerAlgorithm.explore m n).holes.length)
    {v : BMap} (hv : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore v n))
    (hmark : InfiniteLayerSupport v ∧ infiniteSlot layerAlgorithm v n j.val)
    (hstop : MarkedDaughterStop (fun d => (v.inside d).Infinite) birth slot r n j.val)
    {B : Set BMap} (hB : MeasurableSet B) :
    let E (S : Set BMap) := {u | u ∈ IndexedFillingEvent (m := m) layerAlgorithm n j
      (fun i => if i = j.val then S else univ) ∧
        MarkedDaughterStop (fun d => (u.inside d).Infinite) birth slot r n j.val}
    U ℓ (E B) = U ℓ (E univ) * U ((layerAlgorithm.explore m n).holes[j].length / 2) B := by
  dsimp only
  let A := layerAlgorithm
  let F (S : Set BMap) := IndexedFillingEvent (m := m) A n j (fun i => if i = j.val then S else univ)
  have he (S : Set BMap) :
      U ℓ {u | u ∈ F S ∧ MarkedDaughterStop (fun d => (u.inside d).Infinite) birth slot r n j.val} =
        U ℓ (F S) := by
    apply measure_congr
    filter_upwards [ae_infiniteLayerSupport hq hℓ (hU ℓ hℓ)] with u hu
    apply propext
    refine ⟨And.left,fun h => ⟨h,?_⟩⟩
    have huSlot : InfiniteLayerSupport u ∧ infiniteSlot A u n j.val :=
      ⟨hu,(same_hole_count h.1) ▸ j.isLt,h.2.1⟩
    have V (w : BMap) := valid_of_edgeReachable (perimeter_pos w) (explore_reachable A w n)
    have hh := same_trans (V v) (same_symm (V m) (V v) hv) h.1
    exact ((isMarkedHistoryStop_infiniteDaughter birth slot r).invariant hh hmark huSlot).mp hstop
  rw [he B, he univ]
  exact measure_infinite_restart hq A hp n j U hU hB

/-- The pointed restart law on the actual marked daughter's first
stopped layer. -/
theorem measure_pointed_markedDaughter_restart
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ birth slot r n : ℕ} {m : BMap} [Finite m.Dart] (hp : m.perimeter = 2*ℓ)
    (j : Fin (layerAlgorithm.explore m n).holes.length)
    {v : PMap} (hv : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore v.map n))
    (hmark : Finite v.map.Dart ∧ pointedSlot layerAlgorithm v n j.val)
    (hstop : MarkedDaughterStop (fun d => v.pt ∈ fillingVertices d) birth slot r n j.val)
    {B : Set PMap} (hB : PMap.IsIsoInvariant B) :
    let E (S : Set PMap) := {u | (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u.map n) ∧
      PointedInHole layerAlgorithm n j.val S u ∧
        MarkedDaughterStop (fun d => u.pt ∈ fillingVertices d) birth slot r n j.val}
    pointedBoltzmannLaw q ℓ (E B) =
      pointedBoltzmannLaw q ℓ (E univ) *
        pointedBoltzmannLaw q ((layerAlgorithm.explore m n).holes[j].length / 2) B := by
  dsimp only
  let A := layerAlgorithm
  let F (S : Set PMap) := {u | (A.explore m n).Same (A.explore u.map n) ∧
    PointedInHole A n j.val S u}
  have he (S : Set PMap) :
      pointedBoltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u.map n) ∧
          PointedInHole A n j.val S u ∧
          MarkedDaughterStop (fun d => u.pt ∈ fillingVertices d) birth slot r n j.val} =
        pointedBoltzmannLaw q ℓ (F S) := by
    apply measure_congr
    filter_upwards [ae_pointedBoltzmann_finiteDart q ℓ] with u hu
    apply propext
    refine ⟨fun ⟨h,hB,_⟩ => ⟨h,hB⟩,fun ⟨h,hB⟩ => ⟨h,hB,?_⟩⟩
    have ht : PointedInHole A n j.val univ u := by
      intro d hd
      obtain ⟨hm,w,_,hw⟩ := hB d hd
      exact ⟨hm,w,mem_univ _,hw⟩
    have huSlot : Finite u.map.Dart ∧ pointedSlot A u n j.val :=
      ⟨hu,(same_hole_count h) ▸ j.isLt,ht⟩
    have V (w : BMap) := valid_of_edgeReachable (perimeter_pos w) (explore_reachable A w n)
    have hh := same_trans (V v.map) (same_symm (V m) (V v.map) hv) h
    exact ((isMarkedHistoryStop_pointedDaughter birth slot r).invariant hh hmark huSlot).mp hstop
  rw [he B, he univ]
  exact measure_pointed_restart hq A hp n j hB

/-- Infinite filling tests at the first stopped layer of the marked
daughter satisfy the uniform bound at the terminal perimeter. -/
theorem measure_infinite_markedDaughter_cut_le
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (U : ℕ → Measure BMap) (hU : ∀ k ≥ 1, IsInfiniteBoltzmann q k (U k))
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (birth slot r : ℕ)
    (B : ℕ → Set BMap) (hB : ∀ k, MeasurableSet (B k)) {ρ : ℝ≥0∞}
    (hbound : ∀ k ≥ 1, U k (B k) ≤ ρ) :
    U ℓ {u | ∃ n j, (InfiniteLayerSupport u ∧ infiniteSlot layerAlgorithm u n j) ∧
      MarkedDaughterStop (fun d => (u.inside d).Infinite) birth slot r n j ∧
      ∀ d, (layerAlgorithm.explore u n).holes[j]? = some d →
        ∃ v ∈ B (slotHalfPerim layerAlgorithm u n j), IsFilling d v.toRootedMap} ≤
      U ℓ {u | ∃ n j, (InfiniteLayerSupport u ∧ infiniteSlot layerAlgorithm u n j) ∧
        MarkedDaughterStop (fun d => (u.inside d).Infinite) birth slot r n j} * ρ :=
  measure_infinite_stopped_cut_le hq U hU layerAlgorithm _ InfiniteLayerSupport
    (isMarkedHistoryStop_infiniteDaughter birth slot r) hℓ
    (ae_infiniteLayerSupport hq hℓ (hU ℓ hℓ)) B hB hbound

/-- Pointed filling tests at the first stopped layer of the marked
daughter satisfy the uniform bound at the terminal perimeter. -/
theorem measure_pointed_markedDaughter_cut_le
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (ℓ birth slot r : ℕ)
    (B : ℕ → Set PMap) (hB : ∀ k, PMap.IsIsoInvariant (B k)) {ρ : ℝ≥0∞}
    (hbound : ∀ k ≥ 1, pointedBoltzmannLaw q k (B k) ≤ ρ) :
    pointedBoltzmannLaw q ℓ {u | ∃ n j, (Finite u.map.Dart ∧ pointedSlot layerAlgorithm u n j) ∧
      MarkedDaughterStop (fun d => u.pt ∈ fillingVertices d) birth slot r n j ∧
      PointedInHole layerAlgorithm n j (B (slotHalfPerim layerAlgorithm u.map n j)) u} ≤
      pointedBoltzmannLaw q ℓ {u | ∃ n j, (Finite u.map.Dart ∧ pointedSlot layerAlgorithm u n j) ∧
        MarkedDaughterStop (fun d => u.pt ∈ fillingVertices d) birth slot r n j} * ρ :=
  measure_pointed_stopped_cut_le hq layerAlgorithm _ (fun u => Finite u.map.Dart)
    (isMarkedHistoryStop_pointedDaughter birth slot r) ℓ
    (ae_pointedBoltzmann_finiteDart q ℓ) B hB hbound

end GrowthFragmentationMartingales.T68W
