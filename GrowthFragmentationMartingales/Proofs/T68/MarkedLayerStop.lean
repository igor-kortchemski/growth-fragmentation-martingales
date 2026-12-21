/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.MarkedWatch
public import GrowthFragmentationMartingales.Proofs.T68.LayerWatchMesh
public import GrowthFragmentationMartingales.Proofs.T68.MarkedStoppedHistory

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68

/-- The first exploration state where the marked cycle is uniform at height
`r`. Before the stop its marked ancestor has a side below height `r`. -/
@[expose] def MarkedLayerStop {m : BMap} (mark : List m.Dart → Prop) (r n j : ℕ) : Prop :=
  ∃ T : P66.FrontierMark layerAlgorithm m mark n,
    (layerAlgorithm.explore m n).holes[j]? = some (T.hole n) ∧
    (∀ a ∈ T.hole n, exploredHeight (layerAlgorithm.explore m n) (m.edge a) = r) ∧
    ∀ s < n, ∃ a ∈ T.hole s, exploredHeight (layerAlgorithm.explore m s) (m.edge a) < (r : WithTop ℕ)

private theorem markedLayerStop_transfer {u v : BMap} {mu : List u.Dart → Prop}
    {mv : List v.Dart → Prop} {r n j : ℕ} (hu : HasFiniteApproximants u)
    (h : (layerAlgorithm.explore u n).Same (layerAlgorithm.explore v n))
    (V : P66.FrontierMark layerAlgorithm v mv n)
    (hV : (layerAlgorithm.explore v n).holes[j]? = some (V.hole n))
    (hU : MarkedLayerStop mu r n j) :
    MarkedLayerStop mv r n j := by
  let A := layerAlgorithm
  obtain ⟨U, hU, hheight, hbefore⟩ := hU
  obtain ⟨m, hm, f, hf⟩ := exists_finite_explore_same A u hu n
  let : Finite m.Dart := hm
  have hv (w : BMap) (s : ℕ) :=
    valid_of_edgeReachable (perimeter_pos w) (explore_reachable A w s)
  obtain ⟨f', hf'⟩ := same_trans (hv m n) (show (A.explore m n).Same (A.explore u n) from ⟨f,hf⟩) h
  obtain ⟨g,H,hg⟩ := P66.exists_peelHistoryMap_of_common_reference A hf hf'
  have he : (U.hole n).map g = V.hole n := by
    have Hn := H.holes n le_rfl
    change (A.explore u n).holes[j]? = some (U.hole n) at hU
    change (A.explore v n).holes[j]? = some (V.hole n) at hV
    rw [Hn, List.getElem?_map, hU, Option.map_some] at hV
    exact Option.some.inj hV
  have hmap (s : ℕ) (hs : s ≤ n) := U.map_of_terminal H V he s hs
  have hcompare (s : ℕ) (hs : s ≤ n) (a : u.Dart) (ha : a ∈ U.hole s) :
      exploredHeight (layerAlgorithm.explore u s) (u.edge a) =
        exploredHeight (layerAlgorithm.explore v s) (v.edge (g a)) := by
    have hsU := finite_history_prefix_iso A hs hf
    have hsV := finite_history_prefix_iso A hs hf'
    obtain ⟨c,hc,hcU⟩ := List.mem_map.mp (hsU.holes ▸ U.mem s hs)
    obtain ⟨b,hb,hba⟩ := List.mem_map.mp (hcU.symm ▸ ha)
    have hga : g a = across f' b := by
      have hh := hg s hs c hc
      rw [List.map_map] at hh
      obtain ⟨i,hi,he⟩ := List.getElem_of_mem hb
      have hh' := congrArg (fun l : List v.Dart => l[i]?) hh
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, he, Option.map_some,
        Option.some.injEq, Function.comp_apply] at hh'
      exact hba ▸ hh'
    have hside := (hv m s).right_side c hc b hb
    calc
      _ = exploredHeight (A.explore m s) (m.edge b) := by
        rw [← hba]
        exact exploredHeight_across hsU (hv m s) hside
      _ = _ := by
        rw [hga]
        exact (exploredHeight_across hsV (hv m s) hside).symm
  refine ⟨V,hV,fun b hb => ?_,fun s hs => ?_⟩
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (he.symm ▸ hb)
    exact (hcompare n le_rfl a ha).symm.trans (hheight a ha)
  · obtain ⟨a,ha,hl⟩ := hbefore s hs
    exact ⟨g a, hmap s hs.le ▸ List.mem_map_of_mem ha, (hcompare s hs.le a ha) ▸ hl⟩

/-- A terminal marked slot and its history determine the first uniform
marked-layer stop. The size of that slot may be tested in the same history. -/
theorem isMarkedHistoryStop_markedLayerAbove {Ω : Type*} (map : Ω → BMap)
    (mark : (w : Ω) → List (map w).Dart → Prop) (slot : Ω → ℕ → ℕ → Prop)
    (htrace : ∀ w n j, slot w n j → HasFiniteApproximants (map w) ∧
      ∃ T : P66.FrontierMark layerAlgorithm (map w) (mark w) n,
        (layerAlgorithm.explore (map w) n).holes[j]? = some (T.hole n))
    (r K : ℕ) :
    IsMarkedHistoryStop layerAlgorithm map slot
      (fun w n j => MarkedLayerStop (mark w) r n j ∧ K ≤ slotHalfPerim layerAlgorithm (map w) n j) := by
  have hslot {w : Ω} {n j : ℕ} (h : slot w n j) : j < (layerAlgorithm.explore (map w) n).holes.length := by
    obtain ⟨_, T, hget⟩ := htrace w n j h
    exact (List.getElem?_eq_some_iff.mp hget).1
  refine ⟨?_,?_,hslot⟩
  · intro w v n j h hw hv
    have valid (u : BMap) := valid_of_edgeReachable (perimeter_pos u)
      (explore_reachable layerAlgorithm u n)
    have H := slotHalfPerim_eq_of_same h ⟨j,hslot hw⟩
    have H' := slotHalfPerim_eq_of_same (show (layerAlgorithm.explore (map w) n).Same
      (layerAlgorithm.explore (map w) n) from same_refl _) ⟨j,hslot hw⟩
    have hk : slotHalfPerim layerAlgorithm (map v) n j = slotHalfPerim layerAlgorithm (map w) n j :=
      H.trans H'.symm
    rw [hk]
    apply and_congr_left'
    obtain ⟨hwu,T,hT⟩ := htrace w n j hw
    obtain ⟨hvu,U,hU⟩ := htrace v n j hv
    exact ⟨markedLayerStop_transfer hwu h U hU,
      markedLayerStop_transfer hvu (same_symm (valid _) (valid _) h) T hT⟩
  · intro w n j n' j' _ ⟨⟨T,ht,hu,hbefore⟩,_⟩ _ ⟨⟨U,hs,hv,hbefore'⟩,_⟩
    have agree (s : ℕ) (hs : s ≤ n) (hs' : s ≤ n') : T.hole s = U.hole s :=
      U.unique s hs' _ (T.mem s hs) (T.marked s hs)
    have hle : n ≤ n' := by
      by_contra! h
      obtain ⟨a,ha,hl⟩ := hbefore n' h
      have H := hv a (agree n' h.le le_rfl ▸ ha)
      exact (lt_irrefl _) (H ▸ hl)
    have hge : n' ≤ n := by
      by_contra! h
      obtain ⟨a,ha,hl⟩ := hbefore' n h
      have H := hu a ((agree n le_rfl h.le).symm ▸ ha)
      exact (lt_irrefl _) (H ▸ hl)
    have hEq := le_antisymm hle hge
    subst n'
    have hEq := agree n le_rfl le_rfl
    rw [← hEq] at hs
    exact ⟨rfl,slot_unique_of_frontier (T.frontier n le_rfl) ht hs⟩

/-- Support on which the layer exploration has a unique infinite branch. -/
@[expose] def InfiniteLayerSupport (u : BMap) : Prop :=
  HasFiniteApproximants u ∧ ∀ n, ∃ d ∈ (layerAlgorithm.explore u n).holes,
    (u.inside d).Infinite ∧
      ∀ b ∈ (layerAlgorithm.explore u n).holes, b ≠ d → (u.inside b).Finite

theorem ae_infiniteLayerSupport {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ) :
    ∀ᵐ u ∂μ, InfiniteLayerSupport u :=
  (ae_hasFiniteApproximants hμ).and (P66.ae_infinite_hole_and_finite_sides hq layerAlgorithm hℓ hμ)

theorem isMarkedHistoryStop_infiniteLayerAbove (r K : ℕ) :
    IsMarkedHistoryStop layerAlgorithm id
      (fun u n j => InfiniteLayerSupport u ∧ infiniteSlot layerAlgorithm u n j)
      (fun u n j => MarkedLayerStop (fun d => (u.inside d).Infinite) r n j ∧
        K ≤ slotHalfPerim layerAlgorithm u n j) := by
  apply isMarkedHistoryStop_markedLayerAbove
  intro u n j h
  obtain ⟨happ, huniq⟩ := h.1
  let T := P66.infiniteFrontierMark layerAlgorithm happ huniq n
  let d := (layerAlgorithm.explore u n).holes[j]'h.2.1
  have hd : (layerAlgorithm.explore u n).holes[j]? = some d := List.getElem?_eq_getElem h.2.1
  have he := T.unique n le_rfl d (List.mem_of_getElem? hd) (h.2.2 d hd)
  exact ⟨happ,T,hd.trans (congrArg some he)⟩

theorem isMarkedHistoryStop_pointedLayerAbove (r K : ℕ) :
    IsMarkedHistoryStop layerAlgorithm PMap.map
      (fun u n j => Finite u.map.Dart ∧ pointedSlot layerAlgorithm u n j)
      (fun u n j => MarkedLayerStop (fun d => u.pt ∈ fillingVertices d) r n j ∧
        K ≤ slotHalfPerim layerAlgorithm u.map n j) := by
  apply isMarkedHistoryStop_markedLayerAbove
  intro u n j h
  let : Finite u.map.Dart := h.1
  let d := (layerAlgorithm.explore u.map n).holes[j]'h.2.1
  have hd : (layerAlgorithm.explore u.map n).holes[j]? = some d := List.getElem?_eq_getElem h.2.1
  have hmem := List.mem_of_getElem? hd
  have hm := (h.2.2 d hd).1
  let T := P66.pointedFrontierMark layerAlgorithm u hmem hm
  have he := T.unique n le_rfl d hmem hm
  exact ⟨finite_hasFiniteApproximants u.map,T,hd.trans (congrArg some he)⟩

/-- Each live mesh boundary with its terminal branch trace is the
first uniform marked-layer stop. -/
theorem markedLayerStop_of_layerWatchStart {m : BMap} (hm : HasFiniteApproximants m)
    {mark : List m.Dart → Prop} {r n j : ℕ}
    (T : P66.FrontierMark layerAlgorithm m mark n)
    (hget : (layerAlgorithm.explore m n).holes[j]? = some (T.hole n))
    (hwatch : let pick := fun l : List (List m.Dart) => l.find? (fun b => decide (mark b))
      layerAlgorithm.distSeq m pick (layerWatchStart m pick r) = (n, some (T.hole n))) :
    MarkedLayerStop mark r n j := by
  let pick := fun l : List (List m.Dart) => l.find? (fun b => decide (mark b))
  let k := layerWatchStart m pick r
  change layerAlgorithm.distSeq m pick k = (n, some (T.hole n)) at hwatch
  have H := layerWatchStart_spec hm pick (fun _ _ => List.mem_of_find?_eq_some) r
  have hheight (s : ℕ) (hs : s ≤ n) (a : m.Dart) (ha : a ∈ T.hole s) :
      exploredHeight (layerAlgorithm.explore m s) (m.edge a) = (boundarySideHeight m a : WithTop ℕ) :=
    exploredHeight_eq (layerAlgorithm_exploredPath_of_approximants m hm s _
      ((T.frontier s hs).valid.right_side _ (T.mem s hs) _ ha))
  refine ⟨T,hget,fun a ha => ?_,fun s hs => ?_⟩
  · rw [hheight n le_rfl a ha]
    exact congrArg (fun z : ℕ => (z : WithTop ℕ)) (H.1 _ (congrArg Prod.snd hwatch) a ha)
  · have hlt : T.peels s < k := by
      by_contra! h
      obtain ⟨t, hts, ht⟩ := T.peels_attains h
      obtain ⟨v,hvt,hv,_⟩ := T.distSeq_at (hts.trans hs.le)
      change layerAlgorithm.distSeq m pick (T.peels t) = (v, some (T.hole t)) at hv
      rw [ht, hwatch] at hv
      have he := (Prod.mk.inj hv).1
      omega
    obtain ⟨v,b,a,hb,ha,hla⟩ := H.2 _ hlt
    obtain ⟨w,_,hw,_⟩ := T.distSeq_at hs.le
    change layerAlgorithm.distSeq m pick (T.peels s) = (w, some (T.hole s)) at hw
    have he := Option.some.inj (Prod.mk.inj (hb.symm.trans hw)).2
    have ha' := he ▸ ha
    exact ⟨a,ha', (hheight s hs.le a ha').symm ▸ WithTop.coe_lt_coe.mpr hla⟩

end GrowthFragmentationMartingales.T68
