/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.MarkedTraceDensity
public import GrowthFragmentationMartingales.Proofs.T68.StoppedHistory

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 GrowthFragmentationMartingales.P66 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68

/-- Finite approximants identify countably many marked global histories. -/
abbrev MarkedGlobalHistory (A : EdgePeelingAlgorithm) (ℓ : ℕ) := InfiniteWatchIndex A ℓ

namespace MarkedGlobalHistory

variable {A : EdgePeelingAlgorithm} {ℓ : ℕ}

@[expose] noncomputable def map (a : MarkedGlobalHistory A ℓ) : BMap := Quotient.out a.2.1.val

instance finiteDart (a : MarkedGlobalHistory A ℓ) : Finite a.map.Dart :=
  allMapClasses_out_finite _

theorem perimeter (a : MarkedGlobalHistory A ℓ) : a.map.perimeter = 2*ℓ := by
  obtain ⟨k,hk⟩ := mem_iUnion.mp a.2.1.property
  exact (P61.mapClass_out_constraints (⟨a.2.1.val,hk⟩ : mapClasses ℓ k)).2.1

abbrev slot (a : MarkedGlobalHistory A ℓ) : Fin (A.explore a.map a.1).holes.length := a.2.2

/-- The non-dependent index of the marked slot. -/
@[expose] def slotIndex (a : MarkedGlobalHistory A ℓ) : ℕ := a.2.2.val

@[expose] noncomputable def hole (a : MarkedGlobalHistory A ℓ) : List a.map.Dart :=
  (A.explore a.map a.1).holes[a.slot]

theorem hole_mem (a : MarkedGlobalHistory A ℓ) : a.hole ∈ (A.explore a.map a.1).holes :=
  List.getElem_mem a.slot.isLt

@[expose] noncomputable def pointed (a : MarkedGlobalHistory A ℓ) : Set PMap :=
  pointedVisibleCylinder A a.1 a.slot

@[expose] noncomputable def infinite (a : MarkedGlobalHistory A ℓ) : Set BMap :=
  infiniteMarkedCylinder A a.1 a.slot

private theorem hole_nonempty (a : MarkedGlobalHistory A ℓ) : a.hole ≠ [] :=
  fun h => (Nat.ne_of_gt (hole_halfPerimeter_pos
    (frontier_of_reachable (perimeter_pos a.map) (explore_reachable A a.map a.1)) a.hole_mem))
      (by simp [h])

private theorem exists_point (a : MarkedGlobalHistory A ℓ) :
    ∃ pt : a.map.Vertex, pt ∈ fillingVertices a.hole := by
  obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil a.hole a.hole_nonempty
  exact ⟨a.map.origin d,d,rfl,Or.inl hd⟩

private noncomputable def sample (a : MarkedGlobalHistory A ℓ) : PMap :=
  ⟨a.map,a.exists_point.choose⟩

private noncomputable def trace (a : MarkedGlobalHistory A ℓ) :
    FrontierMark A a.map (fun d => a.sample.pt ∈ fillingVertices d) a.1 := by
  let : Finite a.sample.map.Dart := a.finiteDart
  exact pointedFrontierMark A a.sample a.hole_mem a.exists_point.choose_spec

/-- Perimeters along the marked ancestral branch through this history. -/
noncomputable def halfPerim (a : MarkedGlobalHistory A ℓ) (i : ℕ) : ℕ :=
  (a.trace.hole i).length / 2

theorem halfPerim_terminal (a : MarkedGlobalHistory A ℓ) :
    a.halfPerim a.1 = a.hole.length / 2 := by
  unfold halfPerim
  rw [← a.trace.unique _ le_rfl _ a.hole_mem a.exists_point.choose_spec]

theorem trace_agrees (a : MarkedGlobalHistory A ℓ) {u : BMap}
    (hu : (A.explore a.map a.1).Same (A.explore u a.1)) {mark : List u.Dart → Prop}
    (T : FrontierMark A u mark a.1) (hT : (A.explore u a.1).holes[a.slotIndex]? = some (T.hole a.1))
    (i : ℕ) (hi : i ≤ a.1) :
    a.halfPerim i = (T.hole i).length / 2 := by
  have ha : (A.explore a.map a.1).holes[a.slotIndex]? = some (a.trace.hole a.1) :=
    (List.getElem?_eq_getElem a.slot.isLt).trans
      (congrArg some (a.trace.unique _ le_rfl _ a.hole_mem a.exists_point.choose_spec))
  unfold halfPerim
  rw [marked_trace_eq_of_common_history (a := a.slot) (same_refl _) hu a.trace T ha hT i hi]

theorem cylinder_eq_of_same {a b : MarkedGlobalHistory A ℓ} (h : a.1 = b.1)
    (hj : a.slotIndex = b.slotIndex) (hs : (A.explore a.map a.1).Same (A.explore b.map b.1)) :
    a.pointed = b.pointed ∧ a.infinite = b.infinite := by
  have hhist (w : BMap) : (A.explore a.map a.1).Same (A.explore w a.1) ↔
      (A.explore b.map b.1).Same (A.explore w b.1) := by
    have H (v : BMap) (i : ℕ) := valid_of_edgeReachable (perimeter_pos v) (explore_reachable A v i)
    rw [← h] at *
    exact ⟨fun hw => same_trans (H _ _) (same_symm (H _ _) (H _ _) hs) hw,
      fun hw => same_trans (H _ _) hs hw⟩
  constructor
  · ext w
    unfold pointed pointedVisibleCylinder
    exact and_congr (hhist w.map) (by
      change (∀ c, (A.explore w.map a.1).holes[a.slotIndex]? = some c → _) ↔
        (∀ c, (A.explore w.map b.1).holes[b.slotIndex]? = some c → _)
      rw [h,hj])
  · ext w
    unfold infinite infiniteMarkedCylinder
    exact and_congr (hhist w) (by
      change (∀ c, (A.explore w a.1).holes[a.slotIndex]? = some c → _) ↔
        (∀ c, (A.explore w b.1).holes[b.slotIndex]? = some c → _)
      rw [h,hj])

theorem terminal_infinite {a : MarkedGlobalHistory A ℓ} {u : BMap}
    (hu : InfiniteWatchGood A ℓ u) (h : u ∈ a.infinite) :
    let T := infiniteFrontierMark A hu.approx hu.frontier a.1
    (A.explore u a.1).holes[a.slotIndex]? = some (T.hole a.1) := by
  unfold infinite at h
  obtain ⟨f,hf⟩ := h.1
  let d := a.hole.map (across f)
  have he : (A.explore u a.1).holes[a.slotIndex]? = some d := by
    unfold slotIndex
    rw [hf.holes,List.getElem?_map,List.getElem?_eq_getElem a.slot.isLt,Option.map_some]
    rfl
  exact he.trans (congrArg some ((infiniteFrontierMark A hu.approx hu.frontier a.1).unique
    _ le_rfl d (List.mem_of_getElem? he) (h.2 _ he)))

theorem terminal_pointed {a : MarkedGlobalHistory A ℓ} {u : PMap} [Finite u.map.Dart]
    (h : u ∈ a.pointed) :
    ∃ T : FrontierMark A u.map (fun d => u.pt ∈ fillingVertices d) a.1,
      (A.explore u.map a.1).holes[a.slotIndex]? = some (T.hole a.1) := by
  unfold pointed at h
  obtain ⟨f,hf⟩ := h.1
  let d := a.hole.map (across f)
  have he : (A.explore u.map a.1).holes[a.slotIndex]? = some d := by
    unfold slotIndex
    rw [hf.holes,List.getElem?_map,List.getElem?_eq_getElem a.slot.isLt,Option.map_some]
    rfl
  let T := pointedFrontierMark A u (List.mem_of_getElem? he) (h.2 _ he)
  exact ⟨T,he.trans (congrArg some (T.unique _ le_rfl _ (List.mem_of_getElem? he) (h.2 _ he)))⟩

/-- Realize an earlier marked slot in a finite history representative. -/
theorem exists_code {u : BMap} (hu : HasFiniteApproximants u) (hp : u.perimeter = 2*ℓ)
    {mark : List u.Dart → Prop} {n : ℕ} (T : FrontierMark A u mark n)
    {j : ℕ} (hj : j ≤ n) :
    ∃ a : MarkedGlobalHistory A ℓ, a.1 = j ∧
      (A.explore a.map a.1).Same (A.explore u a.1) ∧
      (A.explore u a.1).holes[a.slotIndex]? = some (T.hole j) ∧
      ∀ i ≤ j, a.halfPerim i = (T.hole i).length / 2 := by
  obtain ⟨x,hx⟩ := exists_perimeter_class_explore_same A u hu hp j
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem (T.mem j hj)
  let a : MarkedGlobalHistory A ℓ :=
    ⟨j,x,⟨i,(same_hole_count hx).symm ▸ hi⟩⟩
  have he' : (A.explore u j).holes[i]? = some (T.hole j) := by
    rw [List.getElem?_eq_getElem hi,he]
  refine ⟨a,rfl,hx,he',?_⟩
  let T' : FrontierMark A u mark j :=
    ⟨T.hole,fun s hs => T.frontier s (hs.trans hj),fun s hs => T.mem s (hs.trans hj),
      fun s hs => T.marked s (hs.trans hj),fun s hs => T.unique s (hs.trans hj)⟩
  exact a.trace_agrees hx T' he'

/-- Two occupied marked codes for the same map have matching perimeter
traces on their common prefix. -/
theorem prefix_agrees {a b : MarkedGlobalHistory A ℓ} {u : BMap} {mark : List u.Dart → Prop}
    (ha : (A.explore a.map a.1).Same (A.explore u a.1))
    (hb : (A.explore b.map b.1).Same (A.explore u b.1))
    (T : FrontierMark A u mark a.1) (S : FrontierMark A u mark b.1)
    (hT : (A.explore u a.1).holes[a.slotIndex]? = some (T.hole a.1))
    (hS : (A.explore u b.1).holes[b.slotIndex]? = some (S.hole b.1)) {i : ℕ}
    (hi : i ≤ a.1) (hi' : i ≤ b.1) :
    a.halfPerim i = b.halfPerim i := by
  rw [a.trace_agrees ha T hT i hi,b.trace_agrees hb S hS i hi',
    S.unique i hi' _ (T.mem i hi) (T.marked i hi)]

theorem same_of_shared_code {a b : MarkedGlobalHistory A ℓ} {u : BMap} {mark : List u.Dart → Prop}
    (ha : (A.explore a.map a.1).Same (A.explore u a.1))
    (hb : (A.explore b.map b.1).Same (A.explore u b.1))
    (T : FrontierMark A u mark a.1) (S : FrontierMark A u mark b.1)
    (hT : (A.explore u a.1).holes[a.slotIndex]? = some (T.hole a.1))
    (hS : (A.explore u b.1).holes[b.slotIndex]? = some (S.hole b.1)) (h : a.1 = b.1) :
    a.pointed = b.pointed ∧ a.infinite = b.infinite := by
  have hv (w : BMap) (i : ℕ) := valid_of_edgeReachable (perimeter_pos w) (explore_reachable A w i)
  have he := S.unique a.1 h.le _ (T.mem _ le_rfl) (T.marked _ le_rfl)
  have hj : a.slotIndex = b.slotIndex := by
    rw [he,h] at hT
    exact slot_unique_of_frontier (S.frontier _ le_rfl) hT hS
  have hs : (A.explore a.map a.1).Same (A.explore b.map b.1) := by
    rw [← h] at hb ⊢
    exact same_trans (hv _ _) ha (same_symm (hv _ _) (hv _ _) hb)
  exact cylinder_eq_of_same h hj hs

end MarkedGlobalHistory
end GrowthFragmentationMartingales.T68
