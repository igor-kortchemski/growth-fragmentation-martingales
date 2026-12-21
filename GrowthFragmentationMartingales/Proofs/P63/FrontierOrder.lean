/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.FrontierLinks
public import GrowthFragmentationMartingales.Proofs.P63.ReplayBase
public import Mathlib.Data.List.Cycle

@[expose] public section

open Function Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.P63

variable {m : BMap} {e : WithHoles m.toRootedMap}

private theorem chain_iff_ends {α : Type*} {R : α → α → Prop} {l : List α}
    (hn : l ≠ []) :
    Cycle.Chain R l ↔ l.IsChain R ∧ R (l.getLast hn) (l.head hn) := by
  rw [Cycle.chain_ne_nil _ hn, List.isChain_cons]
  simp [List.head?_eq_some_head hn, and_comm]

private theorem chain_between {α : Type*} {R : α → α → Prop} {l : List α}
    {a b : α} (hl : (a :: (l ++ [b])).IsChain R) (hn : l ≠ []) :
    l.IsChain R ∧ R a (l.head hn) ∧ R (l.getLast hn) b := by
  have hh := List.isChain_append.mp hl.tail
  have hleft := hl.rel_head? (y := l.head hn) (by
    simp [List.head?_append_of_ne_nil l hn, List.head?_eq_some_head hn])
  exact ⟨hh.1, hleft, hl.tail.rel_getLast_head_of_append hn (by simp)⟩

private theorem close_arc {α : Type*} {R S : α → α → Prop} {l : List α}
    {a b : α} (hl : (a :: (l ++ [b])).IsChain R) (hkeep : ∀ x y, R x y → S x y)
    (hsplice : ∀ x y, R a y → R x b → S x y) : Cycle.Chain S l := by
  by_cases hn : l = []
  · subst l
    exact Cycle.Chain.nil S
  · obtain ⟨h₁, h₂, h₃⟩ := chain_between hl hn
    exact (chain_iff_ends hn).mpr ⟨h₁.imp hkeep, hsplice _ _ h₂ h₃⟩

private theorem rotate_frontier_chain {R : m.Dart → m.Dart → Prop}
    {c : List m.Dart} {d : m.Dart} (hd : d ∈ c) (hc : Cycle.Chain R c) :
    Cycle.Chain R (d :: after d c) := by
  rw [cons_after hd]
  have hh : (c : Cycle m.Dart) = (c.rotate (c.idxOf d) : Cycle m.Dart) :=
    Cycle.coe_eq_coe.mpr ⟨_, rfl⟩
  rwa [← hh]

private theorem splice_opposite [Finite m.Dart] (h : Frontier e) {d a b : m.Dart}
    (hd : ∃ c ∈ e.holes, d ∈ c) (hdb : FrontierLink e (m.edge d) b)
    (had : FrontierLink e a d) : FrontierLink (edgePeel e d) a b := by
  have H := hdb.peel h d
  have H' := had.peel h d
  unfold FrontierLink at H H' ⊢
  rw [m.edge_edge] at H
  exact (H.tail ⟨(isGlued_edge (h.peel hd) d).mp (h.peeled_glued hd), rfl⟩).trans H'

private theorem frontier_chain_split [Finite m.Dart] (h : Frontier e) {d : m.Dart}
    {c : List m.Dart} (hc : c ∈ e.holes) (hd : d ∈ c)
    (hl : Cycle.Chain (FrontierLink e) c) (hs : d ∈ e.sides) :
    ∀ q ∈ peelHole e.faces d (after d c), Cycle.Chain (FrontierLink (edgePeel e d)) q := by
  let l := (after d c).takeWhile (fun x => decide (x ≠ m.edge d))
  let r := ((after d c).dropWhile (fun x => decide (x ≠ m.edge d))).drop 1
  have ho : m.edge d ∈ c := h.opposite_mem hc hd hs
  have hoa : m.edge d ∈ d :: after d c := by rwa [cons_after hd, List.mem_rotate]
  have hdecomp : after d c = l ++ m.edge d :: r :=
    split_arc_at ((List.mem_cons.mp hoa).resolve_left (m.edge_ne d))
  have hl' := (Cycle.chain_coe_cons _ _ _).mp (rotate_frontier_chain hd hl)
  rw [hdecomp] at hl'
  have hlr : ((d :: (l ++ [m.edge d])) ++ (r ++ [d])).IsChain (FrontierLink e) := by
    simpa only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using hl'
  have hrl : ((d :: l) ++ (m.edge d :: (r ++ [d]))).IsChain (FrontierLink e) := by
    simpa only [List.cons_append, List.append_assoc] using hl'
  have hstep := (show ∃ a ∈ e.holes, d ∈ a from ⟨c, hc, hd⟩)
  have hk (a b) (H : FrontierLink e a b) := H.peel h d
  have hc₁ := close_arc hlr.left_of_append hk (fun _ _ h₁ h₂ => FrontierLink.splice h hstep h₁ h₂)
  have hc₂ := close_arc hrl.right_of_append hk (fun _ _ h₁ h₂ => splice_opposite h hstep h₁ h₂)
  intro q hq
  have hs' : m.leftFace d ∈ e.faces := hs
  have hqr : q ∈ [l, r] := by
    apply (List.mem_filter.mp (show q ∈ [l, r].filter (· ≠ []) from ?_)).1
    simpa only [peelHole, ite_eq_left hs'] using hq
  rcases List.mem_pair.mp hqr with rfl | rfl
  · exact hc₁
  · exact hc₂

private theorem chain_faceArc (s : WithHoles m.toRootedMap) (d : m.Dart) (n : ℕ) :
    (faceArc m.toRootedMap d n).IsChain (FrontierLink s) := by
  induction n with
  | zero => exact List.IsChain.nil
  | succ n ih =>
    rw [faceArc_succ]
    cases n with
    | zero => exact List.IsChain.singleton _
    | succ k =>
      rw [faceArc_succ] at ih ⊢
      exact ih.cons_cons (frontierLink_discover_adjacent s d (k + 1))

private theorem frontier_chain_discover [Finite m.Dart] (h : Frontier e) {d : m.Dart}
    {c : List m.Dart} (hc : c ∈ e.holes) (hd : d ∈ c)
    (hl : Cycle.Chain (FrontierLink e) c) (hs : d ∉ e.sides) :
    ∀ q ∈ peelHole e.faces d (after d c), Cycle.Chain (FrontierLink (edgePeel e d)) q := by
  let l := after d c
  let n := minimalPeriod m.face d - 1
  let a := faceArc m.toRootedMap d n
  have hln : l ≠ [] := by
    have hlen := congrArg List.length (cons_after hd)
    simp only [List.length_cons, List.length_rotate] at hlen
    have hp := hole_halfPerimeter_pos h hc
    intro he
    change after d c = [] at he
    rw [he, List.length_nil] at hlen
    omega
  have hpos : 0 < n := by
    obtain ⟨k, hk, _⟩ := exists_face_pow (m := m) (d := d) rfl
    obtain ⟨j, hj⟩ := m.even_degree d
    dsimp [n]
    omega
  have han : a ≠ [] := by
    intro H
    have H' := congrArg List.length H
    simp only [a, faceArc, List.length_map, List.length_range, List.length_nil] at H'
    omega
  have hh : a.head han = m.edge ((m.face ^ n) d) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hEq : a = m.edge ((m.face ^ (k + 1)) d) :: faceArc m.toRootedMap d k := by
      change faceArc m.toRootedMap d n = _
      rw [hk]
      exact faceArc_succ d k
    simp only [hEq, List.head_cons, hk]
  have ht : a.getLast han = m.edge (m.face d) := by
    have hn' : n - (n - 1) = 1 := by omega
    simp only [a, faceArc, List.getLast_map, List.getLast_range, hn', pow_one]
  have hs' : m.leftFace d ∉ e.faces := hs
  have hstep : ∃ c ∈ e.holes, d ∈ c := ⟨c, hc, hd⟩
  have ⟨h₁, h₂, h₃⟩ := chain_between
    ((Cycle.chain_coe_cons _ _ _).mp (rotate_frontier_chain hd hl)) hln
  intro q hq
  rw [peelHole, ite_eq_right hs', List.mem_singleton] at hq
  change q = a ++ l at hq
  subst q
  have h₄ : a.IsChain (FrontierLink (edgePeel e d)) := chain_faceArc _ _ _
  have h₅ : l.IsChain (FrontierLink (edgePeel e d)) := h₁.imp (fun _ _ H => H.peel h d)
  have hgap : FrontierLink (edgePeel e d) (a.getLast han) (l.head hln) := by
    rw [ht]
    exact FrontierLink.discover_last h hstep h₂
  have hclose : FrontierLink (edgePeel e d) (l.getLast hln) (a.head han) := by
    rw [hh]
    exact FrontierLink.discover_first h hstep h₃
  apply (chain_iff_ends (List.append_ne_nil_of_left_ne_nil han l)).mpr
  refine ⟨h₄.append h₅ ?_, ?_⟩
  · intro x hx y hy
    rw [List.getLast?_eq_some_getLast han] at hx
    rw [List.head?_eq_some_head hln] at hy
    have hx' : x = a.getLast han := by simpa [eq_comm] using hx
    have hy' : y = l.head hln := by simpa [eq_comm] using hy
    rwa [hx', hy']
  · simpa only [List.getLast_append_of_right_ne_nil a l hln, List.head_append_left han] using hclose

/-- Each cyclic corner traversal survives a peeling step, using the local
splice for a paired edge or for a newly discovered face. -/
theorem frontier_chain_peel [Finite m.Dart] (h : Frontier e) {d : m.Dart}
    (hl : ∀ c ∈ e.holes, Cycle.Chain (FrontierLink e) c) :
    ∀ q ∈ (edgePeel e d).holes, Cycle.Chain (FrontierLink (edgePeel e d)) q := by
  intro q hq
  obtain ⟨c, hc, hq⟩ := List.mem_flatMap.mp hq
  by_cases hd : d ∈ c
  · rw [ite_eq_left hd] at hq
    by_cases hs : d ∈ e.sides
    · exact frontier_chain_split h hc hd (hl c hc) hs q hq
    · exact frontier_chain_discover h hc hd (hl c hc) hs q hq
  · rw [ite_eq_right hd, List.mem_singleton] at hq
    subst q
    exact Cycle.Chain.imp (fun _ _ h₁ => h₁.peel h d) (hl c hc)

/-- The initial cycle has the same corner order as the rooted boundary. -/
theorem frontier_chain_start (m : BMap) :
    Cycle.Chain (FrontierLink (WithHoles.start m.toRootedMap)) m.boundary := by
  let f := contour m.toRootedMap
  have hEq : m.boundary = (List.range m.perimeter).map f := by
    apply List.ext_getElem
    · rw [length_boundary, List.length_map, List.length_range]
    · intro i hi _
      rw [getElem_boundary, List.getElem_map, List.getElem_range]
  rw [hEq, ← Cycle.map_coe, Cycle.chain_map]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (perimeter_pos m).ne'
  rw [hk, Cycle.chain_range_succ]
  refine ⟨?_, fun j _ => initialFrontierLink m j⟩
  have he : f (k + 1) = f 0 := by
    change contour m.toRootedMap k.succ = _
    rw [← hk]
    simpa only [Nat.zero_add] using contour_add_perimeter (perimeter_pos m) 0
  rw [← he]
  exact initialFrontierLink m k

/-- The order stored in every reachable frontier follows the successive
corner traversals through the explored sides. -/
theorem frontier_chain_of_reachable [Finite m.Dart] (he : EdgeReachable e) :
    ∀ c ∈ e.holes, Cycle.Chain (FrontierLink e) c := by
  induction he with
  | start =>
    intro c hc
    obtain rfl : c = m.boundary := List.mem_singleton.mp hc
    exact frontier_chain_start m
  | peel s _ hs _ ih =>
    exact frontier_chain_peel (frontier_of_reachable (perimeter_pos m) hs) ih

end GrowthFragmentationMartingales.P63
