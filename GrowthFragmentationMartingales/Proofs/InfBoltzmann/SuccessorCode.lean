/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.StepRigidity
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.Histories

public section

open Set Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.InfBoltzmann

open P63

/-- An outcome is a stop, a choice of opposite frontier slot, or a
discovered face indexed by its half-degree minus one. -/
inductive SuccessorCode where
  | stop
  | identify (slot : ℕ)
  | discover (degreeMinusOne : ℕ)

@[expose] noncomputable def successorCode (A : EdgePeelingAlgorithm) (n : ℕ) (m : BMap) : SuccessorCode :=
  let e := A.explore m n
  match A.next m e with
  | none => .stop
  | some d => if d ∈ e.sides then .identify (e.holes.flatten.idxOf (m.edge d))
      else .discover (minimalPeriod m.face d / 2 - 1)

private theorem flat_eq_of_iso {m u : BMap} {e : WithHoles m.toRootedMap}
    {s : WithHoles u.toRootedMap} {f : m.Dart → u.Dart} (hf : IsIso f e s) :
    s.holes.flatten = e.holes.flatten.map (across f) := by
  rw [hf.holes]
  induction e.holes with
  | nil => rfl
  | cons c l ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]

private theorem index_period_eq {m u : BMap} {d : m.Dart} {a : u.Dart}
    (h : minimalPeriod m.face d / 2 - 1 = minimalPeriod u.face a / 2 - 1) :
    minimalPeriod m.face d = minimalPeriod u.face a := by
  obtain ⟨i, hi, _⟩ := exists_face_pow (m := m) (d := d) rfl
  obtain ⟨j, hj, _⟩ := exists_face_pow (m := u) (d := a) rfl
  obtain ⟨k, hk⟩ := m.even_degree d
  obtain ⟨l, hl⟩ := u.even_degree a
  omega

/-- The parent history and the code determine the successor history. -/
theorem explore_succ_same_of_code (A : EdgePeelingAlgorithm) (n : ℕ)
    {m u : BMap} [Finite m.Dart] [Finite u.Dart]
    (hs : (A.explore m n).Same (A.explore u n))
    (hcode : successorCode A n m = successorCode A n u) :
    (A.explore m (n + 1)).Same (A.explore u (n + 1)) := by
  obtain ⟨f, hf⟩ := hs
  have hm := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
  have hu := frontier_of_reachable (perimeter_pos u) (explore_reachable A u n)
  have hnext := A.next_eq m u (A.explore m n) (A.explore u n) f
    (explore_reachable A m n) (explore_reachable A u n) hf
  unfold successorCode at hcode
  rw [EdgePeelingAlgorithm.explore, EdgePeelingAlgorithm.explore, hnext]
  cases hd : A.next m (A.explore m n) with
  | none => exact ⟨f, hf⟩
  | some d =>
    have hdu : A.next u (A.explore u n) = some (across f d) := by
      simpa only [hd, Option.map_some] using hnext
    obtain ⟨c, hc, hdc⟩ := A.mem_hole m _ _ hd
    obtain ⟨c', hc', hdc'⟩ := A.mem_hole u _ _ hdu
    simp only [hd, hdu, Option.map_some] at hcode ⊢
    by_cases hside : d ∈ (A.explore m n).sides <;>
      by_cases hside' : across f d ∈ (A.explore u n).sides <;>
      simp only [hside, hside', ite_true, ite_false, SuccessorCode.identify.injEq,
        SuccessorCode.discover.injEq, reduceCtorEq] at hcode
    · have hdm := List.mem_flatten.mpr ⟨c, hc, hm.opposite_mem hc hdc hside⟩
      have hdu' := List.mem_flatten.mpr ⟨c', hc', hu.opposite_mem hc' hdc' hside'⟩
      have he := List.getElem?_idxOf hdm
      have he' := List.getElem?_idxOf hdu'
      rw [← hcode, flat_eq_of_iso hf, List.getElem?_map, he, Option.map_some] at he'
      have hmatch := Option.some.inj he'
      have hh : f d = across f d := by
        apply u.edge.injective
        simpa only [across, m.edge_edge] using hmatch
      exact same_peel_identification hm hf hc hdc hside hh
    · exact same_peel_discovery hm hf hc hdc hside hside' (index_period_eq hcode)

private theorem same_event_of_same_state {m u : BMap} (A : EdgePeelingAlgorithm) (n : ℕ)
    (h : (A.explore m n).Same (A.explore u n)) :
    {v | (A.explore m n).Same (A.explore v n)} =
      {v | (A.explore u n).Same (A.explore v n)} := by
  have valid (v : BMap) : Valid (A.explore v n) :=
    valid_of_edgeReachable (perimeter_pos v) (explore_reachable A v n)
  ext v
  exact ⟨same_trans (valid u) (same_symm (valid m) (valid u) h), same_trans (valid m) h⟩

/-- A fixed parent has at most one child per code, using the canonical
finite representative of each child. -/
theorem child_code_injective (A : EdgePeelingAlgorithm) (n ℓ : ℕ) (e : History A n ℓ) :
    Injective (fun f : {f : History A (n + 1) ℓ // historyParent A n ℓ f = e} =>
      successorCode A n (Quotient.out (Classical.choose f.val.property).val)) := by
  intro i j hij
  let x := Classical.choose i.val.property
  let y := Classical.choose j.val.property
  have hx : historyEvent A (n + 1) x = i.val.val := Classical.choose_spec i.val.property
  have hy : historyEvent A (n + 1) y = j.val.val := Classical.choose_spec j.val.property
  let : Finite (Quotient.out x.val).Dart := allMapClasses_out_finite x
  let : Finite (Quotient.out y.val).Dart := allMapClasses_out_finite y
  have hp : historyEvent A n x = historyEvent A n y := congrArg Subtype.val
    (i.property.trans j.property.symm)
  have hm : Quotient.out y.val ∈ historyEvent A n x := by rw [hp]; exact same_refl _
  have hs := explore_succ_same_of_code A n hm hij
  exact Subtype.ext (Subtype.ext (hx.symm.trans ((same_event_of_same_state A (n + 1) hs).trans hy)))

end GrowthFragmentationMartingales.InfBoltzmann
