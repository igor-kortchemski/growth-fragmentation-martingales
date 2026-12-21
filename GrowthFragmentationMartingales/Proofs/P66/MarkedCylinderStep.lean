/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.MarkedSlots

@[expose] public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 GrowthFragmentationMartingales.T68 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.P66

/-- An explored history with a mark at a prescribed frontier index. -/
def markedCylinder {Ω : Type*} (M : Ω → BMap) (mark : (w : Ω) → List (M w).Dart → Prop)
    (A : EdgePeelingAlgorithm) (m : BMap) (j i : ℕ) : Set Ω :=
  {u | (A.explore m j).Same (A.explore (M u) j) ∧
    ∀ c, (A.explore (M u) j).holes[i]? = some c → mark u c}

def infiniteCylinder (A : EdgePeelingAlgorithm) (m : BMap) (j i : ℕ) : Set BMap :=
  markedCylinder id (fun u c => (u.inside c).Infinite) A m j i

def pointedCylinder (A : EdgePeelingAlgorithm) (m : BMap) (j i : ℕ) : Set PMap :=
  markedCylinder PMap.map (fun u c => u.pt ∈ fillingVertices c) A m j i

/-- An old history followed by an oriented peel with a marked daughter. -/
def markedContinuation {Ω : Type*} (M : Ω → BMap) (mark : (w : Ω) → List (M w).Dart → Prop)
    (A : EdgePeelingAlgorithm) (m : BMap) (j i p y : ℕ) (s : OrientedStep) : Set Ω :=
  {u | (A.explore m j).Same (A.explore (M u) j) ∧ RealizedLetter (m := M u) A j p y s ∧
    ∀ c, (A.explore (M u) (j + 1)).holes[continuedSlot s i]? = some c → mark u c}

def infiniteContinuation (A : EdgePeelingAlgorithm) (m : BMap) (j i p y : ℕ)
    (s : OrientedStep) : Set BMap :=
  markedContinuation id (fun u c => (u.inside c).Infinite) A m j i p y s

def pointedContinuation (A : EdgePeelingAlgorithm) (m : BMap) (j i p y : ℕ)
    (s : OrientedStep) : Set PMap :=
  markedContinuation PMap.map (fun u c => u.pt ∈ fillingVertices c) A m j i p y s

private theorem history_valid (A : EdgePeelingAlgorithm) (m : BMap) (j : ℕ) :
    Valid (A.explore m j) :=
  valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m j)

theorem markedCylinder_congr {Ω : Type*} (M : Ω → BMap) (mark : (w : Ω) → List (M w).Dart → Prop)
    {A : EdgePeelingAlgorithm} {m v : BMap} {j i : ℕ}
    (h : (A.explore m j).Same (A.explore v j)) :
    markedCylinder M mark A m j i = markedCylinder M mark A v j i := by
  ext u
  exact ⟨fun hu => ⟨same_trans (history_valid A v j)
    (same_symm (history_valid A m j) (history_valid A v j) h) hu.1, hu.2⟩,
    fun hu => ⟨same_trans (history_valid A m j) h hu.1, hu.2⟩⟩

theorem markedContinuation_eq {Ω : Type*} (M : Ω → BMap) (mark : (w : Ω) → List (M w).Dart → Prop)
    {A : EdgePeelingAlgorithm} {m v : BMap} [Finite v.Dart] {j i p y : ℕ} {s : OrientedStep}
    (hv : (A.explore m j).Same (A.explore v j)) (hs : RealizedLetter (m := v) A j p y s) :
    markedContinuation M mark A m j i p y s =
      markedCylinder M mark A v (j + 1) (continuedSlot s i) := by
  ext u
  constructor
  · intro hu
    have hu' := same_trans (history_valid A v j)
      (same_symm (history_valid A m j) (history_valid A v j) hv) hu.1
    exact ⟨same_succ_of_realizedLetter A hu' hs hu.2.1, hu.2.2⟩
  · intro hu
    have hu' := GrowthFragmentationMartingales.P64.explore_same_of_le A (Nat.le_succ j) hu.1
    exact ⟨same_trans (history_valid A m j) hv hu', hs.transport hu.1.choose_spec, hu.2⟩

private theorem completion_indices {A : EdgePeelingAlgorithm} {m v : BMap} [Finite m.Dart] [Finite v.Dart]
    {j i p y : ℕ} {s : OrientedStep} (H : SelectedSlot A m j i p) (hy : 0 < y)
    (hv : (A.explore m j).Same (A.explore v j)) (hs : RealizedLetter (m := v) A j p y s) :
    ∃ (I : Fin (A.explore v j).holes.length) (J : Fin (A.explore v (j + 1)).holes.length),
      I.val = i ∧ J.val = continuedSlot s i ∧
      (A.explore v j).holes[I].length / 2 = p ∧ (A.explore v (j + 1)).holes[J].length / 2 = y := by
  have F (k : ℕ) := frontier_of_reachable (perimeter_pos v) (explore_reachable A v k)
  have Hv := (selectedSlot_iff hv.choose_spec
    (frontier_of_reachable (perimeter_pos m) (explore_reachable A m j))).mp H
  obtain ⟨d, b, hd, hb, hdb, _⟩ := Hv
  obtain ⟨h₁, h₂, _, hh⟩ := letter_slots hs (F j) hy hd hdb hb
  obtain ⟨hi, hI⟩ := List.getElem?_eq_some_iff.mp hb
  obtain ⟨hj, hJ⟩ := List.getElem?_eq_some_iff.mp hh
  exact ⟨⟨i, hi⟩, ⟨_, hj⟩, rfl, rfl,
    (congrArg (fun l : List v.Dart => l.length / 2) hI).trans h₁,
    (congrArg (fun l : List v.Dart => l.length / 2) hJ).trans h₂⟩

theorem measure_infiniteContinuation {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {A : EdgePeelingAlgorithm} {m : BMap} [Finite m.Dart] {ℓ j i p y : ℕ}
    (hper : m.perimeter = 2 * ℓ) {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ)
    (H : SelectedSlot A m j i p) (hp : 0 < p) (hy : 0 < y) {s : OrientedStep}
    (hs : (p ≤ y ∧ s = .discovery (y - p)) ∨
      (y < p ∧ (s = .gluing (p - y - 1) true ∨ s = .gluing (p - y - 1) false))) :
    μ (infiniteContinuation A m j i p y s) =
      μ (infiniteCylinder A m j i) * ENNReal.ofReal (s.rate q γ * (hUp y / hUp p)) := by
  obtain ⟨v, hfin, hvp, hv, hl⟩ := exists_letter_completion H hp hs
  let : Finite v.Dart := hfin
  obtain ⟨I, J, hI, hJ, hP, hY⟩ := completion_indices H hy hv hl
  have hr := infiniteMarkedCylinder_oriented_ratio hq (hvp.trans hper) hl I J hP hY hμ
  change μ (infiniteCylinder A v (j + 1) J.val) =
    μ (infiniteCylinder A v j I.val) * _ at hr
  rw [hI, hJ] at hr
  unfold infiniteContinuation infiniteCylinder
  rw [markedContinuation_eq id _ hv hl, markedCylinder_congr id _ hv]
  exact hr

theorem measure_pointedContinuation {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {A : EdgePeelingAlgorithm} {m : BMap} [Finite m.Dart] {ℓ j i p y : ℕ}
    (hper : m.perimeter = 2 * ℓ)
    (H : SelectedSlot A m j i p) (hp : 0 < p) (hy : 0 < y) {s : OrientedStep}
    (hs : (p ≤ y ∧ s = .discovery (y - p)) ∨
      (y < p ∧ (s = .gluing (p - y - 1) true ∨ s = .gluing (p - y - 1) false))) :
    pointedBoltzmannLaw q ℓ (pointedContinuation A m j i p y s) =
      pointedBoltzmannLaw q ℓ (pointedCylinder A m j i) *
        ENNReal.ofReal (s.rate q γ * (hDown y / hDown p)) := by
  obtain ⟨v, hfin, hvp, hv, hl⟩ := exists_letter_completion H hp hs
  let : Finite v.Dart := hfin
  obtain ⟨I, J, hI, hJ, hP, hY⟩ := completion_indices H hy hv hl
  have hr := pointedVisibleCylinder_oriented_ratio hq (hvp.trans hper) hl I J hP hY
  change pointedBoltzmannLaw q ℓ (pointedCylinder A v (j + 1) J.val) =
    pointedBoltzmannLaw q ℓ (pointedCylinder A v j I.val) * _ at hr
  rw [hI, hJ] at hr
  unfold pointedContinuation pointedCylinder
  rw [markedContinuation_eq PMap.map _ hv hl, markedCylinder_congr PMap.map _ hv]
  exact hr

end GrowthFragmentationMartingales.P66
