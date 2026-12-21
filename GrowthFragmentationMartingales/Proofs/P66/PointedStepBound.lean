/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.PointedWatchCover
public import GrowthFragmentationMartingales.Proofs.P66.InfiniteStepBound

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 GrowthFragmentationMartingales.T68 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.P66

private theorem daughter_ne_side {A : EdgePeelingAlgorithm} {u : BMap} [Finite u.Dart]
    {j : ℕ} {d : u.Dart} {b c v : List u.Dart}
    (hn : A.next u (A.explore u j) = some d) (hb : b ∈ (A.explore u j).holes)
    (hd : d ∈ b) (hc : c ∈ peelHole (A.explore u j).faces d (after d b))
    (hv : v ∈ (A.explore u j).holes) (hne : v ≠ b) : c ≠ v := by
  obtain ⟨l, r, hr⟩ := List.append_of_mem hb
  have H := frontier_holes_nodup (frontier_of_reachable (perimeter_pos u) (explore_reachable A u (j + 1)))
  rw [EdgePeelingAlgorithm.explore, hn, holes_peel_at
    (frontier_of_reachable (perimeter_pos u) (explore_reachable A u j)) hr hd] at H
  have hp : v ∈ l ∨ v ∈ r := by simpa [hr, hne] using hv
  intro he
  subst v
  rcases hp with hl | hr
  · rw [List.append_assoc] at H
    exact List.disjoint_left.mp H.disjoint hl (List.mem_append_left _ hc)
  · exact List.disjoint_left.mp H.disjoint (List.mem_append_right _ hc) hr

private theorem pointed_mark_parent {A : EdgePeelingAlgorithm} {u : PMap} [Finite u.map.Dart]
    {j : ℕ} {d : u.map.Dart} {b c : List u.map.Dart}
    (hn : A.next u.map (A.explore u.map j) = some d) (hb : b ∈ (A.explore u.map j).holes)
    (hd : d ∈ b) (hc : c ∈ peelHole (A.explore u.map j).faces d (after d b))
    (hc' : c ∈ (A.explore u.map (j + 1)).holes) (hm : u.pt ∈ fillingVertices c) :
    u.pt ∈ fillingVertices b := by
  obtain ⟨v, hv, hvm⟩ := exists_pointed_hole_of_terminal A u (Nat.le_succ j) hc' hm
  by_cases he : v = b
  · exact he ▸ hvm
  · have F := frontier_of_reachable (perimeter_pos u.map) (explore_reachable A u.map j)
    have hnv : d ∉ v := fun hdc => he (frontier_hole_eq_of_common_dart F hv hb hdc hd)
    have hv' : v ∈ (A.explore u.map (j + 1)).holes := by
      rw [EdgePeelingAlgorithm.explore, hn]
      exact List.mem_flatMap.mpr ⟨v, hv, by simp [hnv]⟩
    exact (daughter_ne_side hn hb hd hc hv he (pointed_hole_unique A u _ hc' hv' hm hvm)).elim

private theorem pointed_next_of_marked_daughter {A : EdgePeelingAlgorithm} {u : PMap} [Finite u.map.Dart]
    {k j : ℕ} (h : PointedWatchAt A k j u) {d : u.map.Dart} {b c : List u.map.Dart}
    (hn : A.next u.map (A.explore u.map j) = some d) (hb : b ∈ (A.explore u.map j).holes)
    (hd : d ∈ b) (hc : c ∈ peelHole (A.explore u.map j).faces d (after d b))
    (hmark : u.pt ∈ fillingVertices c) :
    A.perimPointed u (k + 1) = c.length / 2 := by
  let pick := EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt
  obtain ⟨r, b', d', hb', _, hrs, hr, hn', hd', hf⟩ := h
  have he := Option.some.inj (hn'.symm.trans hn)
  subst d'
  have F := frontier_of_reachable (perimeter_pos u.map) (explore_reachable A u.map j)
  have he := frontier_hole_eq_of_common_dart F hb' hb hd' hd
  subst b'
  have hm (e : List u.map.Dart) (he : e ∈ peelHole (A.explore u.map j).faces d (after d b)) :
      e ∈ (A.explore u.map (j + 1)).holes := by
    rw [EdgePeelingAlgorithm.explore, hn]
    exact List.mem_flatMap.mpr ⟨b, hb, by simpa only [ite_eq_left hd] using he⟩
  have hpick : pick (peelHole (A.explore u.map j).faces d (after d b)) = some c := by
    change List.find? (fun v => decide (u.pt ∈ fillingVertices v)) _ = some c
    cases hh : List.find? (fun v => decide (u.pt ∈ fillingVertices v))
        (peelHole (A.explore u.map j).faces d (after d b)) with
    | none =>
      exact False.elim (List.find?_eq_none.mp hh _ hc (decide_eq_true hmark))
    | some v =>
      exact congrArg some (pointed_hole_unique A u _ (hm _ (List.mem_of_find?_eq_some hh))
        (hm _ hc) (of_decide_eq_true (List.find?_some (p := fun v => decide (u.pt ∈ fillingVertices v)) hh))
        hmark)
  change A.distHalfPerim u.map pick (k + 1) = _
  rw [EdgePeelingAlgorithm.distHalfPerim, distSeq_succ_of_first A u.map pick hrs hr hn hd hf, hpick]
  rfl

private theorem observed_pointed_daughter {A : EdgePeelingAlgorithm} {u : PMap} [Finite u.map.Dart]
    {k j : ℕ} (h : PointedWatchAt A k j u) (hy : 0 < A.perimPointed u (k + 1)) :
    ∃ (d : u.map.Dart) (b c : List u.map.Dart),
      b ∈ (A.explore u.map j).holes ∧ u.pt ∈ fillingVertices b ∧
      A.next u.map (A.explore u.map j) = some d ∧ d ∈ b ∧
      c ∈ peelHole (A.explore u.map j).faces d (after d b) ∧ u.pt ∈ fillingVertices c ∧
      b.length / 2 = A.perimPointed u k ∧ c.length / 2 = A.perimPointed u (k + 1) := by
  let pick := EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt
  obtain ⟨r, b, d, hb, hbm, hs, hr, hn, hd, hf⟩ := h
  have hstep := distSeq_succ_of_first A u.map pick hs hr hn hd hf
  let l := peelHole (A.explore u.map j).faces d (after d b)
  change A.distSeq u.map pick (k + 1) = (j + 1, pick l) at hstep
  cases hc : pick l with
  | none =>
    change 0 < ((A.distSeq u.map pick (k + 1)).2.map List.length).getD 0 / 2 at hy
    simp [hstep, hc] at hy
  | some c =>
    refine ⟨d, b, c, hb, hbm, hn, hd, List.mem_of_find?_eq_some hc,
      of_decide_eq_true (List.find?_some (p := fun v => decide (u.pt ∈ fillingVertices v)) hc), ?_, ?_⟩
    · change _ = A.distHalfPerim u.map pick k
      rw [EdgePeelingAlgorithm.distHalfPerim, hs]
      rfl
    · change _ = A.distHalfPerim u.map pick (k + 1)
      rw [EdgePeelingAlgorithm.distHalfPerim, hstep, hc]
      rfl

private theorem finite_measure_pointedContinuation {q : ℕ → ℝ≥0} {ℓ : ℕ}
    {A : EdgePeelingAlgorithm} {m : BMap} {j i p y : ℕ} {s : OrientedStep} :
    pointedBoltzmannLaw q ℓ (pointedContinuation A m j i p y s ∩ {v | Finite v.map.Dart}) =
      pointedBoltzmannLaw q ℓ (pointedContinuation A m j i p y s) := by
  apply measure_congr
  filter_upwards [ae_pointedBoltzmann_finiteDart q ℓ] with v hv
  exact propext ⟨And.left, fun he => ⟨he, hv⟩⟩

private theorem pointedContinuation_from_mark {A : EdgePeelingAlgorithm} (hA : A.IsExhaustive)
    {ℓ k p y : ℕ} {a : PointedWatchIndex A ℓ} {u w : PMap}
    [Finite u.map.Dart] [Finite w.map.Dart]
    (hu : u ∈ a.cylinder) (hU : PointedWatchAt A k a.1 u)
    (H : SelectedSlot A (Quotient.out a.2.1.val) a.1 a.2.2.val p) (hy : 0 < y)
    {s : OrientedStep} (hw : w ∈ pointedContinuation A (Quotient.out a.2.1.val)
      a.1 a.2.2.val p y s) :
    w ∈ a.cylinder ∧ A.perimPointed w (k + 1) = y := by
  let m := Quotient.out a.2.1.val
  let j := a.1
  let i := a.2.2.val
  let F (n : ℕ) := frontier_of_reachable (perimeter_pos w.map) (explore_reachable A w.map n)
  let : Finite m.Dart := allMapClasses_out_finite _
  have Hw := (selectedSlot_iff hw.1.choose_spec
    (frontier_of_reachable (perimeter_pos m) (explore_reachable A m j))).mp H
  obtain ⟨d, b, hn, hb, hd, _⟩ := Hw
  obtain ⟨_, hy', hc, hc'⟩ := letter_slots hw.2.1 (F j) hy hn hd hb
  have hmark := hw.2.2 _ hc'
  have hp := pointed_mark_parent hn (List.mem_of_getElem? hb) hd hc (List.mem_of_getElem? hc') hmark
  have hwc : w ∈ a.cylinder :=
    ⟨hw.1, fun c h => Option.some.inj (hb.symm.trans h) ▸ hp⟩
  have hW := (hU.transport hA hu hwc).1
  exact ⟨hwc, (pointed_next_of_marked_daughter hW hn (List.mem_of_getElem? hb) hd hc hmark).trans hy'⟩

private theorem pointedContinuation_disjoint {A : EdgePeelingAlgorithm} {m : BMap} {j i p y z : ℕ}
    (H : SelectedSlot A m j i p) [Finite m.Dart] (hy : 0 < y) :
    Disjoint (pointedContinuation A m j i p y (.gluing z true) ∩ {v | Finite v.map.Dart})
      (pointedContinuation A m j i p y (.gluing z false) ∩ {v | Finite v.map.Dart}) := by
  apply Set.disjoint_left.mpr
  intro u hf hb
  let : Finite u.map.Dart := hf.2
  have F (k : ℕ) := frontier_of_reachable (perimeter_pos u.map) (explore_reachable A u.map k)
  have Hu := (selectedSlot_iff hf.1.1.choose_spec
    (frontier_of_reachable (perimeter_pos m) (explore_reachable A m j))).mp H
  obtain ⟨d, b, hn, hlookup, hd, _⟩ := Hu
  have h₁ := (letter_slots hf.1.2.1 (F j) hy hn hd hlookup).2.2.2
  have h₂ := (letter_slots hb.1.2.1 (F j) hy hn hd hlookup).2.2.2
  have he := pointed_hole_unique A u (j + 1) (List.mem_of_getElem? h₁) (List.mem_of_getElem? h₂)
    (hf.1.2.2 _ h₁) (hb.1.2.2 _ h₂)
  have hi := frontier_slot_eq (F (j + 1)) h₁ (he.symm ▸ h₂)
  have hz : z = 0 := by
    change i = i + (if z = 0 then 0 else 1) at hi
    by_contra h
    rw [ite_eq_right h] at hi
    omega
  have hfront : OrderedPeel.Realizes (.gluing y z) A u.map j p := by
    have H := hf.1.2.1
    cases H with
    | front hn hc hm hface hop ha hz => exact ⟨rfl, .front hn hc hm hface hop ha hz⟩
  have hback : OrderedPeel.Realizes (.gluing z y) A u.map j p := by
    have H := hb.1.2.1
    cases H with
    | back hn hc hm hface hop ha hz => exact ⟨rfl, .front hn hc hm hface hop ha hz⟩
  have hh := hfront.unique (F j) hback
  have hzy := (OrderedPeel.gluing.inj hh).1
  omega

private theorem pointed_mark_lookup {A : EdgePeelingAlgorithm} {ℓ : ℕ}
    (a : PointedWatchIndex A ℓ) {w : PMap} [Finite w.map.Dart] (hw : w ∈ a.cylinder)
    {b : List w.map.Dart} (hb : b ∈ (A.explore w.map a.1).holes)
    (hmark : w.pt ∈ fillingVertices b) :
    (A.explore w.map a.1).holes[a.2.2.val]? = some b := by
  let c := matchingHole A a.1 hw.1 a.2.2
  have hc := matchingHole_lookup A a.1 hw.1 a.2.2
  have he := pointed_hole_unique A w a.1 (matchingHole_mem A a.1 hw.1 a.2.2) hb
    (hw.2 _ hc) hmark
  exact he ▸ hc

/-- Exact positive continuation mass in a single pointed watch cylinder. -/
theorem pointed_cylinder_step_eq {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive) {ℓ k y : ℕ}
    (a : PointedWatchIndex A ℓ) (u : PMap) [Finite u.map.Dart]
    (hu : u ∈ a.cylinder) (hU : PointedWatchAt A k a.1 u) (hy : 0 < y) :
    pointedBoltzmannLaw q ℓ (a.finiteCylinder ∩ {v | A.perimPointed v (k + 1) = y}) =
      pointedBoltzmannLaw q ℓ a.finiteCylinder *
        perimeterAtom .pointed q γ (A.perimPointed u k) y := by
  let m := Quotient.out a.2.1.val
  let : Finite m.Dart := allMapClasses_out_finite _
  let μ := pointedBoltzmannLaw q ℓ
  let p := A.perimPointed u k
  let B := a.finiteCylinder ∩ {v | A.perimPointed v (k + 1) = y}
  let C (s : OrientedStep) := pointedContinuation A m a.1 a.2.2.val p y s ∩ {v | Finite v.map.Dart}
  have hold : SelectedSlot A u.map a.1 a.2.2.val p := by
    obtain ⟨r, b, d, hb, hm, hs, _, hn, hd, _⟩ := hU
    have H := frontier_of_reachable (perimeter_pos u.map) (explore_reachable A u.map a.1)
    have hpos := hole_halfPerimeter_pos H hb
    have he := cutRootedMap_even_perimeter H hb
    rw [cutRootedMap_perimeter] at he
    obtain ⟨z, hz⟩ := he
    have hp : p = b.length / 2 := by
      change A.distHalfPerim u.map _ k = _
      rw [EdgePeelingAlgorithm.distHalfPerim, hs]
      rfl
    exact ⟨d, b, hn, pointed_mark_lookup a hu hb hm, hd, by omega⟩
  have H := (selectedSlot_iff hu.1.choose_spec
    (frontier_of_reachable (perimeter_pos m) (explore_reachable A m a.1))).mpr hold
  have hp : 0 < p := by
    obtain ⟨d, b, hn, hb, hd, hlen⟩ := hold
    have hh := hole_halfPerimeter_pos (frontier_of_reachable (perimeter_pos u.map)
      (explore_reachable A u.map a.1)) (List.mem_of_getElem? hb)
    omega
  obtain ⟨n, hn⟩ := mem_iUnion.mp a.2.1.property
  have hper : m.perimeter = 2 * ℓ :=
    (P61.mapClass_out_constraints (⟨a.2.1.val, hn⟩ : mapClasses ℓ n)).2.1
  have hmass (s : OrientedStep) (hs : (p ≤ y ∧ s = .discovery (y - p)) ∨
      (y < p ∧ (s = .gluing (p - y - 1) true ∨ s = .gluing (p - y - 1) false))) :
      μ (C s) = μ a.finiteCylinder * ENNReal.ofReal (s.rate q γ * (hDown y / hDown p)) := by
    have he : μ a.finiteCylinder = μ (pointedCylinder A m a.1 a.2.2.val) := by
      apply measure_congr
      filter_upwards [ae_pointedBoltzmann_finiteDart q ℓ] with w hw
      exact propext ⟨And.left, fun he => ⟨he, hw⟩⟩
    change μ (pointedContinuation A m a.1 a.2.2.val p y s ∩ _) = _
    rw [finite_measure_pointedContinuation, he]
    exact measure_pointedContinuation hq hper H hp hy hs
  have hsub (s : OrientedStep) : C s ⊆ B := by
    intro w hw
    let : Finite w.map.Dart := hw.2
    obtain ⟨hwc, hY⟩ := pointedContinuation_from_mark hA hu hU H hy hw.1
    exact ⟨⟨hwc, hw.2⟩, hY⟩
  have hmap (w : PMap) (hw : w ∈ B) :
      ∃ s, w ∈ C s ∧ ((p ≤ y ∧ s = .discovery (y - p)) ∨
          (y < p ∧ (s = .gluing (p - y - 1) true ∨ s = .gluing (p - y - 1) false))) := by
    let : Finite w.map.Dart := hw.1.2
    obtain ⟨hW, hprefix⟩ := hU.transport hA hu hw.1.1
    have hp' : A.perimPointed w k = p := (hprefix k le_rfl).symm
    have hY : A.perimPointed w (k + 1) = y := hw.2
    obtain ⟨d, b, c', hb, hm, hd, hdb, hchild, hc'm, hP, hY'⟩ :=
      observed_pointed_daughter hW (hY.symm ▸ hy)
    rw [hp'] at hP
    rw [hY] at hY'
    have hslot := pointed_mark_lookup a hw.1.1 hb hm
    obtain ⟨s, hs, hj⟩ := letter_of_observed_daughter (finite_hasFiniteApproximants _) hd hslot hdb
      hchild (hY'.symm ▸ hy)
    rw [hP, hY'] at hs
    exact ⟨s, ⟨⟨hw.1.1.1, hs, fun c'' h => Option.some.inj (hj.symm.trans h) ▸ hc'm⟩, hw.1.2⟩,
      realizedLetter_cases hs⟩
  have hrate := continuation_rate_eq hq (by decide : PerimeterRule.pointed ≠ .largest) (y := y) hp
  change μ B = μ a.finiteCylinder * perimeterAtom .pointed q γ p y
  by_cases h : p ≤ y
  · have he : B = C (.discovery (y - p)) := by
      apply Set.Subset.antisymm _ (hsub _)
      intro w hw
      obtain ⟨s, hs, hl | hl⟩ := hmap w hw
      · exact hl.2 ▸ hs
      · omega
    rw [he, hmass _ (Or.inl ⟨h, rfl⟩), ← hrate, ite_eq_left h]
    rfl
  · have hl : y < p := by omega
    have he : B = C (.gluing (p - y - 1) true) ∪ C (.gluing (p - y - 1) false) := by
      apply Set.Subset.antisymm _ (union_subset (hsub _) (hsub _))
      intro w hw
      obtain ⟨s, hs, hh | hh⟩ := hmap w hw
      · exact (h hh.1).elim
      · rcases hh.2 with he | he
        · exact Or.inl (he ▸ hs)
        · exact Or.inr (he ▸ hs)
    rw [he, measure_union (pointedContinuation_disjoint H hy) (by trivial),
      hmass _ (Or.inr ⟨hl, Or.inl rfl⟩), hmass _ (Or.inr ⟨hl, Or.inr rfl⟩),
      ← mul_add, ← hrate, ite_eq_right h]
    rfl

end GrowthFragmentationMartingales.P66
