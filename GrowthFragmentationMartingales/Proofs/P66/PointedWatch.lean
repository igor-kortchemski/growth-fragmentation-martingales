/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.MarkedWatch
public import GrowthFragmentationMartingales.Proofs.P66.MarkedContinuation

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 GrowthFragmentationMartingales.T68 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.P66

/-- The pointed Boltzmann measure has the prescribed root perimeter. -/
theorem ae_perimeter_pointedBoltzmann (q : ℕ → ℝ≥0) (ℓ : ℕ) :
    ∀ᵐ p ∂pointedBoltzmannLaw q ℓ, p.map.perimeter = 2 * ℓ := by
  apply ae_iff.mpr
  rw [pointedBoltzmannLaw_apply]
  have h (x : allMapClasses ℓ) :
      (∑' _ : {a : (Quotient.out x.val).Vertex // ¬ (Quotient.out x.val).perimeter = 2 * ℓ},
        (Quotient.out x.val).weight q) = 0 := by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp x.property
    have H := P61.mapClass_out_constraints (⟨x.val, hk⟩ : mapClasses ℓ k)
    let : IsEmpty {a : (Quotient.out x.val).Vertex // ¬ (Quotient.out x.val).perimeter = 2 * ℓ} :=
      ⟨fun a => a.property H.2.1⟩
    exact tsum_empty
  simp only [Set.mem_ofPred_eq, h, tsum_zero, ENNReal.zero_div]

/-- At the root, all vertices are in the boundary filling. -/
theorem pt_mem_root_filling (p : PMap) : p.pt ∈ fillingVertices p.map.boundary := by
  let d : p.map.Dart := Quotient.out p.pt
  have hd : p.map.origin d = p.pt := Quotient.out_eq p.pt
  by_cases h : p.map.leftFace d = p.map.externalFace
  · let e := p.map.vertex.symm d
    have he : p.map.leftFace (p.map.edge e) = p.map.externalFace := by
      rw [← K5Potential.leftFace_vertex]
      change p.map.leftFace (p.map.vertex (p.map.vertex.symm d)) = _
      simpa only [Equiv.apply_symm_apply] using h
    have horigin : p.map.origin e = p.pt :=
      (K5Potential.origin_vertex e).symm.trans (by change p.map.origin (p.map.vertex (p.map.vertex.symm d)) = p.pt; rwa [Equiv.apply_symm_apply])
    exact ⟨e, horigin, Or.inl ((boundary_mem (perimeter_pos p.map) e).mpr he)⟩
  · exact ⟨d, hd, Or.inr (by rwa [inside_boundary (perimeter_pos p.map)])⟩

/-- The terminal visible mark determines the same earlier watch
indices and perimeters on all finite completions of its cylinder. -/
theorem pointedWatch_agreement {A : EdgePeelingAlgorithm} {j : ℕ}
    {m : BMap} [Finite m.Dart] (a : Fin (A.explore m j).holes.length)
    {u v : PMap} [Finite u.map.Dart] [Finite v.map.Dart]
    (hU : u ∈ pointedVisibleCylinder A j a) (hV : v ∈ pointedVisibleCylinder A j a)
    (hu : List u.map.Dart) (hv : List v.map.Dart)
    (hu' : (A.explore u.map j).holes[a.val]? = some hu)
    (hv' : (A.explore v.map j).holes[a.val]? = some hv) :
    let U := pointedFrontierMark A u (List.mem_of_getElem? hu') (hU.2 _ hu')
    let V := pointedFrontierMark A v (List.mem_of_getElem? hv') (hV.2 _ hv')
    U.peels j = V.peels j ∧ (∀ k ≤ U.peels j, A.perimPointed u k = A.perimPointed v k) := by
  let U := pointedFrontierMark A u (List.mem_of_getElem? hu') (hU.2 _ hu')
  let V := pointedFrontierMark A v (List.mem_of_getElem? hv') (hV.2 _ hv')
  obtain ⟨f, hf⟩ := hU.1
  obtain ⟨f', hf'⟩ := hV.1
  obtain ⟨g, H, hg⟩ := exists_peelHistoryMap_of_common_reference A hf hf'
  let b := (A.explore m j).holes[a]
  have hb : b ∈ (A.explore m j).holes := List.getElem_mem a.isLt
  have he₁ : b.map (across f) = hu := by
    apply Option.some.inj
    rw [← hu', hf.holes, List.getElem?_map, List.getElem?_eq_getElem a.isLt, Option.map_some]
    rfl
  have he₂ : b.map (across f') = hv := by
    apply Option.some.inj
    rw [← hv', hf'.holes, List.getElem?_map, List.getElem?_eq_getElem a.isLt, Option.map_some]
    rfl
  have hU' := U.unique j le_rfl hu (List.mem_of_getElem? hu') (hU.2 _ hu')
  have hV' := V.unique j le_rfl hv (List.mem_of_getElem? hv') (hV.2 _ hv')
  have he : (U.hole j).map g = V.hole j := by
    rw [← hU', ← hV', ← he₁, ← he₂]
    exact hg j le_rfl b hb
  exact ⟨U.peels_eq_of_terminal H V he le_rfl,
    fun k hk => U.perimeter_prefix_eq_of_terminal H V he hk⟩

/-- Whenever the pointed watch has a cycle, that cycle contains the
pointed vertex. -/
theorem point_mem_of_distSeq_some {A : EdgePeelingAlgorithm} (hA : A.IsExhaustive)
    (p : PMap) [Finite p.map.Dart] (k : ℕ) {r : ℕ} {b : List p.map.Dart}
    (hs : A.distSeq p.map (EdgePeelingAlgorithm.pickPointed p.map.toRootedMap p.pt) k =
      (r, some b)) : p.pt ∈ fillingVertices b := by
  let pick := EdgePeelingAlgorithm.pickPointed p.map.toRootedMap p.pt
  change A.distSeq p.map pick k = (r, some b) at hs
  cases k with
  | zero =>
    have he := Option.some.inj (Prod.mk.inj hs).2
    exact he ▸ pt_mem_root_filling p
  | succ k =>
    rw [EdgePeelingAlgorithm.distSeq] at hs
    cases he : A.distSeq p.map pick k with
    | mk s o =>
      cases o with
      | none => simp [he, EdgePeelingAlgorithm.distStep] at hs
      | some a =>
        have hm : ∀ {l c}, pick l = some c → c ∈ l := fun h => List.mem_of_find?_eq_some h
        have ha := distSeq_some_mem_holes A p.map pick hm k he
        have hex := exists_peel_on_hole_of_finite A hA p.map ha
        obtain ⟨hj, d, hd, hn⟩ := Nat.find_spec hex
        have hf (t : ℕ) (ht : s ≤ t) (ht' : t < Nat.find hex) (v : p.map.Dart) (hv : v ∈ a) :
            A.next p.map (A.explore p.map t) ≠ some v :=
          fun h => (not_lt_of_ge (Nat.find_min' hex ⟨ht, v, hv, h⟩)) ht'
        have hh := distSeq_succ_of_first A p.map pick he hj hn hd hf
        rw [EdgePeelingAlgorithm.distSeq, he] at hh
        rw [he, hh] at hs
        exact of_decide_eq_true (List.find?_some
          (p := fun b => decide (p.pt ∈ fillingVertices b)) (Prod.mk.inj hs).2)


/-- Every living pointed cycle on a finite map has a first watched
peel, and at that time it is the hole selected by the visible mark. -/
theorem exists_pointedWatch {A : EdgePeelingAlgorithm} (hA : A.IsExhaustive)
    (p : PMap) [Finite p.map.Dart] {k : ℕ} (hk : 0 < A.perimPointed p k) :
    ∃ (j r : ℕ) (b : List p.map.Dart) (d : p.map.Dart),
      b ∈ (A.explore p.map j).holes ∧ p.pt ∈ fillingVertices b ∧
      A.distSeq p.map (EdgePeelingAlgorithm.pickPointed p.map.toRootedMap p.pt) k = (r, some b) ∧
      r ≤ j ∧ A.next p.map (A.explore p.map j) = some d ∧ d ∈ b ∧
      ∀ t, r ≤ t → t < j → ∀ v ∈ b, A.next p.map (A.explore p.map t) ≠ some v := by
  let pick := EdgePeelingAlgorithm.pickPointed p.map.toRootedMap p.pt
  cases hs : A.distSeq p.map pick k with
  | mk r o =>
    cases o with
    | none =>
      change 0 < ((A.distSeq p.map pick k).2.map List.length).getD 0 / 2 at hk
      simp [hs] at hk
    | some b =>
      have hb := distSeq_some_mem_holes A p.map pick (fun h => List.mem_of_find?_eq_some h) k hs
      have hex := exists_peel_on_hole_of_finite A hA p.map hb
      obtain ⟨hr, d, hd, hn⟩ := Nat.find_spec hex
      have hf (t : ℕ) (ht : r ≤ t) (ht' : t < Nat.find hex) (v : p.map.Dart) (hv : v ∈ b) :
          A.next p.map (A.explore p.map t) ≠ some v :=
        fun h => (not_lt_of_ge (Nat.find_min' hex ⟨ht, v, hv, h⟩)) ht'
      exact ⟨Nat.find hex, r, b, d, mem_holes_of_unpeeled A p.map hr hb hf,
        point_mem_of_distSeq_some hA p k hs, rfl, hr, hn, hd, hf⟩

/-- On a finite completion, perimeter zero is absorbing for the
pointed watch, including a split with no marked daughter. -/
theorem perimPointed_zero_of_le {A : EdgePeelingAlgorithm} (p : PMap) [Finite p.map.Dart]
    {i j : ℕ} (hij : i ≤ j) (hi : A.perimPointed p i = 0) : A.perimPointed p j = 0 := by
  let pick := EdgePeelingAlgorithm.pickPointed p.map.toRootedMap p.pt
  have hn : (A.distSeq p.map pick i).2 = none := by
    cases hs : A.distSeq p.map pick i with
    | mk r o =>
      cases o with
      | none => rfl
      | some b =>
        have hb := distSeq_some_mem_holes A p.map pick (fun h => List.mem_of_find?_eq_some h) i hs
        have hp := hole_halfPerimeter_pos
          (frontier_of_reachable (perimeter_pos p.map) (explore_reachable A p.map r)) hb
        change ((A.distSeq p.map pick i).2.map List.length).getD 0 / 2 = 0 at hi
        rw [hs] at hi
        exact (hp.ne' hi).elim
  have he := distSeq_none_of_le A p.map pick hij hn
  change ((A.distSeq p.map pick j).2.map List.length).getD 0 / 2 = 0
  rw [he]
  simp

/-- A pointed watch prefix is a full chain as soon as the continuation
bound is established. Here the sample-space σ-algebra is discrete. -/
theorem isChain_perimPointed_of_prefix_le
    {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hLocal : ∀ (k : ℕ) (x : ℕ → ℕ) (y : ℕ),
      pointedBoltzmannLaw q ℓ {u | (∀ r ≤ k, A.perimPointed u r = x r) ∧ A.perimPointed u (k + 1) = y} ≤
        pointedBoltzmannLaw q ℓ {u | ∀ r ≤ k, A.perimPointed u r = x r} *
          perimeterAtom .pointed q γ (x k) y) :
    SelfSimilarMarkovChains.IsChain (perimeterKernel hq .pointed) (Nat.succPNat ℓ)
      (fun k u => Nat.succPNat (A.perimPointed u k)) (pointedBoltzmannLaw q ℓ) := by
  let : IsProbabilityMeasure (pointedBoltzmannLaw q ℓ) :=
    N12.pointedBoltzmannLaw_prob q hℓ (N12.partWpt_pos hq hℓ) (N12.partWpt_finite hq hℓ)
  refine isChain_of_prefix_le (fun _ => measurable_from_top) ?_ ?_
  · filter_upwards [ae_perimeter_pointedBoltzmann q ℓ] with u hu
    change Nat.succPNat (A.distHalfPerim u.map _ 0) = _
    rw [distHalfPerim_zero, hu]
    congr 1
    omega
  · intro k x y
    have hstate (k : ℕ) (n : ℕ+) : Nat.succPNat k = n ↔ k = (n : ℕ) - 1 := by
      have hn := n.pos
      constructor
      · intro he
        have hcast : k + 1 = (n : ℕ) := congrArg Subtype.val he
        omega
      · intro he
        apply Subtype.ext
        change k + 1 = (n : ℕ)
        omega
    simpa only [hstate, perimeterKernel_apply, shiftedPerimeterAtom] using
      hLocal k (fun i => (x i : ℕ) - 1) ((y : ℕ) - 1)

end GrowthFragmentationMartingales.P66
