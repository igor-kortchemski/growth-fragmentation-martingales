/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.FixedFillingEvents

@[expose] public section

open Set Function MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.P63

variable (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart] (n ℓ : ℕ)

/-- Representatives of an ordered tuple of finite filling classes,
with an arbitrary default beyond the hole list. -/
noncomputable def tupleRep (y : FillingTuple (m := m) A n) (i : ℕ) : BMap :=
  if hi : i < (A.explore m n).holes.length then Quotient.out (y ⟨i, hi⟩).val else m

omit [Finite m.Dart] in
theorem tupleRep_fin (y : FillingTuple (m := m) A n) (i : Fin (A.explore m n).holes.length) :
    tupleRep A n y i = Quotient.out (y i).val := by
  rw [tupleRep, dite_eq_left i.isLt]

theorem tupleRep_finite (y : FillingTuple (m := m) A n) (i : ℕ) :
    Finite (tupleRep A n y i).Dart := by
  unfold tupleRep
  split
  · exact allMapClasses_out_finite _
  · infer_instance

omit [Finite m.Dart] in
private theorem fixedFillingEvent_eq (J : Set ℕ) (D : ℕ → BMap) :
    FixedFillingEvent A m n J D = {u | (A.explore m n).Same (A.explore u n) ∧
      HolesFilledIn (A.explore u n) (fun i => {v | (D i).Iso v}) J} := by
  ext u
  change (_ ∧ _) ↔ (_ ∧ _)
  apply and_congr_right
  intro _
  constructor
  · intro h i c hi hc
    exact ⟨D i, BMap.isoSetoid.refl _, h i c hi hc⟩
  · intro h i c hi hc
    obtain ⟨v, hv, hfill⟩ := h i c hi hc
    obtain ⟨F⟩ := nonempty_mapIso hv
    exact filling_of_sourceIso F hfill

private theorem mem_fixedFillingEvent_iff {u : BMap} {y : FillingTuple (m := m) A n}
    (hy : Fits A n u y) (z : FillingTuple (m := m) A n) (j : Fin (A.explore m n).holes.length) :
    u ∈ FixedFillingEvent A m n {j.val} (tupleRep A n z) ↔
      ∀ i, i ≠ j → y i = z i := by
  let B (i : ℕ) : Set BMap := {v | (tupleRep A n z i).Iso v}
  have hm (i : ℕ) : MeasurableSet (B i) := by
    let : Finite (tupleRep A n z i).Dart := tupleRep_finite A n z i
    exact measurable_finiteIsoClass _
  have hx : (A.explore m n).Same (A.explore u n) := ⟨hy.choose, hy.choose_spec.1⟩
  rw [fixedFillingEvent_eq, Set.mem_ofPred, and_iff_right hx, holesFilledIn_iff A n hy B hm]
  apply forall_congr'
  intro i
  have H : i.val ∉ ({j.val} : Set ℕ) ↔ i ≠ j := by simp [Fin.ext_iff]
  rw [H]
  apply imp_congr_right
  intro _
  change (tupleRep A n z i).Iso (Quotient.out (y i).val) ↔ y i = z i
  rw [tupleRep_fin]
  constructor
  · intro h
    apply Subtype.ext
    exact (Quotient.out_eq (y i).val).symm.trans
      ((Quotient.sound h).symm.trans (Quotient.out_eq (z i).val))
  · intro h
    rw [h]
    exact BMap.isoSetoid.refl _

/-- The nonvarying contribution to the vertex count for a fixed choice
of all but one filling. -/
noncomputable def fixedFillingSize (z : FillingTuple (m := m) A n)
    (j : Fin (A.explore m n).holes.length) : ℕ :=
  internalVertices (A.explore m n) +
    ∑ i ∈ Finset.univ.erase j, Nat.card (Quotient.out (z i).val).Vertex

/-- Once all other fillings and the total size are fixed, completing the
exploration is equivalent to choosing a class for the marked hole. -/
theorem exists_sizedFixedFillingEquiv (q : ℕ → ℝ≥0) (hp : m.perimeter = 2 * ℓ)
    (z : FillingTuple (m := m) A n) (j : Fin (A.explore m n).holes.length)
    (N : ℕ) (hN : fixedFillingSize A n z j ≤ N) :
    ∃ G : {x : mapClasses ℓ N //
        Quotient.out x.val ∈ FixedFillingEvent A m n {j.val} (tupleRep A n z)} ≃
        mapClasses ((A.explore m n).holes[j].length / 2) (N - fixedFillingSize A n z j),
      ∀ x, (Quotient.out x.val.val).weight q =
        tildeWeight q (A.explore m n) * ((Quotient.out (G x).val).weight q *
          ∏ i ∈ Finset.univ.erase j, (Quotient.out (z i).val).weight q) ∧
        ∃ c, (A.explore (Quotient.out x.val.val) n).holes[j.val]? = some c ∧
          IsFilling c (Quotient.out (G x).val).toRootedMap := by
  let e := A.explore m n
  let L (i : Fin e.holes.length) := e.holes[i].length / 2
  let b := fixedFillingSize A n z j
  let S := FixedFillingEvent A m n {j.val} (tupleRep A n z)
  let C := {x : mapClasses ℓ N // Quotient.out x.val ∈ S}
  let E := fillingEquiv A n ℓ hp
  let P (x : C) : FiniteFibre (m := m) A n ℓ :=
    ⟨sizedToAll ℓ N x.val, x.property.1⟩
  have hy (x : C) : Fits A n (Quotient.out x.val.val) (E (P x)) :=
    tupleOf_fits A n ℓ (P x)
  have he (x : C) (i : Fin e.holes.length) (hi : i ≠ j) : E (P x) i = z i :=
    (mem_fixedFillingEvent_iff A n (hy x) z j).mp x.property i hi
  have hcard (y : FillingTuple (m := m) A n) (hy : ∀ i, i ≠ j → y i = z i) :
      internalVertices e + ∑ i, Nat.card (Quotient.out (y i).val).Vertex =
        b + Nat.card (Quotient.out (y j).val).Vertex := by
    have H := Finset.sum_erase_add Finset.univ (fun i : Fin e.holes.length =>
      Nat.card (Quotient.out (y i).val).Vertex) (Finset.mem_univ j)
    rw [← H]
    change internalVertices e + (_ + _) = (internalVertices e + _) + _
    rw [← Nat.add_assoc]
    congr 2
    exact Finset.sum_congr rfl fun i hi => by rw [hy i (Finset.mem_erase.mp hi).1]
  let F (x : C) : mapClasses (L j) (N - b) := by
    let y := E (P x)
    refine ⟨(y j).val, ?_⟩
    let w := Quotient.out (y j).val
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (y j).property
    obtain ⟨hf, hp', _⟩ := P61.mapClass_out_constraints ⟨(y j).val, hk⟩
    have hx : Nat.card (Quotient.out x.val.val).Vertex = N := (P61.mapClass_out_constraints x.val).2.2
    have hV : N = b + Nat.card w.Vertex :=
      hx.symm.trans ((fillingEquiv_vertex_count A n ℓ hp (P x)).trans (hcard y (he x)))
    exact ⟨w, ⟨hf, hp', by omega⟩, Quotient.out_eq _⟩
  have hF : Bijective F := by
    constructor
    · intro x x' hxx
      have hh : E (P x) = E (P x') := by
        funext i
        by_cases hi : i = j
        · subst i
          exact Subtype.ext (congrArg (fun w : mapClasses (L j) (N - b) => w.val) hxx)
        · rw [he x i hi, he x' i hi]
      have h := E.injective hh
      exact Subtype.ext (Subtype.ext (congrArg (fun x : FiniteFibre (m := m) A n ℓ => x.val.val) h))
    · intro a
      let y : FillingTuple (m := m) A n := Function.update z j (sizedToAll (L j) (N - b) a)
      let x := E.symm y
      let u := Quotient.out x.val.val
      have hy : ∀ i, i ≠ j → y i = z i := fun i hi => Function.update_of_ne hi _ _
      have hE : E x = y := E.apply_symm_apply _
      have hx : Fits A n u y := hE ▸ tupleOf_fits A n ℓ x
      have hu : u ∈ S := (mem_fixedFillingEvent_iff A n hx z j).mpr hy
      have hV : Nat.card u.Vertex = N := by
        have h1 := fillingEquiv_vertex_count A n ℓ hp x
        rw [hE, hcard y hy] at h1
        have h2 : y j = sizedToAll (L j) (N - b) a := Function.update_self j _ z
        have h3 := (P61.mapClass_out_constraints a).2.2
        rw [h2] at h1
        exact h1.trans (by change b + Nat.card (Quotient.out a.val).Vertex = N; omega)
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp x.val.property
      obtain ⟨hf, hu', _⟩ := P61.mapClass_out_constraints ⟨x.val.val, hk⟩
      let x' : C := ⟨⟨x.val.val, u, ⟨hf, hu', hV⟩, Quotient.out_eq _⟩, hu⟩
      refine ⟨x', Subtype.ext ?_⟩
      have hh : P x' = x := Subtype.ext (Subtype.ext rfl)
      change ((E (P x')) j).val = a.val
      rw [hh, hE]
      exact congrArg (fun z : allMapClasses (L j) => z.val) (Function.update_self j _ z)
  let G := Equiv.ofBijective F hF
  have hw (x : C) : (Quotient.out x.val.val).weight q =
      tildeWeight q e * ((Quotient.out (G x).val).weight q *
        ∏ i ∈ Finset.univ.erase j, (Quotient.out (z i).val).weight q) := by
    have H := fillingEquiv_weight A n ℓ q hp (P x)
    change (Quotient.out x.val.val).weight q =
      tildeWeight q e * ∏ i, (Quotient.out ((E (P x)) i).val).weight q at H
    rw [H, ← Finset.mul_prod_erase Finset.univ
      (fun i => (Quotient.out ((E (P x)) i).val).weight q) (Finset.mem_univ j)]
    apply congrArg (fun a => tildeWeight q e * ((Quotient.out (G x).val).weight q * a))
    exact Finset.prod_congr rfl fun i hi => by rw [he x i (Finset.mem_erase.mp hi).1]
  refine ⟨G, fun x => ⟨hw x, ?_⟩⟩
  obtain ⟨f, hf, H⟩ := hy x
  let J := holeIndex ⟨f, hf⟩
  have heq : (A.explore (Quotient.out x.val.val) n).holes[J j] =
      e.holes[j].map (across f) := holeIndex_get hf j
  refine ⟨(A.explore (Quotient.out x.val.val) n).holes[J j],
    List.getElem?_eq_getElem (J j).isLt, ?_⟩
  rw [heq]
  exact H j

/-- With all other fillings prescribed, the size law contains one
partition coefficient at the remaining size. -/
theorem boltzmannSized_fixedFillingEvent (q : ℕ → ℝ≥0) (hp : m.perimeter = 2 * ℓ)
    (z : FillingTuple (m := m) A n) (j : Fin (A.explore m n).holes.length)
    (N : ℕ) (hN : fixedFillingSize A n z j ≤ N) :
    boltzmannSized q ℓ N (FixedFillingEvent A m n {j.val} (tupleRep A n z)) =
      tildeWeight q (A.explore m n) / partW q ℓ N *
        (partW q ((A.explore m n).holes[j].length / 2) (N - fixedFillingSize A n z j) *
          ∏ i ∈ Finset.univ.erase j, (Quotient.out (z i).val).weight q) := by

  let e := A.explore m n
  let L (i : Fin e.holes.length) := e.holes[i].length / 2
  let b := fixedFillingSize A n z j
  let S := FixedFillingEvent A m n {j.val} (tupleRep A n z)
  let C := {x : mapClasses ℓ N // Quotient.out x.val ∈ S}
  obtain ⟨G, hw⟩ := exists_sizedFixedFillingEquiv A n ℓ q hp z j N hN
  have hS : FiniteIsoInvariant S := by
    change FiniteIsoInvariant (FixedFillingEvent A m n {j.val} (tupleRep A n z))
    rw [fixedFillingEvent_eq]
    exact joint_finiteIsoInvariant A n _ _
  rw [boltzmannSized_apply_finiteIsoInvariant q ℓ N hS]
  change (∑' x : C, (Quotient.out x.val.val).weight q) / _ = _
  simp only [fun x => (hw x).1, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  rw [G.tsum_eq (fun a => (Quotient.out a.val).weight q)]
  change (tildeWeight q e * (partW q (L j) (N - b) * _)) / partW q ℓ N = _
  simp only [div_eq_mul_inv]
  ac_rfl

end GrowthFragmentationMartingales.P63
