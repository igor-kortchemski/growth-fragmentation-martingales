/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.InfiniteNormalization

@[expose] public section

open Set Function MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.P63

variable (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart] (n : ℕ)

/-- A finite class in each hole, obtained by cutting the reference map. -/
noncomputable def referenceTuple : FillingTuple (m := m) A n :=
  fun i => cutClass (frontier_of_reachable (perimeter_pos m) (explore_reachable A m n))
    (List.getElem_mem i.isLt)

/-- The side fillings, padded at the marked slot by the reference class.
The padding makes the side tuples a dependent product indexed by the holes. -/
abbrev SideFillingTuple (j : Fin (A.explore m n).holes.length) :=
  (i : Fin (A.explore m n).holes.length) →
    {a : allMapClasses ((A.explore m n).holes[i].length / 2) //
      i = j → a = referenceTuple (m := m) A n i}

instance countable_sideFillingTuple (j : Fin (A.explore m n).holes.length) :
    Countable (SideFillingTuple (m := m) A n j) := by
  let : ∀ i : Fin (A.explore m n).holes.length, Countable
      (allMapClasses ((A.explore m n).holes[i].length / 2)) := fun i => countable_allMapClasses _
  infer_instance

abbrev sideTuple (j : Fin (A.explore m n).holes.length) (z : SideFillingTuple A n j) :
    FillingTuple (m := m) A n := fun i => (z i).val

/-- Admissible side tuples for a prescribed rectangle of filling events. -/
abbrev SideTests (j : Fin (A.explore m n).holes.length) (B : ℕ → Set BMap) :=
  {z : SideFillingTuple A n j //
    ∀ i, i ≠ j → Quotient.out ((z i).val.val) ∈ B i}

theorem finiteBoltzmann_univ {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {k : ℕ} (hk : 0 < k) : boltzmannLaw q k univ = 1 := by
  rw [boltzmannLaw_apply q k (S := univ) MeasurableSet.univ]
  change ((∑' x : (univ : Set (allMapClasses k)), (Quotient.out x.val.val).weight q) /
    partWfull q k) = 1
  have he : (∑' x : (univ : Set (allMapClasses k)), (Quotient.out x.val.val).weight q) =
      partWfull q k :=
    ((Equiv.Set.univ (allMapClasses k)).tsum_eq (fun x => (Quotient.out x.val).weight q)).trans
      (partWfull_eq_tsum q hk).symm
  rw [he, ENNReal.div_self (partWfull_pos hq hk).ne' (partWfull_ne_top hq hk)]

/-- Summing the side-filling weights of a rectangle factors coordinatewise. -/
theorem tsum_sideFilling_weights {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (j : Fin (A.explore m n).holes.length) (B : ℕ → Set BMap) (hB : ∀ i, MeasurableSet (B i)) :
    (∑' z : SideTests (m := m) A n j B,
      ∏ i ∈ Finset.univ.erase j, (Quotient.out (z.val i).val.val).weight q) =
        ∏ i : Fin (A.explore m n).holes.length, if i = j then 1 else
          partWfull q ((A.explore m n).holes[i].length / 2) *
            boltzmannLaw q ((A.explore m n).holes[i].length / 2) (B i) := by
  let e := A.explore m n
  let L (i : Fin e.holes.length) := e.holes[i].length / 2
  let C (i : Fin e.holes.length) :=
    {a : allMapClasses (L i) // i = j → a = referenceTuple (m := m) A n i}
  let T (i : Fin e.holes.length) :=
    {a : C i // i ≠ j → Quotient.out a.val.val ∈ B i}
  let E : SideTests (m := m) A n j B ≃ ((i : Fin e.holes.length) → T i) :=
    { toFun := fun z i => ⟨z.val i, z.property i⟩
      invFun := fun z => ⟨fun i => (z i).val, fun i => (z i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let w (i : Fin e.holes.length) (a : T i) : ℝ≥0∞ :=
    if i = j then 1 else (Quotient.out a.val.val.val).weight q
  have hprod (z : SideTests (m := m) A n j B) :
      (∏ i ∈ Finset.univ.erase j, (Quotient.out (z.val i).val.val).weight q) =
        ∏ i, w i (E z i) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => w i (E z i)) (Finset.mem_univ j)]
    have he : w j (E z j) = 1 := ite_eq_left rfl
    rw [he, one_mul]
    apply Finset.prod_congr rfl
    intro i hi
    have hh : i ≠ j := (Finset.mem_erase.mp hi).1
    exact (ite_eq_right hh).symm
  simp only [hprod]
  rw [E.tsum_eq (fun z => ∏ i, w i (z i)), tsum_fin_product w]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i = j
  · subst i
    let a : T j := ⟨⟨referenceTuple (m := m) A n j, fun _ => rfl⟩, fun h => (h rfl).elim⟩
    let : Unique (T j) := ⟨⟨a⟩, fun b => Subtype.ext (Subtype.ext (b.val.property rfl))⟩
    simp only [w, ite_true, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  · have hL : 0 < L i := hole_halfPerimeter_pos
      (frontier_of_reachable (perimeter_pos m) (explore_reachable A m n))
      (List.getElem_mem i.isLt)
    let G : T i ≃ {a : allMapClasses (L i) // Quotient.out a.val ∈ B i} :=
      { toFun := fun a => ⟨a.val.val, a.property hi⟩
        invFun := fun a => ⟨⟨a.val, fun he => (hi he).elim⟩, fun _ => a.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hh (a : T i) : w i a = (Quotient.out (G a).val.val).weight q := ite_eq_right hi
    simp only [hh, hi, ite_false]
    rw [G.tsum_eq (fun a => (Quotient.out a.val.val).weight q),
      boltzmannLaw_apply q (L i) (hB i)]
    exact (ENNReal.mul_div_cancel (partWfull_pos hq hL).ne' (partWfull_ne_top hq hL)).symm

end GrowthFragmentationMartingales.P63
