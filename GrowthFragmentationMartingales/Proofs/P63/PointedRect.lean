/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.PointedGeometry
public import GrowthFragmentationMartingales.Proofs.P63.PointedLaw

@[expose] public section

open Set Function MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.P63

variable (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart] (n ℓ : ℕ)

noncomputable def pointedClassWeight (q : ℕ → ℝ≥0) (B : Set PMap) {k : ℕ}
    (a : allMapClasses k) : ℝ≥0∞ :=
  ∑' _ : {x : (Quotient.out a.val).Vertex // ⟨Quotient.out a.val, x⟩ ∈ B},
    (Quotient.out a.val).weight q

/-- The pointed exploration mass outside the internal vertices is the sum
of the contributions of each filling vertex. -/
theorem pointedBoltzmannLaw_explore_exterior_weight {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (hp : m.perimeter = 2 * ℓ) :
    pointedBoltzmannLaw q ℓ {p | (A.explore m n).Same (A.explore p.map n) ∧
        p.pt ∉ internalVertexSet (A.explore p.map n)} =
      tildeWeight q (A.explore m n) / partWpt q ℓ *
        ((∑ i : Fin (A.explore m n).holes.length,
          ENNReal.ofReal (fDown q γ ((A.explore m n).holes[i].length / 2))) *
          ∏ i : Fin (A.explore m n).holes.length, partWfull q ((A.explore m n).holes[i].length / 2)) := by
  let e := A.explore m n
  let L (i : Fin e.holes.length) := e.holes[i].length / 2
  let E := fillingEquiv A n ℓ hp
  let S : Set BMap := {u | e.Same (A.explore u n)}
  let T : Set PMap := {p | p.pt ∉ internalVertexSet (A.explore p.map n)}
  let w (i : Fin e.holes.length) (a : allMapClasses (L i)) := (Quotient.out a.val).weight q
  let v (i : Fin e.holes.length) (a : allMapClasses (L i)) : ℝ≥0∞ :=
    Nat.card (Quotient.out a.val).Vertex
  let r (i : Fin e.holes.length) := ENNReal.ofReal (fDown q γ (L i))
  have h := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
  have hL (i : Fin e.holes.length) : 0 < L i := hole_halfPerimeter_pos h (List.getElem_mem i.isLt)
  have hw (i : Fin e.holes.length) : (∑' a, w i a) = partWfull q (L i) :=
    (partWfull_eq_tsum q (hL i)).symm
  have hr (i : Fin e.holes.length) : (∑' a, v i a * w i a) = r i * (∑' a, w i a) := by
    change (∑' a, v i a * w i a) = ENNReal.ofReal (fDown q γ (L i)) * _
    rw [← partWpt_eq_tsum q (hL i), ofReal_fDown_eq hq (hL i), hw,
      ENNReal.div_mul_cancel (partWfull_pos hq (hL i)).ne' (partWfull_ne_top hq (hL i))]
  have he (x : FiniteFibre (m := m) A n ℓ) :
      (∑' _ : {a : (Quotient.out x.val.val).Vertex // ⟨Quotient.out x.val.val, a⟩ ∈ T},
        (Quotient.out x.val.val).weight q) =
      tildeWeight q e * ((∑ i, v i (E x i)) * ∏ i, w i (E x i)) := by
    let u := Quotient.out x.val.val
    let : Finite u.Dart := allMapClasses_out_finite x.val
    have hx : Fits A n u (E x) := tupleOf_fits A n ℓ x
    obtain ⟨V, _⟩ := exists_pointed_fibre A n hx
    let : ∀ i, Finite (Quotient.out ((E x) i).val).Dart :=
      fun i => allMapClasses_out_finite (E x i)
    let : ∀ i, Finite (Quotient.out ((E x) i).val).Vertex :=
      fun _ => inferInstanceAs (Finite (Quotient _))
    let : Fintype (Σ i, (Quotient.out ((E x) i).val).Vertex) := Fintype.ofFinite _
    change (∑' _ : {a : u.Vertex // a ∉ internalVertexSet (A.explore u n)}, u.weight q) = _
    rw [← V.tsum_eq (fun _ => u.weight q), tsum_fintype, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_sigma, Nat.cast_sum]
    have hwx : u.weight q = tildeWeight q e * ∏ i, w i (E x i) :=
      fillingEquiv_weight A n ℓ q hp x
    change (∑ i, v i (E x i)) * u.weight q = _
    rw [hwx]
    ac_rfl
  change pointedBoltzmannLaw q ℓ {p | p.map ∈ S ∧ p ∈ T} = _
  rw [pointedBoltzmannLaw_apply_fibre]
  change (∑' x : FiniteFibre (m := m) A n ℓ, _) / _ = _
  simp only [he, ENNReal.tsum_mul_left]
  rw [E.tsum_eq (fun y => (∑ i, v i (y i)) * ∏ i, w i (y i))]
  have H := tsum_fin_product_add_marks w v 0 r hr
  simp only [zero_add] at H
  rw [H]
  simp only [hw, div_eq_mul_inv]
  ac_rfl

/-- Unnormalized class weights for a rectangle with one marked filling. -/
theorem pointedBoltzmannLaw_explore_fillings_weight (q : ℕ → ℝ≥0) (hp : m.perimeter = 2 * ℓ)
    (B : ℕ → Set BMap) (hB : ∀ i, MeasurableSet (B i)) (B' : Set PMap)
    (hB' : PMap.IsIsoInvariant B') (j : Fin (A.explore m n).holes.length) :
    pointedBoltzmannLaw q ℓ {p | (A.explore m n).Same (A.explore p.map n) ∧
        PointedInHole A n j B' p ∧ HolesFilledIn (A.explore p.map n) B {j.val}} =
      tildeWeight q (A.explore m n) / partWpt q ℓ *
        ∏ i : Fin (A.explore m n).holes.length,
          if i = j then ∑' a : allMapClasses ((A.explore m n).holes[i].length / 2),
            pointedClassWeight q B' a
          else ∑' a : {a : allMapClasses ((A.explore m n).holes[i].length / 2) //
            Quotient.out a.val ∈ B i}, (Quotient.out a.val.val).weight q := by
  let e := A.explore m n
  let L (i : Fin e.holes.length) := e.holes[i].length / 2
  let E := fillingEquiv A n ℓ hp
  let S : Set BMap := {u | e.Same (A.explore u n)}
  let T : Set PMap := {p | PointedInHole A n j B' p ∧ HolesFilledIn (A.explore p.map n) B {j.val}}
  let w (i : Fin e.holes.length) (a : allMapClasses (L i)) := (Quotient.out a.val).weight q
  let z (i : Fin e.holes.length) (a : allMapClasses (L i)) :=
    if i = j then pointedClassWeight q B' a else if Quotient.out a.val ∈ B i then w i a else 0
  have hx (x : FiniteFibre (m := m) A n ℓ) :
      (∑' _ : {a : (Quotient.out x.val.val).Vertex // ⟨Quotient.out x.val.val, a⟩ ∈ T},
        (Quotient.out x.val.val).weight q) =
      tildeWeight q e * ∏ i, z i (E x i) := by
    let u := Quotient.out x.val.val
    let : Finite u.Dart := allMapClasses_out_finite x.val
    have hy : Fits A n u (E x) := tupleOf_fits A n ℓ x
    have hh := holesFilledIn_iff A n hy B hB {j.val}
    by_cases H : HolesFilledIn (A.explore u n) B {j.val}
    · let V := pointedFillingFibreEquiv A n hy j B' hB'
      let V' : {a : u.Vertex // PointedInHole A n j B' ⟨u, a⟩} ≃
          {a : u.Vertex // (⟨u, a⟩ : PMap) ∈ T} :=
        Equiv.subtypeEquivRight (fun _ => (and_iff_left H).symm)
      rw [← (V.trans V').tsum_eq (fun _ => u.weight q)]
      have hw : u.weight q = tildeWeight q e * ∏ i, w i (E x i) :=
        fillingEquiv_weight A n ℓ q hp x
      have hf : (∏ i, w i (E x i)) = w j (E x j) * ∏ i ∈ Finset.univ.erase j, w i (E x i) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
      have hz : (∏ i, z i (E x i)) =
          pointedClassWeight q B' (E x j) * ∏ i ∈ Finset.univ.erase j, w i (E x i) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i => z i (E x i)) (Finset.mem_univ j)]
        have h0 : z j (E x j) = pointedClassWeight q B' (E x j) := by simp [z]
        rw [h0]
        apply congrArg (pointedClassWeight q B' (E x j) * ·)
        apply Finset.prod_congr rfl
        intro i hi
        have hij := (Finset.mem_erase.mp hi).1
        have hm := hh.mp H i (fun he => hij (Fin.ext (Set.mem_singleton_iff.mp he)))
        simp only [z, hij, ite_false, hm, ite_true]
      rw [hw, hf, hz, pointedClassWeight]
      simp only [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro _
      ac_rfl
    · have hnot : ¬ ∀ i : Fin e.holes.length, i.val ∉ ({j.val} : Set ℕ) →
          Quotient.out ((E x) i).val ∈ B i := fun h => H (hh.mpr h)
      push Not at hnot
      obtain ⟨i, hi, hBi⟩ := hnot
      have hij : i ≠ j := fun he => hi (he ▸ Set.mem_singleton j.val)
      have hz : z i (E x i) = 0 := by simp [z, hij, hBi]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]
      exact ENNReal.tsum_eq_zero.mpr fun a => (H a.property.2).elim
  change pointedBoltzmannLaw q ℓ {p | p.map ∈ S ∧ p ∈ T} = _
  rw [pointedBoltzmannLaw_apply_fibre]
  change (∑' x : FiniteFibre (m := m) A n ℓ, _) / _ = _
  simp only [hx, ENNReal.tsum_mul_left]
  rw [E.tsum_eq (fun y => ∏ i, z i (y i)), tsum_fin_product z]
  simp only [div_eq_mul_inv]
  rw [mul_right_comm]
  apply congrArg (tildeWeight q e * (partWpt q ℓ)⁻¹ * ·)
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i = j
  · subst i
    simp only [z, ite_true]
    rfl
  · simp only [z, hi, ite_false]
    let C : Set (allMapClasses (L i)) := {a | Quotient.out a.val ∈ B i}
    change _ = ∑' a : C, w i a.val
    rw [tsum_subtype C (w i)]
    apply tsum_congr
    intro a
    by_cases ha : a ∈ C
    · exact (ite_eq_left ha).trans (indicator_of_mem ha _).symm
    · exact (ite_eq_right ha).trans (indicator_of_notMem ha _).symm

end GrowthFragmentationMartingales.P63
