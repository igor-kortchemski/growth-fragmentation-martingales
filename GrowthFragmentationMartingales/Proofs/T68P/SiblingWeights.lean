/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P64.FibreVolume
public import GrowthFragmentationMartingales.Proofs.P63.PointedConditional

/-!
Use the finite filling equivalence to write the volume-weighted conditional
expectation of a joined sibling test. The internal vertices multiply the
ordinary test and each filling vertex contribution gives a product with
one pointed factor.
-/

public section

open MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.T68P

open P63

private theorem tsum_marked_product_test {k : ℕ} {S : Fin k → Type*}
    (w z v : ∀ i, S i → ℝ≥0∞) (r : Fin k → ℝ≥0∞)
    (hr : ∀ j a, r j * z j a = v j a * w j a)
    (b : ℝ≥0∞) (F : ((i : Fin k) → S i) → ℝ≥0∞) :
    (∑' y, F y * ((b + ∑ j, v j (y j)) * ∏ i, w i (y i))) =
      b * (∑' y, F y * ∏ i, w i (y i)) +
        ∑ j, r j * ∑' y, F y * ∏ i, if i = j then z i (y i) else w i (y i) := by
  classical
  have he (y : (i : Fin k) → S i) (j : Fin k) :
      r j * (∏ i, if i = j then z i (y i) else w i (y i)) =
        v j (y j) * ∏ i, w i (y i) := by
    rw [mul_prod_eq_prod_mul_at j, mul_prod_eq_prod_mul_at j]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : i = j
    · subst i
      simpa only [ite_true] using hr j (y j)
    · simp [h]
  calc
    _ = ∑' y, (b * (F y * ∏ i, w i (y i)) +
        ∑ j, r j * (F y * ∏ i, if i = j then z i (y i) else w i (y i))) := by
      apply tsum_congr
      intro y
      rw [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
      congr 1
      · ac_rfl
      · apply Finset.sum_congr rfl
        intro j _
        rw [mul_left_comm (r j), he]
    _ = _ := by
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
      congr 1
      let B (j : Fin k) (y : (i : Fin k) → S i) :=
        r j * (F y * ∏ i, if i = j then z i (y i) else w i (y i))
      calc
        _ = ∑' y, ∑' j, B j y := tsum_congr fun y => (tsum_fintype (L := .unconditional _)
          (f := fun j => B j y)).symm
        _ = ∑' j, ∑' y, B j y := ENNReal.tsum_comm
        _ = _ := by simp only [tsum_fintype, B, ENNReal.tsum_mul_left]

/-- On a finite exploration fibre, the normalized volume-weighted sibling
test equals the revealed-vertex term plus the sum of singly pointed tests.
The countable sums use the class probabilities of the independent fillings. -/
theorem sibling_test_volume_bias {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (A : EdgePeelingAlgorithm)
    {m : BMap} [Finite m.Dart] {ℓ n : ℕ} (hp : m.perimeter = 2 * ℓ)
    (F : FillingTuple (m := m) A n → ℝ≥0∞) :
    let e := A.explore m n
    let L (i : Fin e.holes.length) := e.holes[i].length / 2
    let w (i : Fin e.holes.length) (a : allMapClasses (L i)) :=
      (Quotient.out a.val).weight q / partWfull q (L i)
    let z (i : Fin e.holes.length) (a : allMapClasses (L i)) :=
      (Nat.card (Quotient.out a.val).Vertex : ℝ≥0∞) *
        (Quotient.out a.val).weight q / partWpt q (L i)
    let E := fillingEquiv A n ℓ hp
    let D := ENNReal.ofReal (fDown q γ ℓ)
    (∑' x : FiniteFibre (m := m) A n ℓ, F (E x) *
        ((Nat.card (Quotient.out x.val.val).Vertex : ℝ≥0∞) / D) * ∏ i, w i (E x i)) =
      (internalVertices e : ℝ≥0∞) / D * (∑' y, F y * ∏ i, w i (y i)) +
        ∑ j, ENNReal.ofReal (fDown q γ (L j)) / D *
          ∑' y, F y * ∏ i, if i = j then z i (y i) else w i (y i) := by
  classical
  intro e L w z E D
  let v (i : Fin e.holes.length) (a : allMapClasses (L i)) : ℝ≥0∞ :=
    Nat.card (Quotient.out a.val).Vertex
  let r (i : Fin e.holes.length) := ENNReal.ofReal (fDown q γ (L i))
  have hfront := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
  have hL (i : Fin e.holes.length) : 0 < L i := hole_halfPerimeter_pos hfront (List.getElem_mem i.isLt)
  have hr (j : Fin e.holes.length) (a : allMapClasses (L j)) : r j * z j a = v j a * w j a := by
    dsimp only [r, z, v, w]
    rw [ofReal_fDown_eq hq (hL j)]
    simp only [div_eq_mul_inv]
    calc
      _ = ((Nat.card (Quotient.out a.val).Vertex : ℝ≥0∞) *
          ((Quotient.out a.val).weight q * (partWfull q (L j))⁻¹)) *
          (partWpt q (L j) * (partWpt q (L j))⁻¹) := by ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel (partWpt_pos hq (hL j)).ne'
        (partWpt_ne_top hq (hL j)), mul_one]
  let b := (internalVertices e : ℝ≥0∞)
  let H (y : FillingTuple (m := m) A n) :=
    F y * ((b + ∑ i, v i (y i)) * ∏ i, w i (y i))
  calc
    _ = D⁻¹ * ∑' x : FiniteFibre (m := m) A n ℓ, H (E x) := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro x
      rw [fillingEquiv_vertex_count A n ℓ hp x, Nat.cast_add, Nat.cast_sum]
      dsimp only [H, b, v, E]
      simp only [div_eq_mul_inv]
      ac_rfl

    _ = D⁻¹ * (b * (∑' y, F y * ∏ i, w i (y i)) +
        ∑ j, r j * ∑' y, F y * ∏ i, if i = j then z i (y i) else w i (y i)) := by
      rw [E.tsum_eq H]
      congr 1
      exact tsum_marked_product_test w z v r hr b F
    _ = _ := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      · simp only [div_eq_mul_inv, b]
        ac_rfl
      · apply Finset.sum_congr rfl
        intro j _
        simp only [div_eq_mul_inv, r]
        ac_rfl

/-- The singly pointed filling term on a fixed exploration history
has coefficient equal to its normalized expected vertex count
times the ordinary mass of the history. -/
theorem measure_pointed_filling_eq_ordinary_history_mul_weight
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart] {ℓ n : ℕ}
    (hp : m.perimeter = 2 * ℓ) (B : ℕ → Set BMap)
    (hB : ∀ i, MeasurableSet (B i)) (B' : Set PMap) (hB' : PMap.IsIsoInvariant B')
    (j : Fin (A.explore m n).holes.length) :
    let e := A.explore m n
    let L (i : Fin e.holes.length) := e.holes[i].length / 2
    pointedBoltzmannLaw q ℓ {u | e.Same (A.explore u.map n) ∧
      PointedInHole A n j B' u ∧ HolesFilledIn (A.explore u.map n) B {j.val}} =
      boltzmannLaw q ℓ {u | e.Same (A.explore u n)} *
        ENNReal.ofReal (fDown q γ (L j) / fDown q γ ℓ) *
        pointedBoltzmannLaw q (L j) B' *
        ∏ i : Fin e.holes.length, if i = j then 1 else boltzmannLaw q (L i) (B i) := by
  intro e L
  have hℓ : 0 < ℓ := by have := perimeter_pos m; omega
  have F := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
  have hL (i : Fin e.holes.length) : 0 < L i := hole_halfPerimeter_pos F (List.getElem_mem i.isLt)
  have hsum : 0 < ∑ i, fDown q γ (L i) :=
    Finset.sum_pos' (fun i _ => (fDown_pos hq (hL i)).le)
      ⟨j, Finset.mem_univ _, fDown_pos hq (hL j)⟩
  let Z := ENNReal.ofReal (∑ i, fDown q γ (L i))
  let X := tildeWeight q e
  let W := ∏ i, partWfull q (L i)
  have hZ : (∑ i, ENNReal.ofReal (fDown q γ (L i))) = Z :=
    (ENNReal.ofReal_sum_of_nonneg fun i _ => (fDown_pos hq (hL i)).le).symm
  have hcoef :
      (X / partWpt q ℓ * (Z * W)) * (ENNReal.ofReal (fDown q γ (L j)) / Z) =
        (X / partWfull q ℓ * W) *
          (ENNReal.ofReal (fDown q γ (L j)) / ENNReal.ofReal (fDown q γ ℓ)) := by
    have hZ0 : Z ≠ 0 := (ENNReal.ofReal_pos.mpr hsum).ne'
    have hZD : Z ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [ofReal_fDown_eq hq hℓ]
    have hl := ENNReal.mul_inv_cancel (partWfull_pos hq hℓ).ne' (partWfull_ne_top hq hℓ)
    have H : ENNReal.ofReal (fDown q γ (L j)) / (partWpt q ℓ / partWfull q ℓ) =
        ENNReal.ofReal (fDown q γ (L j)) * (partWfull q ℓ / partWpt q ℓ) := by
      rw [div_eq_mul_inv, ENNReal.inv_div (Or.inl (partWfull_ne_top hq hℓ))
        (Or.inl (partWfull_pos hq hℓ).ne')]
    rw [H]
    simp only [div_eq_mul_inv]
    calc
      _ = ((Z * Z⁻¹) * (X * W)) *
          ((partWpt q ℓ)⁻¹ * ENNReal.ofReal (fDown q γ (L j))) := by ac_rfl
      _ = ((partWfull q ℓ * (partWfull q ℓ)⁻¹) * (X * W)) *
          ((partWpt q ℓ)⁻¹ * ENNReal.ofReal (fDown q γ (L j))) := by
        rw [ENNReal.mul_inv_cancel hZ0 hZD, hl]
      _ = _ := by ac_rfl
  rw [pointedBoltzmannLaw_explore_fillings hq A n ℓ hp B hB B' hB' j,
    pointedBoltzmannLaw_explore_exterior_weight A n ℓ hq hp, boltzmannLaw_explore A n ℓ q hp,
    ENNReal.ofReal_div_of_pos hsum, ENNReal.ofReal_div_of_pos (fDown_pos hq hℓ), hZ]
  exact congrArg (fun z => z * pointedBoltzmannLaw q (L j) B' *
    ∏ i : Fin e.holes.length, if i = j then 1 else boltzmannLaw q (L i) (B i)) hcoef

end GrowthFragmentationMartingales.T68P
