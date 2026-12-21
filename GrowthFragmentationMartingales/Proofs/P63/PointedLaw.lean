/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.PointedMass

@[expose] public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.P63

/-- A factor at one coordinate can be moved inside a product. -/
theorem mul_prod_eq_prod_mul_at {ι M : Type*} [Fintype ι] [CommMonoid M]
    (j : ι) (a : M) (b : ι → M) :
    a * (∏ i, b i) = ∏ i, (if i = j then a else 1) * b i := by
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp

private theorem tsum_fin_product_mark {k : ℕ} {α : Fin k → Type*}
    (w c : ∀ i, α i → ℝ≥0∞) (j : Fin k) (r : ℝ≥0∞)
    (hr : (∑' a : α j, c j a * w j a) = r * (∑' a : α j, w j a)) :
    (∑' x : (i : Fin k) → α i, c j (x j) * ∏ i, w i (x i)) =
      r * ∏ i, ∑' a : α i, w i a := by
  calc
    _ = ∑' x : (i : Fin k) → α i, ∏ i, (if i = j then c i (x i) else 1) * w i (x i) := by
      apply tsum_congr
      intro x
      rw [mul_prod_eq_prod_mul_at j]
      apply Finset.prod_congr rfl
      intro i _
      split_ifs with h
      · subst i; rfl
      · rfl
    _ = ∏ i, ∑' a : α i, (if i = j then c i a else 1) * w i a :=
      tsum_fin_product (α := α) (fun i a => (if i = j then c i a else 1) * w i a)
    _ = _ := by
      rw [mul_prod_eq_prod_mul_at j]
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : i = j
      · subst i; simpa only [ite_true] using hr
      · simp only [h, ite_false, one_mul]

theorem tsum_fin_product_add_marks {k : ℕ} {α : Fin k → Type*}
    (w c : ∀ i, α i → ℝ≥0∞) (b : ℝ≥0∞) (r : Fin k → ℝ≥0∞)
    (hr : ∀ j, (∑' a : α j, c j a * w j a) = r j * (∑' a : α j, w j a)) :
    (∑' x : (i : Fin k) → α i, (b + ∑ j, c j (x j)) * ∏ i, w i (x i)) =
      (b + ∑ j, r j) * ∏ i, ∑' a : α i, w i a := by
  simp only [add_mul, Finset.sum_mul, ENNReal.tsum_add, ENNReal.tsum_mul_left]
  rw [tsum_fin_product]
  apply congrArg (b * (∏ i, ∑' a : α i, w i a) + ·)
  calc
    _ = ∑' x : (i : Fin k) → α i, ∑' j : Fin k, c j (x j) * ∏ i, w i (x i) := by
      apply tsum_congr
      intro x
      rw [tsum_fintype]
    _ = _ := by
      rw [ENNReal.tsum_comm, tsum_fintype]
      exact Finset.sum_congr rfl fun j _ => tsum_fin_product_mark w c j (r j) (hr j)

private theorem div_ratio_mul_div {a b x y : ℝ≥0∞}
    (ha₀ : a ≠ 0) (ha : a ≠ ∞) (hb₀ : b ≠ 0) (hb : b ≠ ∞) :
    x / (a / b) * (y / b) = x * y / a := by
  simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inl ha₀) (Or.inl ha), inv_inv]
  calc
    _ = x * y * a⁻¹ * (b * b⁻¹) := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel hb₀ hb, mul_one]

/-- The pointed probability identity in eq:peellaw1. -/
theorem pointedBoltzmannLaw_explore {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart] (n ℓ : ℕ)
    (hp : m.perimeter = 2 * ℓ) :
    pointedBoltzmannLaw q ℓ {p | (A.explore m n).Same (A.explore p.map n)} =
      ENNReal.ofReal ((internalVertices (A.explore m n) +
        ∑ j : Fin (A.explore m n).holes.length, fDown q γ ((A.explore m n).holes[j].length / 2)) /
        fDown q γ ℓ) *
      boltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u n)} := by
  let e := A.explore m n
  let L (i : Fin e.holes.length) := e.holes[i].length / 2
  let E := fillingEquiv A n ℓ hp
  let w (i : Fin e.holes.length) (x : allMapClasses (L i)) := (Quotient.out x.val).weight q
  let v (i : Fin e.holes.length) (x : allMapClasses (L i)) : ℝ≥0∞ :=
    Nat.card (Quotient.out x.val).Vertex
  let r (i : Fin e.holes.length) := ENNReal.ofReal (fDown q γ (L i))
  have h := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
  have hL (i : Fin e.holes.length) : 0 < L i := hole_halfPerimeter_pos h (List.getElem_mem i.isLt)
  have hℓ : 0 < ℓ := by have := perimeter_pos m; omega
  have hw (i : Fin e.holes.length) : (∑' x, w i x) = partWfull q (L i) :=
    (partWfull_eq_tsum q (hL i)).symm
  have hr (i : Fin e.holes.length) : (∑' x, v i x * w i x) = r i * (∑' x, w i x) := by
    change (∑' x, v i x * w i x) = ENNReal.ofReal (fDown q γ (L i)) * _
    rw [← partWpt_eq_tsum q (hL i), ofReal_fDown_eq hq (hL i), hw,
      ENNReal.div_mul_cancel (partWfull_pos hq (hL i)).ne' (partWfull_ne_top hq (hL i))]
  have he (x : FiniteFibre (m := m) A n ℓ) :
      (Nat.card (Quotient.out x.val.val).Vertex : ℝ≥0∞) * (Quotient.out x.val.val).weight q =
        tildeWeight q e * (((internalVertices e : ℝ≥0∞) + ∑ i, v i (E x i)) * ∏ i, w i (E x i)) := by
    rw [fillingEquiv_vertex_count A n ℓ hp x, fillingEquiv_weight A n ℓ q hp x,
      Nat.cast_add, Nat.cast_sum]
    ac_rfl
  change pointedBoltzmannLaw q ℓ {p | p.map ∈ {u | e.Same (A.explore u n)}} = _
  rw [pointedBoltzmannLaw_apply_map q ℓ {u | e.Same (A.explore u n)},
    boltzmannLaw_explore A n ℓ q hp]
  change (∑' x : FiniteFibre (m := m) A n ℓ, _) / _ =
    ENNReal.ofReal (((internalVertices e : ℝ) + ∑ i, fDown q γ (L i)) / fDown q γ ℓ) *
      (tildeWeight q e / partWfull q ℓ * ∏ i, partWfull q (L i))
  simp only [he, ENNReal.tsum_mul_left]
  rw [E.tsum_eq (fun y => ((internalVertices e : ℝ≥0∞) + ∑ i, v i (y i)) * ∏ i, w i (y i)),
    tsum_fin_product_add_marks w v _ r hr]
  simp only [hw]
  rw [ENNReal.ofReal_div_of_pos (fDown_pos hq hℓ), ofReal_fDown_eq hq hℓ,
    ENNReal.ofReal_add (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => (fDown_pos hq (hL i)).le),
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun i _ => (fDown_pos hq (hL i)).le)]
  let d := (internalVertices e : ℝ≥0∞) + ∑ i, r i
  let P := ∏ i, partWfull q (L i)
  change tildeWeight q e * (d * P) / partWpt q ℓ =
    d / (partWpt q ℓ / partWfull q ℓ) * (tildeWeight q e / partWfull q ℓ * P)
  have hy : tildeWeight q e / partWfull q ℓ * P = (tildeWeight q e * P) / partWfull q ℓ := by
    simp only [div_eq_mul_inv]
    ac_rfl
  rw [hy, div_ratio_mul_div (partWpt_pos hq hℓ).ne' (partWpt_ne_top hq hℓ)
    (partWfull_pos hq hℓ).ne' (partWfull_ne_top hq hℓ)]
  congr 1
  ac_rfl

end GrowthFragmentationMartingales.P63
