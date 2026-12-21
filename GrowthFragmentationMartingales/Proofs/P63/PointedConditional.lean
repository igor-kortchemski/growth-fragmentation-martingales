/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.PointedRect

@[expose] public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.P63

/-- The pointed conditional filling identity in Proposition 6.3. -/
theorem pointedBoltzmannLaw_explore_fillings {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart] (n ℓ : ℕ)
    (hp : m.perimeter = 2 * ℓ) (B : ℕ → Set BMap)
    (hB : ∀ i, MeasurableSet (B i)) (B' : Set PMap) (hB' : PMap.IsIsoInvariant B')
    (j : Fin (A.explore m n).holes.length) :
    pointedBoltzmannLaw q ℓ {p | (A.explore m n).Same (A.explore p.map n) ∧
        PointedInHole A n j B' p ∧ HolesFilledIn (A.explore p.map n) B {j.val}} =
      pointedBoltzmannLaw q ℓ {p | (A.explore m n).Same (A.explore p.map n) ∧
          p.pt ∉ internalVertexSet (A.explore p.map n)} *
        ENNReal.ofReal (fDown q γ ((A.explore m n).holes[j].length / 2) /
          ∑ i : Fin (A.explore m n).holes.length, fDown q γ ((A.explore m n).holes[i].length / 2)) *
        pointedBoltzmannLaw q ((A.explore m n).holes[j].length / 2) B' *
        ∏ i : Fin (A.explore m n).holes.length,
          if i = j then 1 else boltzmannLaw q ((A.explore m n).holes[i].length / 2) (B i) := by
  let e := A.explore m n
  let L (i : Fin e.holes.length) := e.holes[i].length / 2
  let r (i : Fin e.holes.length) := ENNReal.ofReal (fDown q γ (L i))
  let R := ∑ i, r i
  let b (i : Fin e.holes.length) := if i = j then 1 else boltzmannLaw q (L i) (B i)
  let W (i : Fin e.holes.length) := partWfull q (L i)
  let U (i : Fin e.holes.length) := ∑' a : {a : allMapClasses (L i) // Quotient.out a.val ∈ B i},
    (Quotient.out a.val.val).weight q
  let M (i : Fin e.holes.length) := ∑' a : allMapClasses (L i), pointedClassWeight q B' a
  let p := pointedBoltzmannLaw q (L j) B'
  let t := tildeWeight q e / partWpt q ℓ
  have h := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
  have hL (i : Fin e.holes.length) : 0 < L i := hole_halfPerimeter_pos h (List.getElem_mem i.isLt)
  have hsum : 0 < ∑ i, fDown q γ (L i) :=
    Finset.sum_pos' (fun i _ => (fDown_pos hq (hL i)).le) ⟨j, Finset.mem_univ _, fDown_pos hq (hL j)⟩
  have hR : R = ENNReal.ofReal (∑ i, fDown q γ (L i)) :=
    (ENNReal.ofReal_sum_of_nonneg fun i _ => (fDown_pos hq (hL i)).le).symm
  have hR₀ : R ≠ 0 := by rw [hR]; exact (ENNReal.ofReal_pos.mpr hsum).ne'
  have hRtop : R ≠ ∞ := by rw [hR]; exact ENNReal.ofReal_ne_top
  rw [pointedBoltzmannLaw_explore_fillings_weight A n ℓ q hp B hB B' hB' j,
    pointedBoltzmannLaw_explore_exterior_weight A n ℓ hq hp]
  change t * (∏ i, if i = j then M i else U i) =
    t * (R * ∏ i, W i) * ENNReal.ofReal (fDown q γ (L j) / ∑ i, fDown q γ (L i)) *
      p * ∏ i, b i
  rw [ENNReal.ofReal_div_of_pos hsum, ← hR]
  have hU (i : Fin e.holes.length) : U i = W i * boltzmannLaw q (L i) (B i) := by
    rw [boltzmannLaw_apply q (L i) (hB i)]
    exact (ENNReal.mul_div_cancel (partWfull_pos hq (hL i)).ne' (partWfull_ne_top hq (hL i))).symm
  have hM : M j = r j * W j * p := by
    have hr : r j * W j = partWpt q (L j) := by
      change ENNReal.ofReal (fDown q γ (L j)) * partWfull q (L j) = _
      rw [ofReal_fDown_eq hq (hL j), ENNReal.div_mul_cancel
        (partWfull_pos hq (hL j)).ne' (partWfull_ne_top hq (hL j))]
    rw [hr]
    have hp' : p = M j / partWpt q (L j) := pointedBoltzmannLaw_apply q (L j) B'
    rw [hp', ENNReal.mul_div_cancel (partWpt_pos hq (hL j)).ne' (partWpt_ne_top hq (hL j))]
  have hprod : (∏ i, if i = j then M i else U i) =
      (r j * p) * ((∏ i, W i) * ∏ i, b i) := by
    rw [← Finset.prod_mul_distrib, mul_prod_eq_prod_mul_at j]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i = j
    · subst i
      simpa only [ite_true, b, mul_one, mul_right_comm (r j)] using hM
    · simpa only [hi, ite_false, one_mul, b] using hU i
  rw [hprod]
  calc
    _ = t * ((R * (r j / R)) * (∏ i, W i) * p * ∏ i, b i) := by
      rw [ENNReal.mul_div_cancel hR₀ hRtop]
      ac_rfl
    _ = _ := by ac_rfl

end GrowthFragmentationMartingales.P63
