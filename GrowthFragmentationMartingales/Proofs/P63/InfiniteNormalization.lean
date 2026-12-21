/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.InfiniteFixedFillings

@[expose] public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.P63

/-- The factor left after removing the finite side weights. -/
noncomputable def markedScale (q : ℕ → ℝ≥0) (γ : ℝ) (ℓ : ℕ) {m : BMap}
    (e : WithHoles m.toRootedMap) (j : Fin e.holes.length) : ℝ≥0∞ :=
  let k := e.holes[j].length / 2
  ENNReal.ofReal ((tildeWeight q e).toReal *
    (hUp k * γ ^ (-(k : ℤ)) / (hUp ℓ * γ ^ (-(ℓ : ℤ)))))

theorem markedScale_nonneg_real {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) {w : ℝ≥0∞} :
    0 ≤ w.toReal * (hUp k * γ ^ (-(k : ℤ)) / (hUp ℓ * γ ^ (-(ℓ : ℤ)))) := by
  have hγ := hq.2.2.1
  exact mul_nonneg ENNReal.toReal_nonneg (div_nonneg
    (mul_nonneg (hUp_pos hk).le (by positivity)) (mul_nonneg (hUp_pos hℓ).le (by positivity)))

theorem finiteClass_weight_ne_top {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (x : allMapClasses ℓ) : (Quotient.out x.val).weight q ≠ ∞ := by
  apply ne_top_of_le_ne_top (partWfull_ne_top hq hℓ)
  rw [partWfull_eq_tsum q hℓ]
  exact ENNReal.le_tsum (f := fun x : allMapClasses ℓ => (Quotient.out x.val).weight q) x

theorem infiniteBoltzmann_fixedFillingEvent_factor {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart]
    (n ℓ : ℕ) (hp : m.perimeter = 2 * ℓ) {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ)
    (z : FillingTuple (m := m) A n) (j : Fin (A.explore m n).holes.length) :
    μ (FixedFillingEvent A m n {j.val} (tupleRep A n z)) =
      markedScale q γ ℓ (A.explore m n) j *
        ∏ i ∈ Finset.univ.erase j, (Quotient.out (z i).val).weight q := by
  let e := A.explore m n
  let L (i : Fin e.holes.length) := e.holes[i].length / 2
  have h := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
  have hL (i : Fin e.holes.length) : 0 < L i := hole_halfPerimeter_pos h (List.getElem_mem i.isLt)
  have hℓ : 0 < ℓ := by have := perimeter_pos m; omega
  rw [infiniteBoltzmann_fixedFillingEvent hq A n ℓ hp hμ z j]
  change ENNReal.ofReal ((tildeWeight q e).toReal *
      (hUp (L j) * γ ^ (-(L j : ℤ)) / (hUp ℓ * γ ^ (-(ℓ : ℤ)))) * _) = _
  rw [ENNReal.ofReal_mul (markedScale_nonneg_real hq (hL j) hℓ),
    ENNReal.ofReal_toReal (ENNReal.prod_ne_top fun i _ => finiteClass_weight_ne_top hq (hL i) (z i))]
  rfl

/-- The mass assigned to a marked index after summing its finite side
weights is the exploration mass times the normalized harmonic weight. -/
theorem markedScale_normalize {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart] (n ℓ : ℕ) (hp : m.perimeter = 2 * ℓ)
    {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ) (j : Fin (A.explore m n).holes.length) :
    markedScale q γ ℓ (A.explore m n) j *
      (∏ i : Fin (A.explore m n).holes.length,
        if i = j then 1 else partWfull q ((A.explore m n).holes[i].length / 2)) =
      μ {u | (A.explore m n).Same (A.explore u n)} *
        ENNReal.ofReal (fUp q γ ((A.explore m n).holes[j].length / 2) /
          ∑ i : Fin (A.explore m n).holes.length, fUp q γ ((A.explore m n).holes[i].length / 2)) := by
  let e := A.explore m n
  let L (i : Fin e.holes.length) := e.holes[i].length / 2
  let S : Set BMap := {u | e.Same (A.explore u n)}
  let W (k : ℕ) := partWfull q k
  let C (k : ℕ) := hUp k * γ ^ (-(k : ℤ))
  let R := ∑ i, fUp q γ (L i)
  let t := tildeWeight q e
  have h := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
  have hL (i : Fin e.holes.length) : 0 < L i := hole_halfPerimeter_pos h (List.getElem_mem i.isLt)
  have hℓ : 0 < ℓ := by have := perimeter_pos m; omega
  have hγ := hq.2.2.1
  have hC : 0 < C ℓ := mul_pos (hUp_pos hℓ) (by positivity)
  have hW {k : ℕ} (hk : 0 < k) : 0 < (W k).toReal :=
    ENNReal.toReal_pos (partWfull_pos hq hk).ne' (partWfull_ne_top hq hk)
  have hR : 0 < R :=
    Finset.sum_pos' (fun i _ => (fUp_pos hq (hL i)).le) ⟨j, Finset.mem_univ _, fUp_pos hq (hL j)⟩
  have hp0 : 0 ≤ t.toReal * (C (L j) / C ℓ) := markedScale_nonneg_real hq (hL j) hℓ
  let : IsProbabilityMeasure μ := hμ.1
  have hμS : μ S ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono (subset_univ S)).trans_eq measure_univ)
  have hproduct : (∏ i : Fin e.holes.length, if i = j then 1 else W (L i)) ≠ ∞ := by
    apply ENNReal.prod_ne_top
    intro i _
    split_ifs
    · exact ENNReal.one_ne_top
    · exact partWfull_ne_top hq (hL i)
  change ENNReal.ofReal (t.toReal * (C (L j) / C ℓ)) * (∏ i, if i = j then 1 else W (L i)) =
    μ S * ENNReal.ofReal (fUp q γ (L j) / R)
  apply (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hproduct)
    (ENNReal.mul_ne_top hμS ENNReal.ofReal_ne_top)).mp
  have hμeq : μ S =
      ENNReal.ofReal (R / fUp q γ ℓ) * (t / W ℓ * ∏ i, W (L i)) := by
    exact (infiniteBoltzmann_explore hq A n ℓ hp hμ).trans
      (congrArg (ENNReal.ofReal (R / fUp q γ ℓ) * ·) (boltzmannLaw_explore A n ℓ q hp))
  rw [hμeq]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_prod,
    ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (div_nonneg (fUp_pos hq (hL j)).le hR.le),
    ENNReal.toReal_ofReal (div_nonneg hR.le (fUp_pos hq hℓ).le), apply_ite, ENNReal.toReal_one]
  have hP : (∏ i, (W (L i)).toReal) =
      (W (L j)).toReal * (∏ i, if i = j then 1 else (W (L i)).toReal) := by
    have H : (∏ i : Fin e.holes.length, if i = j then (W (L j)).toReal else 1) = (W (L j)).toReal := by
      rw [Finset.prod_ite_eq' Finset.univ]
      simp
    rw [← H, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i = j
    · subst i; simp
    · simp [hi]
  rw [hP, fUp_eq (L j), fUp_eq ℓ]
  change t.toReal * (C (L j) / C ℓ) * (∏ i, if i = j then 1 else (W (L i)).toReal) =
    (R / (C ℓ / (W ℓ).toReal) * (t.toReal / (W ℓ).toReal *
      ((W (L j)).toReal * (∏ i, if i = j then 1 else (W (L i)).toReal)))) *
        ((C (L j) / (W (L j)).toReal) / R)
  field_simp [(hW hℓ).ne', (hW (hL j)).ne', hC.ne', hR.ne']

end GrowthFragmentationMartingales.P63
