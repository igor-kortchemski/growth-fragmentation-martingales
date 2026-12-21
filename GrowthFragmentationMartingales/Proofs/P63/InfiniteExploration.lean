/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.ConvolutionLimit
public import GrowthFragmentationMartingales.Proofs.P63.HistoryLocality
public import GrowthFragmentationMartingales.Proofs.P63.BallTransfer
public import GrowthFragmentationMartingales.Proofs.P63.InfiniteNoHoles
public import GrowthFragmentationMartingales.Proofs.P63.PointedMass

@[expose] public section

open MeasureTheory Set Filter PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped ENNReal NNReal Topology Classical

namespace GrowthFragmentationMartingales.P63

theorem tildeWeight_ne_top (q : ℕ → ℝ≥0) {m : BMap} [Finite m.Dart]
    (e : WithHoles m.toRootedMap) : tildeWeight q e ≠ ∞ := by
  let : Finite m.Face := inferInstanceAs (Finite (Quotient _))
  let s : Set m.Face := {f | f ∈ e.faces ∧ f ≠ m.externalFace}
  let : Fintype s := Fintype.ofFinite _
  simp only [tildeWeight, ← finprod_subtype_eq_finprod_cond]
  change (∏ᶠ f : s, (q (m.faceDeg f / 2) : ℝ≥0∞)) ≠ ∞
  rw [finprod_eq_prod_of_fintype]
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.coe_ne_top

theorem fUp_eq {q : ℕ → ℝ≥0} {γ : ℝ} (k : ℕ) :
    fUp q γ k = (hUp k * γ ^ (-(k : ℤ))) / (partWfull q k).toReal := by
  rw [fUp, zpow_neg, zpow_natCast]
  ring

theorem fUp_pos {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {k : ℕ} (hk : 0 < k) : 0 < fUp q γ k := by
  have hγ := hq.2.2.1
  have hw := ENNReal.toReal_pos (partWfull_pos hq hk).ne' (partWfull_ne_top hq hk)
  rw [fUp_eq]
  exact div_pos (mul_pos (hUp_pos hk) (by positivity)) hw

private theorem real_convolution_normalization {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {K ℓ : ℕ} (L : Fin K → ℕ) (hL : ∀ i, 0 < L i)
    (hℓ : 0 < ℓ) :
    (∑ j : Fin K, (hUp (L j) * γ ^ (-(L j : ℤ)) / (hUp ℓ * γ ^ (-(ℓ : ℤ)))) *
      (∏ i, if i = j then 1 else partWfull q (L i)).toReal) =
    ((∑ j, fUp q γ (L j)) / fUp q γ ℓ) *
      ((∏ i, (partWfull q (L i)).toReal) / (partWfull q ℓ).toReal) := by
  let C (k : ℕ) := hUp k * γ ^ (-(k : ℤ))
  let w (k : ℕ) := (partWfull q k).toReal
  have hγ := hq.2.2.1
  have hw {k : ℕ} (hk : 0 < k) : 0 < w k :=
    ENNReal.toReal_pos (partWfull_pos hq hk).ne' (partWfull_ne_top hq hk)
  have hc : 0 < C ℓ := mul_pos (hUp_pos hℓ) (by positivity)
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  have hp : (∏ i, w (L i)) =
      w (L j) * (∏ i, if i = j then 1 else w (L i)) := by
    have H : (∏ i : Fin K, if i = j then w (L j) else 1) = w (L j) := by
      rw [Finset.prod_ite_eq' Finset.univ]
      simp
    rw [← H, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i = j
    · subst i; simp
    · simp [hi]
  rw [fUp_eq (L j), fUp_eq ℓ, ENNReal.toReal_prod]
  simp only [apply_ite, ENNReal.toReal_one]
  change C (L j) * (C ℓ)⁻¹ * (∏ i, if i = j then 1 else w (L i)) =
    C (L j) / w (L j) * (C ℓ / w ℓ)⁻¹ * ((∏ i, w (L i)) * (w ℓ)⁻¹)
  rw [hp]
  field_simp [(hw (hL j)).ne', (hw hℓ).ne', hc.ne']

/-- The probability of the exploration event in the infinite Boltzmann
law, as in eq:peellaw2. -/
theorem infiniteBoltzmann_explore {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart] (n ℓ : ℕ)
    (hp : m.perimeter = 2 * ℓ) {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ) :
    μ {u | (A.explore m n).Same (A.explore u n)} =
      ENNReal.ofReal ((∑ i : Fin (A.explore m n).holes.length,
        fUp q γ ((A.explore m n).holes[i].length / 2)) / fUp q γ ℓ) *
      boltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u n)} := by
  let e := A.explore m n
  let L (i : Fin e.holes.length) := e.holes[i].length / 2
  let S : Set BMap := {u | e.Same (A.explore u n)}
  have h := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
  have hL (i : Fin e.holes.length) : 0 < L i := hole_halfPerimeter_pos h (List.getElem_mem i.isLt)
  have hℓ : 0 < ℓ := by have := perimeter_pos m; omega
  by_cases hK : 0 < e.holes.length
  · let : IsProbabilityMeasure μ := hμ.1
    have hμS : μ S ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (measure_mono (subset_univ S) |>.trans_eq measure_univ)
    obtain ⟨r, hr⟩ := exploreEvent_ball_invariant A m n
    have hlim : Tendsto (fun N => (boltzmannSized q ℓ N S).toReal) atTop (𝓝 ((μ S).toReal)) :=
      (ENNReal.continuousAt_toReal hμS).tendsto.comp
        (tendsto_boltzmannSized_of_ball_invariant hμ r hr)
    have hconv := (normalized_convolution_tendsto hq hK L hL hℓ (internalVertices e)).const_mul
      (tildeWeight q e).toReal
    have hconv' : Tendsto (fun N => (boltzmannSized q ℓ N S).toReal) atTop
        (𝓝 ((tildeWeight q e).toReal *
          ∑ i : Fin e.holes.length, (hUp (L i) * γ ^ (-(L i : ℤ)) / (hUp ℓ * γ ^ (-(ℓ : ℤ)))) *
            (∏ j, if j = i then 1 else partWfull q (L j)).toReal)) := by
      apply hconv.congr
      intro N
      change _ = (boltzmannSized q ℓ N {u | (A.explore m n).Same (A.explore u n)}).toReal
      rw [boltzmannSized_explore_convolution A n ℓ N q hp]
      simp only [ENNReal.toReal_mul, div_eq_mul_inv]
      ac_rfl
    have he := tendsto_nhds_unique hlim hconv'
    change μ S = ENNReal.ofReal ((∑ i, fUp q γ (L i)) / fUp q γ ℓ) * boltzmannLaw q ℓ S
    have hb : boltzmannLaw q ℓ S =
        tildeWeight q e / partWfull q ℓ * ∏ i, partWfull q (L i) :=
      boltzmannLaw_explore A n ℓ q hp
    rw [hb]
    apply (ENNReal.toReal_eq_toReal_iff' hμS
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
        (ENNReal.div_ne_top (tildeWeight_ne_top q e) (partWfull_pos hq hℓ).ne')
        (ENNReal.prod_ne_top fun i _ => partWfull_ne_top hq (hL i))))).mp
    rw [he, real_convolution_normalization hq L hL hℓ, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_div, ENNReal.toReal_prod, ENNReal.toReal_ofReal]
    · simp only [div_eq_mul_inv]
      ac_rfl
    · exact div_nonneg (Finset.sum_nonneg fun i _ => (fUp_pos hq (hL i)).le) (fUp_pos hq hℓ).le
  · have he : e.holes = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hK)
    rw [infiniteBoltzmann_explore_no_holes hμ A m n he]
    have hzero : (∑ i : Fin e.holes.length, fUp q γ (L i)) = 0 := by
      have : IsEmpty (Fin e.holes.length) := by
        rw [he]
        exact Fin.isEmpty
      exact Finset.sum_of_isEmpty _
    change 0 = ENNReal.ofReal ((∑ i, fUp q γ (L i)) / fUp q γ ℓ) * _
    rw [hzero, zero_div, ENNReal.ofReal_zero, zero_mul]

end GrowthFragmentationMartingales.P63
