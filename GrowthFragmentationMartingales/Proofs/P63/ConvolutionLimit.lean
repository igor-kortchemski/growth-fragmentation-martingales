/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.ConvolutionBound
public import GrowthFragmentationMartingales.Proofs.P63.FiniteNormalization
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

open Asymptotics Filter Set
open scoped ENNReal NNReal Topology Classical

namespace GrowthFragmentationMartingales.P63

/-- Product of the partition coefficients of the nondistinguished holes. -/
noncomputable def otherSizeWeight (q : ℕ → ℝ≥0) {K : ℕ} (L : Fin K → ℕ)
    (j : Fin K) (x : Fin K → ℕ) : ℝ≥0∞ :=
  ∏ i, if i = j then 1 else partW q (L i) (x i)

/-- The unrestricted sum over the smaller sizes factors over the
nondistinguished coordinates. -/
theorem tsum_otherSizeWeight (q : ℕ → ℝ≥0) {K : ℕ} (L : Fin K → ℕ)
    (hL : ∀ i, 0 < L i) (j : Fin K) :
    (∑' x : OtherSizes j, otherSizeWeight q L j x.val) =
      ∏ i, if i = j then 1 else partWfull q (L i) := by
  let S : Set (Fin K → ℕ) := {x | x j = 0}
  let w (i : Fin K) (a : ℕ) : ℝ≥0∞ :=
    if i = j then if a = 0 then 1 else 0 else partW q (L i) a
  change (∑' x : S, otherSizeWeight q L j x.val) = _
  rw [tsum_subtype S]
  calc
    _ = ∑' x : Fin K → ℕ, ∏ i, w i (x i) := by
      apply tsum_congr
      intro x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i = j
        · subst i
          have hz : x j = 0 := hx
          simp [w, hz]
        · simp [w, hi]
      · rw [indicator_of_notMem hx]
        have hz : x j ≠ 0 := hx
        exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [w, hz])).symm
    _ = _ := by
      rw [tsum_fin_product w]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i = j
      · subst i
        simp only [w, ite_true]
        rw [tsum_eq_single 0 (fun a ha => ite_eq_right ha), ite_eq_left rfl]
      · simp only [w, hi, ite_false, partWfull, ite_eq_right (hL i).ne']

/-- The factor retained for each possible vector of other sizes. -/
noncomputable def restoredTerm (q : ℕ → ℝ≥0) {K : ℕ} (L : Fin K → ℕ)
    (ℓ b : ℕ) (j : Fin K) (N : ℕ) (x : OtherSizes j) : ℝ :=
  if FitsTotal b N j x then
    ((partW q (L j) (N - (b + ∑ i, x.val i))).toReal / (partW q ℓ N).toReal) *
      (otherSizeWeight q L j x.val).toReal
  else 0

/-- Dominated convergence on the other sizes. The uniform bound from the
largest-coordinate stratum also bounds contributions with a second large
coordinate by the tail of a summable product. -/
theorem restoredTerm_tsum_tendsto {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {K : ℕ} (L : Fin K → ℕ) (hL : ∀ i, 0 < L i) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (b : ℕ) (j : Fin K) :
    Tendsto (fun N => ∑' x : OtherSizes j, restoredTerm q L ℓ b j N x) atTop
      (𝓝 ((hUp (L j) * γ ^ (-(L j : ℤ)) / (hUp ℓ * γ ^ (-(ℓ : ℤ)))) *
        (∏ i, if i = j then 1 else partWfull q (L i)).toReal)) := by
  let r := hUp (L j) * γ ^ (-(L j : ℤ)) / (hUp ℓ * γ ^ (-(ℓ : ℤ)))
  have ht : (∑' x : OtherSizes j, otherSizeWeight q L j x.val) ≠ ∞ := by
    rw [tsum_otherSizeWeight q L hL j]
    apply ENNReal.prod_ne_top
    intro i _
    split_ifs
    · exact ENNReal.one_ne_top
    · exact partWfull_ne_top hq (hL i)
  have hs := ENNReal.summable_toReal ht
  obtain ⟨C, hC, hbound⟩ := partW_ratio_le_restored hq (hL j) hℓ b j
  have H : Tendsto (fun N => ∑' x : OtherSizes j, restoredTerm q L ℓ b j N x) atTop
      (𝓝 (∑' x : OtherSizes j, r * (otherSizeWeight q L j x.val).toReal)) := by
    apply tendsto_tsum_of_dominated_convergence (hs.mul_left C)
    · intro x
      apply ((partW_sub_ratio_tendsto hq (hL j) hℓ (b + ∑ i, x.val i)).mul_const _).congr'
      filter_upwards [eventually_fitsTotal b j x] with N hN
      simp only [restoredTerm, hN, ite_true]
    · filter_upwards [hbound] with N hN x
      by_cases hx : FitsTotal b N j x
      · rw [restoredTerm, ite_eq_left hx, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (hN x hx) ENNReal.toReal_nonneg
      · rw [restoredTerm, ite_eq_right hx, norm_zero]
        positivity
  convert H using 2
  rw [tsum_mul_left, ← ENNReal.tsum_toReal_eq, tsum_otherSizeWeight q L hL j]
  exact fun x => ne_top_of_le_ne_top ht (ENNReal.le_tsum (f := fun x : OtherSizes j => otherSizeWeight q L j x.val) x)

/-- The contribution with a second large filling is uniformly small as
the cutoff increases. The bound holds on each first-largest stratum. -/
theorem restoredTerm_two_large_small {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {K : ℕ} (L : Fin K → ℕ) (hL : ∀ i, 0 < L i) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (b : ℕ) (j : Fin K) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ᶠ N in atTop,
      (∑' x : OtherSizes j, if ∃ i : Fin K, i ≠ j ∧ M ≤ x.val i
        then restoredTerm q L ℓ b j N x else 0) < ε := by
  let W (x : OtherSizes j) := (otherSizeWeight q L j x.val).toReal
  let large (M : ℕ) (x : OtherSizes j) := ∃ i : Fin K, i ≠ j ∧ M ≤ x.val i
  have ht : (∑' x : OtherSizes j, otherSizeWeight q L j x.val) ≠ ∞ := by
    rw [tsum_otherSizeWeight q L hL j]
    apply ENNReal.prod_ne_top
    intro i _
    split_ifs
    · exact ENNReal.one_ne_top
    · exact partWfull_ne_top hq (hL i)
  have hs : Summable W := ENNReal.summable_toReal ht
  obtain ⟨C, hC, hbound⟩ := partW_ratio_le_restored hq (hL j) hℓ b j
  let tail (M : ℕ) (x : OtherSizes j) := if large M x then C * W x else 0
  have htail : Tendsto (fun M => ∑' x, tail M x) atTop (𝓝 0) := by
    have hz : (∑' _ : OtherSizes j, (0 : ℝ)) = 0 := by simp
    rw [← hz]
    apply tendsto_tsum_of_dominated_convergence (hs.mul_left C)
    · intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (∑ i, x.val i)] with M hM
      have hn : ¬ large M x := by
        rintro ⟨i, _, hi⟩
        have hle : x.val i ≤ ∑ j, x.val j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (x.val j)) (Finset.mem_univ i)
        exact hM.not_ge (hi.trans hle)
      simp [tail, hn]
    · exact Eventually.of_forall fun M x => by
        dsimp only [tail]
        by_cases hx : large M x
        · rw [ite_eq_left hx, Real.norm_of_nonneg (mul_nonneg hC ENNReal.toReal_nonneg)]
        · rw [ite_eq_right hx, norm_zero]
          exact mul_nonneg hC ENNReal.toReal_nonneg
  obtain ⟨M, hM⟩ := (htail.eventually_lt_const hε).exists
  refine ⟨M, ?_⟩
  filter_upwards [hbound] with N hN
  let f (x : OtherSizes j) := if large M x then restoredTerm q L ℓ b j N x else 0
  have hnon (x : OtherSizes j) : 0 ≤ f x := by
    unfold f restoredTerm
    split_ifs <;> positivity
  have hdom (x : OtherSizes j) : f x ≤ tail M x := by
    by_cases hlarge : large M x
    · change (if large M x then restoredTerm q L ℓ b j N x else 0) ≤ _
      dsimp only [tail]
      simp only [hlarge, ite_true, restoredTerm]
      split
      · exact mul_le_mul_of_nonneg_right (hN x (by assumption)) ENNReal.toReal_nonneg
      · exact mul_nonneg hC ENNReal.toReal_nonneg
    · simp [f, tail, hlarge]
  have hs' : Summable (tail M) := (hs.mul_left C).of_nonneg_of_le
    (fun x => by unfold tail; split_ifs <;> positivity)
    (fun x => by
      unfold tail
      split_ifs
      · exact le_rfl
      · exact mul_nonneg hC ENNReal.toReal_nonneg)
  exact ((hs'.of_nonneg_of_le hnon hdom).tsum_le_tsum hdom hs').trans_lt hM

theorem partW_ne_top {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {k : ℕ} (hk : 0 < k) (n : ℕ) : partW q k n ≠ ∞ := by
  apply ne_top_of_le_ne_top (partWfull_ne_top hq hk)
  rw [partWfull, ite_eq_right hk.ne']
  exact ENNReal.le_tsum (f := partW q k) n

private theorem product_restoredSizes (q : ℕ → ℝ≥0) {K : ℕ} (L : Fin K → ℕ)
    (b N : ℕ) (j : Fin K) (x : OtherSizes j) :
    (∏ i, partW q (L i) (restoredSizes b N j x i)) =
      partW q (L j) (N - (b + ∑ i, x.val i)) * otherSizeWeight q L j x.val := by
  let t (i : Fin K) := partW q (L j) (N - (b + ∑ i, x.val i))
  have ht : (∏ i : Fin K, if i = j then t i else 1) = t j := by
    rw [Finset.prod_ite_eq' Finset.univ]
    simp
  change _ = t j * _
  rw [← ht, otherSizeWeight, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i = j
  · subst i
    simp only [restoredSizes, Function.update_self, ite_true, mul_one, t]
  · simp only [restoredSizes, Function.update_of_ne hi, hi, ite_false, one_mul]

/-- A finite sum over all size strata expands along the first largest
coordinate. -/
theorem normalized_convolution_eq {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {K : ℕ} (hK : 0 < K) (L : Fin K → ℕ) (hL : ∀ i, 0 < L i) (ℓ b N : ℕ) :
    ((∑' x : {x : Fin K → ℕ // b + ∑ i, x i = N},
      ∏ i, partW q (L i) (x.val i)) / partW q ℓ N).toReal =
      ∑ j : Fin K, ∑' x : OtherSizes j, restoredTerm q L ℓ b j N x := by
  let E := convolutionIndexEquiv hK b N
  let B (j : Fin K) := {x : OtherSizes j | FitsTotal b N j x}
  let f (j : Fin K) (x : OtherSizes j) :=
    ∏ i, partW q (L i) (restoredSizes b N j x i)
  have hsum : (∑' x : {x : Fin K → ℕ // b + ∑ i, x i = N}, ∏ i, partW q (L i) (x.val i)) =
      ∑ j : Fin K, ∑' x : B j, f j x.val := by
    rw [← E.tsum_eq (fun x => ∏ i, partW q (L i) (x.val i)), ENNReal.tsum_sigma', tsum_fintype]
    apply Finset.sum_congr rfl
    intro j _
    apply tsum_congr
    intro x
    exact congrArg (fun s : Fin K → ℕ => ∏ i, partW q (L i) (s i))
      (convolutionIndexEquiv_val hK b N ⟨j, x⟩)
  have hf (j : Fin K) (x : B j) : f j x.val ≠ ∞ :=
    ENNReal.prod_ne_top fun i _ => partW_ne_top hq (hL i) _
  have hsum_fin (j : Fin K) : (∑' x : B j, f j x.val) ≠ ∞ := by
    let F (x : B j) (i : Fin K) : Fin (N + 1) :=
      ⟨x.val.val i, Nat.lt_succ_of_le ((Finset.single_le_sum (fun k _ => Nat.zero_le (x.val.val k))
        (Finset.mem_univ i)).trans ((Nat.le_add_left _ _).trans x.property.1))⟩
    let : Finite (B j) := Finite.of_injective F fun x y h =>
      Subtype.ext (Subtype.ext (funext fun i => congrArg (fun z => (z i : Fin (N + 1)).val) h))
    let : Fintype (B j) := Fintype.ofFinite _
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun x _ => hf j x
  rw [ENNReal.toReal_div, hsum, ENNReal.toReal_sum (fun j _ => hsum_fin j), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [ENNReal.tsum_toReal_eq (hf j), div_eq_mul_inv, ← tsum_mul_right]
  let g (x : OtherSizes j) := (f j x).toReal * (partW q ℓ N).toReal⁻¹
  change (∑' x : B j, g x.val) = _
  rw [tsum_subtype (B j) g]
  apply tsum_congr
  intro x
  by_cases hx : x ∈ B j
  · have hh : FitsTotal b N j x := hx
    rw [indicator_of_mem hx, restoredTerm, ite_eq_left hh]
    change (f j x).toReal * _ = _
    dsimp only [f]
    rw [product_restoredSizes, ENNReal.toReal_mul, div_eq_mul_inv]
    ac_rfl
  · exact (indicator_of_notMem hx _).trans (ite_eq_right hx).symm

/-- The size convolution, normalized by the ambient coefficient, converges
to the sum of the contributions from each possible large filling. -/
theorem normalized_convolution_tendsto {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {K : ℕ} (hK : 0 < K) (L : Fin K → ℕ) (hL : ∀ i, 0 < L i) {ℓ : ℕ} (hℓ : 0 < ℓ) (b : ℕ) :
    Tendsto (fun N : ℕ =>
      ((∑' x : {x : Fin K → ℕ // b + ∑ i, x i = N},
        ∏ i, partW q (L i) (x.val i)) / partW q ℓ N).toReal) atTop
      (𝓝 (∑ j : Fin K, (hUp (L j) * γ ^ (-(L j : ℤ)) / (hUp ℓ * γ ^ (-(ℓ : ℤ)))) *
        (∏ i, if i = j then 1 else partWfull q (L i)).toReal)) := by
  apply (tendsto_finsetSum Finset.univ fun j _ => restoredTerm_tsum_tendsto hq L hL hℓ b j).congr'
  exact Eventually.of_forall fun N => (normalized_convolution_eq hq hK L hL ℓ b N).symm

end GrowthFragmentationMartingales.P63
