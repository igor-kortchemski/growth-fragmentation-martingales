/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.ConvolutionBound
public import GrowthFragmentationMartingales.Proofs.P61.Enumeration

public section

open MeasureTheory Filter
open BGW.StableTrees BGW.StableTrees.Attraction BGW.StableTrees.LeafConditioning
open BGW.StableTrees.LeafConditioning.Conditioning.AbsCont
open BGW.StableTrees.LeafConditioning.GeneralAInf
open BGW.StableTrees.LeafConditioning.GeneralA.MarkedSpan
open BGW.Probability.RandomWalk
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.InfBoltzmann

open P61

/-- The uniform lattice local limit bounds the probability of every endpoint
of the leaf-time walk on the same norming scale. -/
theorem leafWalk_uniform_bound {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) :
    let μ := mobileOffspring q γ hq
    let a := θ + 1 / 2
    let b := fun j : ℕ => norming (BGW.StableTrees.stepLaw μ) a ⌊(j : ℝ) / (μ 0).toReal⌋₊
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ k : ℤ,
      b j * intWalkProb (blockStep μ {0}) j k ≤ C := by
  intro μ a b
  have hDA := mobileOffspring_stableDomain hq
  let ν := blockStep μ {0}
  have hc : IsCritical μ := mobileOffspring_critical hq
  have hne : μ 1 ≠ 1 := mobileOffspring_one_ne_one hq
  have hzero : μ.toMeasure ({0} : Set ℕ) = μ 0 :=
    μ.toMeasure_apply_singleton 0 (measurableSet_singleton 0)
  have hA : μ.toMeasure ({0} : Set ℕ) ≠ 0 := hzero.trans_ne (mobileOffspring_zero_pos hq).ne'
  obtain ⟨hprob, hi, hm⟩ := BlockStable.blockStep_firstMoment hc hA
  have : IsProbabilityMeasure ν := hprob
  change mean ν = 0 at hm
  have hb : Monotone b := by
    simpa only [b, ← hzero] using BlockStable.monotone_norming_floor hc hne hDA hA
  have hattr : IsStableAttracted ν a (mean ν) b := by
    rw [hm]
    simpa only [b, ← hzero] using BlockStable.blockStep_isStableAttracted hc hne hDA hA
  obtain ⟨hspan, hsupp⟩ := blockLaw_span hc hne hA
  rw [mobileOffspring_leafSpan hq] at hspan hsupp
  obtain ⟨N, hN⟩ := LeafMass.YLaw.llt_lattice_abstract ν hi hspan (-1) hsupp hb hattr
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨M, hM, hbound⟩ := Scalar.exists_stableDensity_le (α := a)
  refine ⟨M + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N] with j hj k
  have hh := hN j hj k
  simp only [Nat.cast_one, one_dvd, ite_true, one_mul, hm, mul_zero, sub_zero] at hh
  have hu := (abs_le.mp hh).2
  have hd := (le_abs_self _).trans (hbound ((k : ℝ) / b j))
  change b j * intWalkProb ν j k ≤ M + 1
  linarith

private theorem forestLeafMass_rescale {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {k j : ℕ} (hk : 0 < k) (hj : 0 < j) (b : ℝ) :
    (j : ℝ) * b * (forestLeafMass (mobileOffspring q γ hq) k j).toReal =
      (k : ℝ) * (b * intWalkProb (blockStep (mobileOffspring q γ hq) {0}) j (-(k : ℤ))) := by
  rw [forestLeafMass_eq_blockWalk hq hk hj, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  change _ = (k : ℝ) * (b * ((intWalk (blockStep (mobileOffspring q γ hq) {0}) j)
    {-(k : ℤ)}).toReal)
  field_simp

/-- A fixed positive perimeter gives a lower bound against which every
other perimeter can be compared uniformly at the same size. -/
theorem forestLeafMass_uniform_ratio {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ k : ℕ, 0 < k →
      (forestLeafMass (mobileOffspring q γ hq) k j).toReal ≤
        C * (k : ℝ) * (forestLeafMass (mobileOffspring q γ hq) ℓ j).toReal := by
  let μ := mobileOffspring q γ hq
  let a := θ + 1 / 2
  let b := fun j : ℕ => norming (BGW.StableTrees.stepLaw μ) a ⌊(j : ℝ) / (μ 0).toReal⌋₊
  let d := (ℓ : ℝ) * Scalar.stableDensity a 0
  have ha₁ : 1 < a := by have := hq.2.2.2.1; dsimp [a]; linarith
  have ha₂ : a ≤ 2 := by have := hq.2.2.2.2.1; dsimp [a]; linarith
  have hd : 0 < d := mul_pos (by exact_mod_cast hℓ) (Scalar.stableDensity_zero_pos ⟨ha₁, ha₂⟩)
  obtain ⟨C, hC, hwalk⟩ := leafWalk_uniform_bound hq
  have hlow : ∀ᶠ j : ℕ in atTop, d / 2 < (j : ℝ) * b j * (forestLeafMass μ ℓ j).toReal :=
    (forestLeafMass_localLimit hq hℓ).eventually_const_lt (show d / 2 < d by linarith)
  refine ⟨C / (d / 2), by positivity, ?_⟩
  filter_upwards [hwalk, hlow, eventually_gt_atTop (0 : ℕ)] with j hwalk hlow hj k hk
  have hb : 0 < (j : ℝ) * b j :=
    pos_of_mul_pos_left ((half_pos hd).trans hlow) ENNReal.toReal_nonneg
  have hupper : (j : ℝ) * b j * (forestLeafMass μ k j).toReal ≤ (k : ℝ) * C := by
    rw [forestLeafMass_rescale hq hk hj]
    exact mul_le_mul_of_nonneg_left (hwalk (-(k : ℤ))) (Nat.cast_nonneg k)
  apply le_of_mul_le_mul_left _ hb
  calc
    _ ≤ (k : ℝ) * C := hupper
    _ = (C / (d / 2) * (k : ℝ)) * (d / 2) := by field_simp
    _ ≤ (C / (d / 2) * (k : ℝ)) * ((j : ℝ) * b j * (forestLeafMass μ ℓ j).toReal) :=
      mul_le_mul_of_nonneg_left hlow.le (by positivity)
    _ = _ := by ring

private theorem pointedCoeff_real {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {k : ℕ} (hk : 0 < k) (j : ℕ) :
    ((j : ℝ) + 1) * (partW q k (j + 1)).toReal =
      (hDown k * γ ^ (-(k : ℤ))) * (forestLeafMass (mobileOffspring q γ hq) k j).toReal := by
  have hh := congrArg ENNReal.toReal (pointedCoeff q c γ θ hq k hk j)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (show 0 ≤ 1 / (4 * γ) from
      div_nonneg zero_le_one (mul_nonneg (by norm_num) hq.2.2.1.le))] at hh
  rwa [boundary_coefficient] at hh

/-- The coefficient ratio at equal sizes admits a single bound for all
positive filling perimeters. -/
theorem partW_uniform_perimeter_bound {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ k : ℕ, 0 < k →
      (partW q k n).toReal ≤
        C * (hUp k * γ ^ (-(k : ℤ))) * (partW q ℓ n).toReal := by
  let B (k : ℕ) := hDown k * γ ^ (-(k : ℤ))
  have hB (k : ℕ) : 0 ≤ B k := by
    have := hq.2.2.1
    dsimp [B, hDown]
    positivity
  have hℓB : 0 < B ℓ := by
    have := hq.2.2.1
    have hc : 0 < Nat.choose (2 * ℓ) ℓ := Nat.choose_pos (by omega)
    dsimp [B, hDown]
    positivity
  obtain ⟨C, hC, hbound⟩ := forestLeafMass_uniform_ratio hq hℓ
  refine ⟨C / (2 * B ℓ), by positivity, ?_⟩
  have hs := (tendsto_sub_atTop_nat 1).eventually hbound
  filter_upwards [hs, eventually_gt_atTop (0 : ℕ)] with n hn hnpos k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hnpos.ne'
  have hb := mul_le_mul_of_nonneg_left (hn k hk) (hB k)
  simp only [Nat.succ_sub_one] at hb
  have he (k : ℕ) : hUp k * γ ^ (-(k : ℤ)) = 2 * (k : ℝ) * B k := by
    rw [hUp_eq_two_mul_hDown]
    simp only [B, mul_assoc]
  have hleft := pointedCoeff_real hq hk j
  have hright := pointedCoeff_real hq hℓ j
  apply le_of_mul_le_mul_left _ (show 0 < (j : ℝ) + 1 by positivity)
  change ((j : ℝ) + 1) * (partW q k (j + 1)).toReal ≤
    ((j : ℝ) + 1) * (C / (2 * B ℓ) * (hUp k * γ ^ (-(k : ℤ))) * (partW q ℓ (j + 1)).toReal)
  rw [hleft, he]
  calc
    _ ≤ B k * (C * (k : ℝ) * (forestLeafMass (mobileOffspring q γ hq) ℓ j).toReal) := hb
    _ = (C / (2 * B ℓ) * (2 * (k : ℝ) * B k)) *
          (B ℓ * (forestLeafMass (mobileOffspring q γ hq) ℓ j).toReal) := by
      field_simp [hℓB.ne']
    _ = _ := by rw [← hright]; ring

/-- The uniform perimeter estimate applies to a filling that carries a
fixed fraction of the total size, including a largest filling in a
fixed-length tuple. -/
theorem partW_uniform_perimeter_ratio_of_linear_size {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ) {D : ℝ} (hD : 0 < D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ t k : ℕ, 0 < k →
      (N : ℝ) + 1 ≤ D * ((t : ℝ) + 1) →
      (partW q k t).toReal / (partW q ℓ N).toReal ≤ C * (hUp k * γ ^ (-(k : ℤ))) := by
  obtain ⟨C, hC, hbound⟩ := partW_uniform_perimeter_bound hq hℓ
  obtain ⟨M, hM⟩ := eventually_atTop.mp hbound
  obtain ⟨B, hB, hratio⟩ := P63.partW_ratio_le_of_linear_size hq hℓ hℓ hD
  have hlarge : ∀ᶠ N : ℕ in atTop, D * ((M : ℝ) + 1) < (N : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop _)
  refine ⟨C * B, mul_nonneg hC hB, ?_⟩
  filter_upwards [hlarge, hratio] with N hN hratio t k hk hlin
  have hMt : M ≤ t := by
    by_contra! h
    have h' : (t : ℝ) ≤ M := by exact_mod_cast h.le
    have hh := mul_le_mul_of_nonneg_left (add_le_add_left h' (1 : ℝ)) hD.le
    linarith
  have hh := div_le_div_of_nonneg_right (hM t hMt k hk)
    (ENNReal.toReal_nonneg (a := partW q ℓ N))
  rw [mul_div_assoc] at hh
  have hpos : 0 ≤ hUp k * γ ^ (-(k : ℤ)) :=
    mul_nonneg (P63.hUp_pos hk).le (zpow_nonneg hq.2.2.1.le _)
  exact (hh.trans (mul_le_mul_of_nonneg_left (hratio t hlin) (mul_nonneg hC hpos))).trans_eq (by ring)

/-- All perimeter vectors of fixed length share the same upper bound on
the coefficient ratio of their largest filling. -/
theorem partW_uniform_perimeter_ratio_le_restored {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ K : ℕ} (hℓ : 0 < ℓ) (b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ (j : Fin K) (x : P63.OtherSizes j) (k : ℕ),
      0 < k → P63.FitsTotal b N j x →
      (partW q k (N - (b + ∑ i, x.val i))).toReal / (partW q ℓ N).toReal ≤
        C * (hUp k * γ ^ (-(k : ℤ))) := by
  obtain ⟨C, hC, h⟩ := partW_uniform_perimeter_ratio_of_linear_size hq hℓ
    (D := (2 * K + 1 : ℝ)) (by positivity)
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, eventually_ge_atTop (2 * b)] with N hN hb j x k hk hx
  let t := N - (b + ∑ i, x.val i)
  have ht : N ≤ b + K * t := P63.total_le_mul_largest b N j x hx
  have h₂ : N ≤ 2 * (K * t) := by omega
  have hh : (N : ℝ) ≤ 2 * ((K : ℝ) * (t : ℝ)) := by exact_mod_cast h₂
  apply hN t k hk
  nlinarith [Nat.cast_nonneg (α := ℝ) K, Nat.cast_nonneg (α := ℝ) t]

end GrowthFragmentationMartingales.InfBoltzmann
