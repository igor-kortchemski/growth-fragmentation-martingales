/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.DiscoveryBounds
public import GrowthFragmentationMartingales.Proofs.P63.ConvolutionLimit

public section

open Filter
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.InfBoltzmann

open P63

/-- All fixed-length filling convolutions admit the same perimeter-dependent
envelope. The largest filling contributes its harmonic factor, and every
other filling contributes its unconditioned partition function. -/
theorem normalized_convolution_uniform_envelope {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ K : ℕ} (hℓ : 0 < ℓ) (hK : 0 < K) (b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ L : Fin K → ℕ, (∀ i, 0 < L i) →
      ((∑' x : {x : Fin K → ℕ // b + ∑ i, x i = N},
        ∏ i, partW q (L i) (x.val i)) / partW q ℓ N).toReal ≤
      C * ∑ j : Fin K, (hUp (L j) * γ ^ (-(L j : ℤ))) *
        (∏ i, if i = j then 1 else partWfull q (L i)).toReal := by
  obtain ⟨C, hC, hbound⟩ := partW_uniform_perimeter_ratio_le_restored hq hℓ (K := K) b
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with N hN L hL
  rw [normalized_convolution_eq hq hK L hL ℓ b N, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  let W (x : OtherSizes j) := otherSizeWeight q L j x.val
  let c := C * (hUp (L j) * γ ^ (-(L j : ℤ)))
  have hc : 0 ≤ c := mul_nonneg hC (mul_nonneg (hUp_pos (hL j)).le (zpow_nonneg hq.2.2.1.le _))
  have hW : (∑' x, W x) ≠ ∞ := by
    change (∑' x : OtherSizes j, otherSizeWeight q L j x.val) ≠ ∞
    rw [tsum_otherSizeWeight q L hL j]
    apply ENNReal.prod_ne_top
    intro i _
    split_ifs
    · exact ENNReal.one_ne_top
    · exact partWfull_ne_top hq (hL i)
  have hs := (ENNReal.summable_toReal hW).mul_left c
  have hf (x : OtherSizes j) : 0 ≤ restoredTerm q L ℓ b j N x :=
    by unfold restoredTerm; split_ifs <;> positivity
  have hdom (x : OtherSizes j) : restoredTerm q L ℓ b j N x ≤ c * (W x).toReal := by
    by_cases hx : FitsTotal b N j x
    · rw [restoredTerm, ite_eq_left hx]
      exact mul_le_mul_of_nonneg_right (hN j x (L j) (hL j) hx) ENNReal.toReal_nonneg
    · rw [restoredTerm, ite_eq_right hx]
      exact mul_nonneg hc ENNReal.toReal_nonneg
  have hs' := hs.of_nonneg_of_le hf hdom
  calc
    _ ≤ ∑' x, c * (W x).toReal := hs'.tsum_le_tsum hdom hs
    _ = _ := by
      rw [tsum_mul_left, ← ENNReal.tsum_toReal_eq
        (fun x => ne_top_of_le_ne_top hW (ENNReal.le_tsum (f := W) x))]
      change c * (∑' x : OtherSizes j, otherSizeWeight q L j x.val).toReal = _
      rw [tsum_otherSizeWeight q L hL j, mul_assoc]

end GrowthFragmentationMartingales.InfBoltzmann
