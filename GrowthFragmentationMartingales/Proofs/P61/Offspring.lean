/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Defs.Maps
public import BGW.OffspringCriticality
public import Mathlib.Data.Nat.Choose.Central

@[expose] public section

open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P61

/-- The offspring mass obtained by tilting the mobile weights at `Z = 1/(4γ)`. -/
noncomputable def mobileMass (q : ℕ → ℝ≥0) (γ : ℝ) : ℕ → ℝ≥0∞
  | 0 => ENNReal.ofReal (4 * γ)
  | k + 1 => (Nat.choose (2 * k + 1) (k + 1) : ℝ≥0∞) * (q (k + 1) : ℝ≥0∞) *
    ENNReal.ofReal (1 / (4 * γ)) ^ k

theorem mobileMass_tsum_succ {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) :
    ∑' k : ℕ, mobileMass q γ (k + 1) = ENNReal.ofReal (1 - 4 * γ) :=
  hq.2.2.2.2.2.2.2.1

theorem four_gamma_lt_one {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) :
    4 * γ < 1 := by
  have hγ : 0 < 4 * γ := mul_pos (by norm_num) hq.2.2.1
  have hZ : 1 < 1 / (4 * γ) := hq.2.2.2.2.2.2.1
  simpa only [one_mul] using (lt_div_iff₀ hγ).mp hZ

theorem mobileMass_tsum {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) :
    ∑' k, mobileMass q γ k = 1 := by
  rw [tsum_eq_zero_add' ENNReal.summable, mobileMass_tsum_succ hq]
  change ENNReal.ofReal (4 * γ) + ENNReal.ofReal (1 - 4 * γ) = 1
  rw [← ENNReal.ofReal_add (mul_nonneg (by norm_num) hq.2.2.1.le) (sub_nonneg.mpr (four_gamma_lt_one hq).le)]
  simp

/-- The critical BGW law for the shape of the mobile. -/
noncomputable def mobileOffspring (q : ℕ → ℝ≥0) (γ : ℝ) {c θ : ℝ}
    (hq : IsWeightClass q c γ θ) : PMF ℕ :=
  ⟨mobileMass q γ, by simpa only [mobileMass_tsum hq] using ENNReal.summable.hasSum (f := mobileMass q γ)⟩

@[simp] theorem mobileOffspring_apply {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (k : ℕ) :
    mobileOffspring q γ hq k = mobileMass q γ k := rfl

theorem mobileOffspring_critical {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) : BGW.StableTrees.IsCritical (mobileOffspring q γ hq) := by
  let z := ENNReal.ofReal (1 / (4 * γ))
  let p := mobileMass q γ
  have hγ : 0 < 4 * γ := mul_pos (by norm_num) hq.2.2.1
  have hz : z * ENNReal.ofReal (4 * γ) = 1 := by
    dsimp [z]
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hγ.ne', ENNReal.ofReal_one]
  have hderiv : (∑' k : ℕ, (k : ℝ≥0∞) * p (k + 1)) * z = 1 := by
    rw [← ENNReal.tsum_mul_right]
    convert hq.2.2.2.2.2.2.2.2 using 1
    apply tsum_congr
    intro k
    simp only [p, mobileMass, ← show ENNReal.ofReal (1 / (4 * γ)) = z from rfl, pow_succ]
    ac_rfl
  have hm : ∑' k : ℕ, (k : ℝ≥0∞) * p (k + 1) = ENNReal.ofReal (4 * γ) := by
    calc
      _ = ((∑' k : ℕ, (k : ℝ≥0∞) * p (k + 1)) * z) * ENNReal.ofReal (4 * γ) := by
        rw [mul_assoc, hz, mul_one]
      _ = _ := by rw [hderiv, one_mul]
  change ∑' k : ℕ, (k : ℝ≥0∞) * p k = 1
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  rw [ENNReal.tsum_add, hm, show (∑' k, p (k + 1)) = ENNReal.ofReal (1 - 4 * γ) from
    mobileMass_tsum_succ hq,
    ← ENNReal.ofReal_add hγ.le (sub_nonneg.mpr (four_gamma_lt_one hq).le)]
  simp

theorem mobileOffspring_zero_pos {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) : 0 < mobileOffspring q γ hq 0 := by
  change 0 < ENNReal.ofReal (4 * γ)
  exact ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) hq.2.2.1)

theorem hUp_eq_two_mul_hDown (ℓ : ℕ) : hUp ℓ = 2 * (ℓ : ℝ) * hDown ℓ := by
  have hstep (n : ℕ) : 2 * ((n + 1 : ℕ) : ℝ) * hDown (n + 1) =
      (2 * (n : ℝ) + 1) * hDown n := by
    have hc : ((n + 1 : ℕ) : ℝ) * (Nat.centralBinom (n + 1) : ℝ) =
        2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    change 2 * ((n + 1 : ℕ) : ℝ) *
      ((Nat.centralBinom (n + 1) : ℝ) / 4 ^ (n + 1)) =
        (2 * (n : ℝ) + 1) * ((Nat.centralBinom n : ℝ) / 4 ^ n)
    rw [pow_succ]
    calc
      _ = (((n + 1 : ℕ) : ℝ) * (Nat.centralBinom (n + 1) : ℝ)) / (2 * 4 ^ n) := by ring
      _ = _ := by rw [hc]; ring
  induction ℓ with
  | zero => simp [hUp]
  | succ n =>
    rw [hUp, Finset.sum_range_succ, ← hUp, ‹hUp n = _›, hstep]
    ring

end GrowthFragmentationMartingales.P61
