/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.DiscoveryBounds
public import Mathlib.Analysis.Normed.Group.Tannery

public section

open Filter
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.InfBoltzmann

open P61

private theorem hDown_nonneg (k : ℕ) : 0 ≤ hDown k := by unfold hDown; positivity

theorem hDown_antitone : Antitone hDown := by
  apply antitone_nat_of_succ_le
  intro n
  have hh : hUp (n + 1) = hUp n + hDown n := by
    simp only [hUp, Finset.sum_range_succ]
  rw [hUp_eq_two_mul_hDown (n + 1), hUp_eq_two_mul_hDown n, Nat.cast_add, Nat.cast_one] at hh
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 * ((n : ℝ) + 1) by positivity)
  rw [hh]
  nlinarith [hDown_nonneg n]

private theorem central_choose_succ (j : ℕ) :
    Nat.choose (2 * (j + 1)) (j + 1) = 2 * Nat.choose (2 * j + 1) (j + 1) := by
  rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.choose_succ_succ]
  have h := Nat.choose_symm (n := 2 * j + 1) (k := j + 1) (by omega)
  rw [show 2 * j + 1 - (j + 1) = j by omega] at h
  change (2 * j + 1).choose j + (2 * j + 1).choose (j + 1) = _
  omega

private theorem mobileMass_real_eq {q : ℕ → ℝ≥0} {γ : ℝ} (hγ : 0 < γ) (j : ℕ) :
    hDown (j + 1) * γ ^ (-((j + 1 : ℕ) : ℤ)) * (q (j + 1) : ℝ) =
      (2 / (4 * γ)) * (mobileMass q γ (j + 1)).toReal := by
  rw [← boundary_coefficient, central_choose_succ]
  simp only [mobileMass, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (show 0 ≤ 1 / (4 * γ) by positivity),
    Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  ring

/-- The critical first moment of the mobile offspring distribution supplies
a summable bound for the discovery weights at any fixed initial perimeter. -/
theorem summable_discovery_weights {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {m : ℕ} (hm : 0 < m) :
    Summable (fun j : ℕ => (q (j + 1) : ℝ) * (hUp (m + j) * γ ^ (-((m + j : ℕ) : ℤ)))) := by
  let w (j : ℕ) := (mobileMass q γ (j + 1)).toReal
  have hγ := hq.2.2.1
  have hsum : Summable w := ENNReal.summable_toReal (by rw [mobileMass_tsum_succ hq]; simp)
  have hcrit : (∑' j : ℕ, mobileMass q γ (j + 1) * (j : ℝ≥0∞) *
      ENNReal.ofReal (1 / (4 * γ))) = 1 := by
    simpa only [mobileMass, pow_succ, mul_assoc, mul_comm, mul_left_comm] using hq.2.2.2.2.2.2.2.2
  have hweight : (∑' j : ℕ, mobileMass q γ (j + 1) * (j : ℝ≥0∞)) ≠ ∞ := by
    intro ht
    rw [ENNReal.tsum_mul_right, ht] at hcrit
    have hz : ENNReal.ofReal (1 / (4 * γ)) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    rw [ENNReal.top_mul hz] at hcrit
    exact ENNReal.top_ne_one hcrit
  have hjw : Summable (fun j : ℕ => (j : ℝ) * w j) := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_comm, w] using
      ENNReal.summable_toReal hweight
  let C := 2 * γ ^ (-((m - 1 : ℕ) : ℤ)) * (2 / (4 * γ))
  have hs : Summable (fun j : ℕ => C * (((m : ℝ) + j) * w j)) := by
    simp only [add_mul]
    exact ((hsum.mul_left (m : ℝ)).add hjw).mul_left C
  apply hs.of_nonneg_of_le
  · intro j
    rw [hUp_eq_two_mul_hDown]
    exact mul_nonneg (NNReal.coe_nonneg _)
      (mul_nonneg (mul_nonneg (by positivity) (hDown_nonneg _)) (by positivity))
  · intro j
    have hpow : γ ^ (-((m + j : ℕ) : ℤ)) =
        γ ^ (-((m - 1 : ℕ) : ℤ)) * γ ^ (-((j + 1 : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hγ.ne']
      congr 1
      omega
    rw [hUp_eq_two_mul_hDown, hpow, Nat.cast_add]
    calc
      _ = (2 * γ ^ (-((m - 1 : ℕ) : ℤ)) * ((m : ℝ) + j)) *
          (hDown (m + j) * γ ^ (-((j + 1 : ℕ) : ℤ)) * (q (j + 1) : ℝ)) := by ring
      _ ≤ (2 * γ ^ (-((m - 1 : ℕ) : ℤ)) * ((m : ℝ) + j)) *
          (hDown (j + 1) * γ ^ (-((j + 1 : ℕ) : ℤ)) * (q (j + 1) : ℝ)) := by
        gcongr
        exact hDown_antitone (by omega)
      _ = _ := by rw [mobileMass_real_eq hγ]; dsimp [C, w]; ring

/-- Discovery coefficients can be summed before taking the large-size limit
when the newly discovered face meets a single unfilled hole. -/
theorem tendsto_discovery_sum {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {m ℓ : ℕ} (hm : 0 < m) (hℓ : 0 < ℓ) (s : ℕ) :
    Tendsto (fun N => ∑' j : ℕ, (q (j + 1) : ℝ) *
      ((partW q (m + j) (N - s)).toReal / (partW q ℓ N).toReal)) atTop
      (𝓝 (∑' j : ℕ, (q (j + 1) : ℝ) *
        ((hUp (m + j) * γ ^ (-((m + j : ℕ) : ℤ))) / (hUp ℓ * γ ^ (-(ℓ : ℤ)))))) := by
  obtain ⟨C, hC, hbound⟩ := partW_uniform_perimeter_bound hq hℓ
  obtain ⟨D, hD, hratio⟩ := P63.partW_ratio_le_of_linear_size hq hℓ hℓ
    (D := 2) (by norm_num)
  refine tendsto_tsum_of_dominated_convergence
    ((summable_discovery_weights hq hm).mul_left (C * D)) (fun j => ?_) ?_
  · exact (P63.partW_sub_ratio_tendsto hq (by omega : 0 < m + j) hℓ s).const_mul _
  · filter_upwards [(tendsto_sub_atTop_nat s).eventually hbound, hratio,
        eventually_ge_atTop (2 * s)] with N hbound hratio hN j
    have hsize : (N : ℝ) + 1 ≤ 2 * (((N - s : ℕ) : ℝ) + 1) := by
      have hh : s ≤ N := by omega
      rw [Nat.cast_sub hh]
      have hN' : (2 : ℝ) * s ≤ N := by exact_mod_cast hN
      linarith
    have hnon : 0 ≤ hUp (m + j) * γ ^ (-((m + j : ℕ) : ℤ)) :=
      mul_nonneg (P63.hUp_pos (by omega)).le (zpow_nonneg hq.2.2.1.le _)
    have hb := div_le_div_of_nonneg_right (hbound (m + j) (by omega))
      (ENNReal.toReal_nonneg (a := partW q ℓ N))
    rw [mul_div_assoc] at hb
    have hlim := hb.trans (mul_le_mul_of_nonneg_left (hratio (N - s) hsize) (mul_nonneg hC hnon))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (div_nonneg
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg))]
    exact (mul_le_mul_of_nonneg_left hlim (NNReal.coe_nonneg _)).trans_eq (by ring)

/-- The arithmetic factor for an oriented adjacent identification in a
marked hole is uniformly bounded below away from perimeter one. -/
theorem adjacent_identification_factor_lower_bound {γ : ℝ} (hγ : 0 ≤ γ)
    {m : ℕ} (hm : 2 ≤ m) :
    γ / 2 ≤ γ * (hUp (m - 1) / hUp m) := by
  have hp := P63.hUp_pos (by omega : 0 < m)
  have hc : (m : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hd : hDown m ≤ hDown (m - 1) := hDown_antitone (Nat.sub_le _ _)
  have h : (1 : ℝ) / 2 ≤ hUp (m - 1) / hUp m := by
    apply (le_div_iff₀ hp).mpr
    rw [hUp_eq_two_mul_hDown m, hUp_eq_two_mul_hDown (m - 1)]
    calc
      _ = (m : ℝ) * hDown m := by ring
      _ ≤ (2 * ((m - 1 : ℕ) : ℝ)) * hDown m :=
        mul_le_mul_of_nonneg_right hc (hDown_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
  simpa only [mul_one_div, mul_one] using mul_le_mul_of_nonneg_left h hγ

end GrowthFragmentationMartingales.InfBoltzmann
