/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Defs.CellSystem

/-!
# From integer-time growth and small block oscillations to continuous-time drift
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal Topology

namespace GrowthFragmentationMartingales.DriverLLN

/-- Positive integer-time growth and `Mₙ = o(n)` control of consecutive integer blocks imply
continuous-time divergence to `+∞`. -/
theorem tendsto_atTop_of_nat_div_of_block_div {f : Path} {M : ℕ → ℝ} {d : ℝ} (hd : 0 < d)
    (hbound : ∀ n : ℕ, ∀ t : ℝ≥0, n ≤ t → t < n + 1 → |f t - f n| ≤ M n)
    (hf : Tendsto (fun n : ℕ => f n / (n : ℝ)) atTop (𝓝 d))
    (hM : Tendsto (fun n : ℕ => M n / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto f atTop atTop := by
  have hev : ∀ᶠ n : ℕ in atTop, d / 2 < f n / (n : ℝ) ∧ M n / (n : ℝ) < d / 4 ∧ 1 ≤ n :=
    (hf.eventually (Ioi_mem_nhds (half_lt_self hd))).and
      ((hM.eventually (Iio_mem_nhds (show (0 : ℝ) < d / 4 by positivity))).and
        (eventually_ge_atTop 1))
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  apply tendsto_atTop.mpr
  intro b
  let T : ℝ≥0 := ⟨(N : ℝ) + 1 + 4 * |b| / d + 4, by positivity⟩
  filter_upwards [eventually_ge_atTop T] with t ht
  let n : ℕ := ⌊(t : ℝ)⌋₊
  have htR : (T : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hnt : (n : ℝ≥0) ≤ t := by
    exact_mod_cast (Nat.floor_le (by positivity : (0 : ℝ) ≤ (t : ℝ)))
  have htn : t < (n : ℝ≥0) + 1 := by
    exact_mod_cast (Nat.lt_floor_add_one (t : ℝ))
  have hbnt := hbound n t hnt htn
  have hn : N ≤ n := by
    apply Nat.le_floor
    dsimp [T] at htR
    have hr : (N : ℝ) ≤ (N : ℝ) + 1 + 4 * |b| / d + 4 := by
      have hnonneg : 0 ≤ 4 * |b| / d := div_nonneg (by positivity) hd.le
      linarith
    exact hr.trans htR
  have hnpos : 0 < n := Nat.zero_lt_one.trans_le (hN n hn).2.2
  have hnposR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hfn := (hN n hn).1
  have hMn := (hN n hn).2.1
  have hfn' : d * n / 2 < f n := by
    have hfn'' := (lt_div_iff₀ hnposR).mp hfn
    nlinarith
  have hMn' : M n < d * n / 4 := by
    rw [div_lt_iff₀ hnposR] at hMn
    nlinarith
  have hb : 4 * |b| ≤ d * n := by
    have hb' : 4 * |b| / d ≤ (n : ℝ) := by
      dsimp [T] at htR
      have hfloor : (N : ℝ) + 1 + 4 * |b| / d + 4 ≤ (n : ℝ) + 1 :=
        htR.trans (by exact_mod_cast htn.le)
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith
    have hb'' := (div_le_iff₀ hd).mp hb'
    nlinarith
  have hb'M : |f t - f n| ≤ M n := hbnt
  have habs : -(M n) ≤ f t - f n := neg_le_of_abs_le hb'M
  have hb_abs : |b| ≤ d * n / 4 := by linarith
  have hb_le : b ≤ d * n / 4 := (le_abs_self b).trans hb_abs
  linarith

end GrowthFragmentationMartingales.DriverLLN
