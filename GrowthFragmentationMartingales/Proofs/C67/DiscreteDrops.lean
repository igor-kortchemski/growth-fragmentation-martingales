/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.FiniteHorizon
public import Mathlib.Topology.Order.DenselyOrdered

@[expose] public section

open Filter Set Topology
open scoped NNReal

namespace GrowthFragmentationMartingales.C67

/-- A positive live drop of a discretely sampled path is an actual
one-step transition, at the exact grid time. -/
theorem live_drop_on_grid (a : ℕ → ℝ) {v : ℝ} (hv : 0 < v) {t : ℝ≥0}
    (h : 0 < negJump (fun s => a ⌊v * (s : ℝ)⌋₊) t) :
    ∃ i : ℕ, v * (t : ℝ) = (i : ℝ) + 1 ∧
      0 < a (i + 1) ∧
      negJump (fun s => a ⌊v * (s : ℝ)⌋₊) t = a i - a (i + 1) := by
  let f (s : ℝ≥0) : ℝ := a ⌊v * (s : ℝ)⌋₊
  change 0 < negJump f t at h
  have ht : 0 < t := by
    by_contra ht
    have hz : t = 0 := le_antisymm (not_lt.mp ht) zero_le
    subst t
    have hl := leftLim_eq_of_isBot (f := f) (show IsBot (0 : ℝ≥0) from isBot_bot)
    simp [negJump, hl] at h
  let : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  let x := v * (t : ℝ)
  let n := ⌊x⌋₊
  have hx : 0 < x := mul_pos hv (by exact_mod_cast ht)
  have hn : (n : ℝ) ≤ x := Nat.floor_le hx.le
  have hleft (k : ℕ) (hl : (k : ℝ) < x) (hu : x ≤ (k : ℝ) + 1) :
      Function.leftLim f t = a k := by
    apply leftLim_eq_of_tendsto
    have hc : Continuous (fun s : ℝ≥0 => v * (s : ℝ)) := by fun_prop
    have he : ∀ᶠ s : ℝ≥0 in 𝓝[<] t, v * (s : ℝ) ∈ Ioi (k : ℝ) :=
      (hc.continuousAt (x := t)).continuousWithinAt.eventually (Ioi_mem_nhds hl)
    have hbelow : ∀ᶠ s in 𝓝[<] t, s ∈ Iio t := self_mem_nhdsWithin
    apply tendsto_const_nhds.congr'
    filter_upwards [he, hbelow] with s hst hbelow
    have hs : (k : ℝ) < v * (s : ℝ) := hst
    have hu' : v * (s : ℝ) < (k : ℝ) + 1 :=
      (mul_lt_mul_of_pos_left (by exact_mod_cast hbelow) hv).trans_le hu
    change a k = a ⌊v * (s : ℝ)⌋₊
    rw [(Nat.floor_eq_iff (mul_nonneg hv.le (NNReal.coe_nonneg _))).mpr ⟨hs.le, hu'⟩]
  have heq : (n : ℝ) = x := by
    by_contra hh
    have hf := hleft n (lt_of_le_of_ne hn hh) (Nat.lt_floor_add_one x).le
    have hft : f t = a n := rfl
    simp [negJump, hf, hft] at h
  have hn0 : 0 < n := by exact_mod_cast (heq ▸ hx : 0 < (n : ℝ))
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
  have hei : x = (i : ℝ) + 1 := by rw [← heq, hi, Nat.cast_succ]
  have hf := hleft i (by rw [hei]; linarith) hei.le
  have hft : f t = a (i + 1) := congrArg a hi
  have hpos : 0 < f t ∧ f t < Function.leftLim f t := by
    by_contra hn'
    simp [negJump, hn'] at h
  refine ⟨i, hei, hft ▸ hpos.1, ?_⟩
  change negJump f t = _
  rw [negJump, ite_eq_left hpos, hf, hft]

end GrowthFragmentationMartingales.C67
