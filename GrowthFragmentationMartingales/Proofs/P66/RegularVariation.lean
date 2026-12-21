/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Defs.Maps
public import SelfSimilarMarkovChains.MainStatements
public import Mathlib.Topology.Order.LiminfLimsup

public section

open Asymptotics Filter Set
open scoped NNReal Topology

namespace GrowthFragmentationMartingales.P66

/-- The time multiplier of Proposition 6.6 is positive throughout the weight class. -/
theorem cq_pos {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) :
    0 < cq c θ := by
  have hc := hq.2.1
  have hθ₁ := hq.2.2.2.1
  have hθ₂ := hq.2.2.2.2.1
  have hcos : 0 < Real.cos ((1 + θ) * Real.pi) := by
    rw [show (1 + θ) * Real.pi = (θ - 1) * Real.pi + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · nlinarith [mul_pos (sub_pos.mpr hθ₁) Real.pi_pos]
    · nlinarith [mul_pos (sub_pos.mpr hθ₂) Real.pi_pos]
  exact div_pos (mul_pos Real.pi_pos hc)
    (mul_pos (Real.Gamma_pos_of_pos (by linarith)) hcos)

/-- The clock of Proposition 6.6 is regularly varying, including at the Cauchy index. -/
theorem isScale_rpow {θ : ℝ} (hθ : 0 < θ) :
    SelfSimilarMarkovChains.IsScale θ (fun n : ℕ => (n : ℝ) ^ θ) := by
  refine ⟨hθ, fun n hn => Real.rpow_pos_of_pos (by exact_mod_cast hn) _, ?_⟩
  intro x hx
  have h := (tendsto_nat_floor_mul_div_atTop hx.le).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  exact (h.rpow_const (p := θ) (Or.inl hx.ne')).congr fun _ =>
    Real.div_rpow (by positivity) (by positivity) _

/-- The clock expressed on perimeter states translated by one. -/
noncomputable def shiftedScale (θ : ℝ) (n : ℕ) : ℝ :=
  (↑(max (n - 1) 1) : ℝ) ^ θ

/-- At every positive perimeter this clock uses the original time scaling. -/
theorem shiftedScale_succ (θ : ℝ) {n : ℕ} (hn : 0 < n) :
    shiftedScale θ (n + 1) = (n : ℝ) ^ θ := by
  rw [shiftedScale, Nat.add_sub_cancel, max_eq_left (show 1 ≤ n from hn)]

/-- The translated clock is bounded by the power scale at each positive state. -/
theorem shiftedScale_le_rpow {θ : ℝ} (hθ : 0 ≤ θ) {n : ℕ} (hn : 0 < n) :
    shiftedScale θ n ≤ (n : ℝ) ^ θ := by
  unfold shiftedScale
  exact Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast max_le (Nat.sub_le n 1) (show 1 ≤ n from hn)) hθ

/-- The clock expressed on perimeter states translated by one is asymptotic to the original. -/
theorem tendsto_shiftedScale_div_rpow (θ : ℝ) :
    Tendsto (fun n : ℕ => shiftedScale θ n / (n : ℝ) ^ θ) atTop (𝓝 1) := by
  have hu : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hv : Tendsto (fun n : ℕ => 1 - (n : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hu
  rw [sub_zero] at hv
  have hp := hv.rpow_const (p := θ) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hp
  apply hp.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₂ : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr hn₁
  rw [shiftedScale, max_eq_left (show 1 ≤ n - 1 by omega), Nat.cast_sub (show 1 ≤ n by omega),
    Nat.cast_one, ← Real.div_rpow hn₂ hn'.le]
  congr 1
  field_simp

/-- Translating the perimeter state by one preserves the regular variation index. -/
theorem isScale_shifted {θ : ℝ} (hθ : 0 < θ) :
    SelfSimilarMarkovChains.IsScale θ (shiftedScale θ) := by
  have hpos (n : ℕ) : 0 < shiftedScale θ n := by
    unfold shiftedScale
    exact Real.rpow_pos_of_pos
      (by exact_mod_cast zero_lt_one.trans_le (le_max_right (n - 1) 1)) _
  have heq := tendsto_shiftedScale_div_rpow θ
  refine ⟨hθ, fun n _ => hpos n, ?_⟩
  intro x hx
  have hm := tendsto_nat_floor_mul_atTop x hx
  have h := ((heq.comp hm).mul ((isScale_rpow hθ).regularlyVarying x hx)).div heq one_ne_zero
  rw [one_mul, div_one] at h
  apply h.congr'
  filter_upwards [hm.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hn₁ hn₂
  change (shiftedScale θ ⌊x * n⌋₊ / (⌊x * n⌋₊ : ℝ) ^ θ *
    ((⌊x * n⌋₊ : ℝ) ^ θ / (n : ℝ) ^ θ)) / (shiftedScale θ n / (n : ℝ) ^ θ) = _
  have h₁ : 0 < (⌊x * n⌋₊ : ℝ) := by exact_mod_cast (show 0 < ⌊x * n⌋₊ by omega)
  have h₂ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  field_simp [(Real.rpow_pos_of_pos h₁ θ).ne', (Real.rpow_pos_of_pos h₂ θ).ne', (hpos n).ne']

private theorem rpow_succ_equivalent (r : ℝ) : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (r)) ~[atTop]
    fun k => (k : ℝ) ^ (r) := by
  have h := (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_add 1
  rw [add_zero] at h
  apply isEquivalent_of_tendsto_one
  have hr := h.rpow_const (p := r) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hr
  apply hr.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hratio : 1 + (k : ℝ)⁻¹ = ((k + 1 : ℕ) : ℝ) / k := by
    push_cast
    field_simp
  change (1 + (k : ℝ)⁻¹) ^ r = ((k + 1 : ℕ) : ℝ) ^ r / (k : ℝ) ^ r
  rw [hratio, Real.div_rpow (by positivity) hk'.le]

/-- The nonnegative step atoms have the power-law equivalent from the weights. -/
theorem stepLaw_pos_equivalent {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) :
    (fun k : ℕ => stepLaw q γ (k : ℤ)) ~[atTop]
      fun k => c * (k : ℝ) ^ (-θ - 1) := by
  have hγ := hq.2.2.1
  have hw := hq.2.2.2.2.2.1
  have hs : Tendsto (fun k : ℕ => k + 1) atTop atTop :=
    tendsto_add_atTop_nat 1
  have h := (hw.comp_tendsto hs).mul
    (IsEquivalent.refl (u := fun k : ℕ => γ ^ (-(k : ℤ))))
  have heq : ∀ k : ℕ, stepLaw q γ (k : ℤ) =
      (q (k + 1) : ℝ) * γ ^ (-(k : ℤ)) := by
    intro k
    simp [stepLaw]
  apply (h.congr_left (Eventually.of_forall fun k => (heq k).symm)).trans
  refine (Filter.EventuallyEq.isEquivalent (u := _) (v := fun k : ℕ =>
    c * ((k + 1 : ℕ) : ℝ) ^ (-θ - 1)) ?_).trans
      ((IsEquivalent.refl (u := fun _ : ℕ => c)).mul (rpow_succ_equivalent _))
  apply Eventually.of_forall
  intro k
  change c * γ ^ (k + 1 - 1) * ((k + 1 : ℕ) : ℝ) ^ (-θ - 1) * γ ^ (-(k : ℤ)) =
    c * ((k + 1 : ℕ) : ℝ) ^ (-θ - 1)
  rw [Nat.add_sub_cancel, zpow_neg, zpow_natCast]
  field_simp

private theorem tendsto_div_rpow {f : ℕ → ℝ} {a r : ℝ}
    (h : f ~[atTop] fun n => a * (n : ℝ) ^ r) :
    Tendsto (fun n : ℕ => f n / (n : ℝ) ^ r) atTop (𝓝 a) := by
  apply (h.div (IsEquivalent.refl (u := fun n : ℕ => (n : ℝ) ^ r))).symm.tendsto_nhds
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (by exact_mod_cast hn) r).ne').symm

/-- The ratio of asymptotic power-law weights converges along any positive limiting
ratio of indices. -/
theorem tendsto_weight_ratio {ι : Type*} {l : Filter ι} {f : ℕ → ℝ} {a r x : ℝ} {m n : ι → ℕ}
    (ha : 0 < a) (h : f ~[atTop] fun k => a * (k : ℝ) ^ r)
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop)
    (hx : 0 < x) (hindex : Tendsto (fun i => (m i : ℝ) / n i) l (𝓝 x)) :
    Tendsto (fun i => f (m i) / f (n i)) l (𝓝 (x ^ r)) := by
  have ht := (((tendsto_div_rpow h).comp hm).div ((tendsto_div_rpow h).comp hn) ha.ne').mul
    (hindex.rpow_const (p := r) (Or.inl hx.ne'))
  rw [div_self ha.ne', one_mul] at ht
  have hfn : ∀ᶠ i in l, 0 < f (n i) :=
    hn.eventually (h.eventually_pos ((eventually_gt_atTop (0 : ℕ)).mono fun k hk =>
      mul_pos ha (Real.rpow_pos_of_pos (by exact_mod_cast hk) _)))
  apply ht.congr'
  filter_upwards [hfn, hm.eventually (eventually_gt_atTop (0 : ℕ)),
    hn.eventually (eventually_gt_atTop (0 : ℕ))] with i hfi hmi hni
  have hm' : 0 < (m i : ℝ) := by exact_mod_cast hmi
  have hn' : 0 < (n i : ℝ) := by exact_mod_cast hni
  change (f (m i) / (m i : ℝ) ^ r) / (f (n i) / (n i : ℝ) ^ r) * ((m i : ℝ) / n i) ^ r = _
  rw [Real.div_rpow hm'.le hn'.le]
  field_simp [hfi.ne', (Real.rpow_pos_of_pos hm' r).ne', (Real.rpow_pos_of_pos hn' r).ne']

/-- An asymptotic power law gives an upper bound uniform over all positive indices. -/
theorem power_upper_bound {f : ℕ → ℝ} {a r : ℝ}
    (h : f ~[atTop] fun n => a * (n : ℝ) ^ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → f n ≤ C * (n : ℝ) ^ r := by
  have ht := tendsto_div_rpow h
  obtain ⟨B, hB⟩ := ht.bddAbove_range
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro n hn
  apply (div_le_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast hn) r)).mp
  exact (hB (mem_range_self n)).trans (le_max_left _ _)

/-- A positive asymptotic power law controls the ratio at every pair of positive indices. -/
theorem power_ratio_bound {f : ℕ → ℝ} {a r : ℝ} (ha : 0 < a)
    (hf : ∀ n : ℕ, 0 < n → 0 < f n) (h : f ~[atTop] fun n => a * (n : ℝ) ^ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 0 < m → 0 < n →
      f m / f n ≤ C * ((m : ℝ) / n) ^ r := by
  obtain ⟨A, hA, upper⟩ := power_upper_bound h
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ r / f n) atTop (𝓝 a⁻¹) :=
    ((tendsto_div_rpow h).inv₀ ha.ne').congr fun n => inv_div _ _
  obtain ⟨B, hB⟩ := ht.bddAbove_range
  refine ⟨A * max B 1, mul_pos hA (zero_lt_one.trans_le (le_max_right _ _)), ?_⟩
  intro m n hm hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn_pow : 0 < (n : ℝ) ^ r := Real.rpow_pos_of_pos hn' _
  have hlower : (n : ℝ) ^ r ≤ max B 1 * f n :=
    (div_le_iff₀ (hf n hn)).mp ((hB (mem_range_self n)).trans (le_max_left _ _))
  apply (div_le_iff₀ (hf n hn)).mpr
  rw [Real.div_rpow (by positivity) hn'.le]
  calc
    f m ≤ A * (m : ℝ) ^ r := upper m hm
    _ ≤ A * (m : ℝ) ^ r * (max B 1 * f n / (n : ℝ) ^ r) :=
      le_mul_of_one_le_right (by positivity) ((one_le_div hn_pow).mpr hlower)
    _ = _ := by ring

/-- The positive atoms of the common step law satisfy a uniform power-law bound. -/
theorem stepLaw_pos_bound {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k →
      stepLaw q γ (k : ℤ) ≤ C * (k : ℝ) ^ (-θ - 1) :=
  power_upper_bound (stepLaw_pos_equivalent hq)

end GrowthFragmentationMartingales.P66
