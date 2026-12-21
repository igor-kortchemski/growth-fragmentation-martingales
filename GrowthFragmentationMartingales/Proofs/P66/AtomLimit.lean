/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.PartitionAsymptotic
public import GrowthFragmentationMartingales.Proofs.P66.PerimeterAtoms

@[expose] public section

open Asymptotics Filter
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.P66

/-- Power-law exponent of the perimeter weight for each rule. -/
noncomputable def perimeterWeightExponent (θ : ℝ) : PerimeterRule → ℝ
  | .infinite => 1 / 2
  | .largest => -θ - 1
  | .pointed => -(1 / 2)

/-- The three perimeter weights have asymptotic power laws. -/
theorem perimeterWeight_equivalent {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (rule : PerimeterRule) :
    ∃ B : ℝ, 0 < B ∧ (perimeterWeight rule q γ) ~[atTop]
      fun n => B * (n : ℝ) ^ perimeterWeightExponent θ rule := by
  cases rule with
  | infinite => exact ⟨2 / √Real.pi, by positivity, hUp_equivalent⟩
  | pointed => exact ⟨1 / √Real.pi, by positivity, P61.hDown_equivalent⟩
  | largest =>
    have h := cq_pos hq
    unfold cq at h
    have hc := hq.2.1
    have hγ := hq.2.2.1
    have hd := (div_pos_iff_of_pos_left (mul_pos Real.pi_pos hc)).mp h
    have hcos := pos_of_mul_pos_right hd
      (Real.Gamma_pos_of_pos (by linarith [hq.2.2.2.1])).le
    let B := c / (2 * Real.cos ((1 + θ) * Real.pi))
    refine ⟨B / γ, by dsimp [B]; positivity, ?_⟩
    have he := (unpointedPerimeterEquivalent hq).div
      (IsEquivalent.refl (u := fun _ : ℕ => γ))
    apply (he.congr_left (Eventually.of_forall fun n => ?_)).trans
      (EventuallyEq.isEquivalent (Eventually.of_forall fun n => ?_))
    · change (partWfull q n).toReal * γ ^ (n + 1) / γ =
        (partWfull q n).toReal * γ ^ n
      rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hγ.ne']
    · change (B * (n : ℝ) ^ (-θ - 1)) / γ = B / γ * (n : ℝ) ^ (-θ - 1)
      ring

/-- Rescaling an asymptotic power law at moving indices with positive
limiting relative size yields the corresponding pointwise limit. -/
theorem tendsto_rescaled_power {f : ℕ → ℝ} {a r x : ℝ} {k : ℕ → ℕ}
    (h : f ~[atTop] fun n => a * (n : ℝ) ^ r) (hx : 0 < x)
    (hk : Tendsto k atTop atTop)
    (hratio : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-r) * f (k n)) atTop (𝓝 (a * x ^ r)) := by
  have hf : Tendsto (fun n : ℕ => f n / (n : ℝ) ^ r) atTop (𝓝 a) := by
    apply (h.div (IsEquivalent.refl (u := fun n : ℕ => (n : ℝ) ^ r))).symm.tendsto_nhds
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (by exact_mod_cast hn) r).ne').symm
  apply ((hf.comp hk).mul (hratio.rpow_const (p := r) (Or.inl hx.ne'))).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ), hk.eventually (eventually_gt_atTop (0 : ℕ))]
    with n hn hkn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hkn' : 0 < (k n : ℝ) := by exact_mod_cast hkn
  change (f (k n) / (k n : ℝ) ^ r) * ((k n : ℝ) / n) ^ r = _
  rw [Real.div_rpow hkn'.le hn'.le, Real.rpow_neg hn'.le]
  field_simp [(Real.rpow_pos_of_pos hkn' r).ne', (Real.rpow_pos_of_pos hn' r).ne']

private theorem tendsto_atTop_of_positive_fraction {k : ℕ → ℕ} {x : ℝ} (hx : 0 < x)
    (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 x)) : Tendsto k atTop atTop := by
  apply tendsto_atTop.2
  intro N
  have ht := (tendsto_const_mul_atTop_of_pos (half_pos hx)).mpr
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop (N : ℝ),
    hk.eventually (lt_mem_nhds (half_lt_self hx)), eventually_gt_atTop (0 : ℕ)]
    with n hn hk' hn'
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn'
  exact_mod_cast hn.trans ((lt_div_iff₀ hnR).mp hk').le

theorem tendsto_perimeterWeight_ratio {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : PerimeterRule) {k : ℕ → ℕ} {x : ℝ}
    (hx : 0 < x) (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 x)) :
    Tendsto (fun n => perimeterWeight rule q γ (k n) / perimeterWeight rule q γ n) atTop
      (𝓝 (x ^ perimeterWeightExponent θ rule)) := by
  obtain ⟨B, hB, he⟩ := perimeterWeight_equivalent hq rule
  exact tendsto_weight_ratio hB he (tendsto_atTop_of_positive_fraction hx hk) tendsto_id hx hk

theorem toReal_perimeterAtom {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : PerimeterRule) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (perimeterAtom rule q γ n k).toReal =
      splitFactor rule n k * stepLaw q γ ((k : ℤ) - n) *
        (perimeterWeight rule q γ k / perimeterWeight rule q γ n) := by
  have hγ := hq.2.2.1
  have hf : 0 ≤ splitFactor rule n k := by
    cases rule <;> unfold splitFactor <;> split_ifs <;> norm_num
  have hs : 0 ≤ stepLaw q γ ((k : ℤ) - n) := by
    unfold stepLaw
    split <;> positivity
  have hw (j : ℕ) : 0 ≤ perimeterWeight rule q γ j := by
    cases rule with
    | infinite => unfold perimeterWeight hUp; exact Finset.sum_nonneg fun i _ => (N12.hDown_pos i).le
    | pointed => exact (N12.hDown_pos j).le
    | largest => exact (tiltedPartition_pos hq j).le
  rw [perimeterAtom, ite_eq_right hn.ne', ENNReal.toReal_ofReal
    (mul_nonneg (mul_nonneg hf hs) (div_nonneg (hw _) (hw _)))]

/-- At each positive relative step the rescaled atom converges to the
power-law density multiplied by the limiting perimeter weight ratio. -/
theorem tendsto_perimeterAtom_up {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : PerimeterRule) {k : ℕ → ℕ} {x : ℝ}
    (hx : 1 < x) (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (θ + 1) * (perimeterAtom rule q γ n (k n)).toReal)
      atTop (𝓝 (c * (x - 1) ^ (-θ - 1) * x ^ perimeterWeightExponent θ rule)) := by
  have hlarge : ∀ᶠ n in atTop, n ≤ k n := by
    filter_upwards [hk.eventually (lt_mem_nhds hx), eventually_gt_atTop (0 : ℕ)] with n hh hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact_mod_cast (one_le_div hn').mp hh.le
  have hsub : Tendsto (fun n => ((k n - n : ℕ) : ℝ) / n) atTop (𝓝 (x - 1)) := by
    apply (hk.sub tendsto_const_nhds).congr'
    filter_upwards [hlarge, eventually_gt_atTop (0 : ℕ)] with n hkn hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    change (k n : ℝ) / n - 1 = _
    rw [Nat.cast_sub hkn, sub_div, div_self hn'.ne']
  have hu := tendsto_rescaled_power (stepLaw_pos_equivalent hq) (sub_pos.mpr hx)
    (tendsto_atTop_of_positive_fraction (sub_pos.mpr hx) hsub) hsub
  have hr := tendsto_perimeterWeight_ratio hq rule (zero_lt_one.trans hx) hk
  apply (hu.mul hr).congr'
  filter_upwards [hlarge, eventually_gt_atTop (0 : ℕ)] with n hkn hn
  have hf : splitFactor rule n (k n) = 1 := by cases rule <;> simp [splitFactor, show n ≤ 2 * k n by omega]
  rw [toReal_perimeterAtom hq rule hn, hf, one_mul, ← Int.natCast_sub hkn]
  change ((n : ℝ) ^ (-(-θ - 1)) * _) * _ = _
  rw [show -(-θ - 1) = θ + 1 by ring, mul_assoc]

/-- The locally largest rule truncates the negative jumps below ratio one half. -/
noncomputable def limitSplitFactor (rule : PerimeterRule) (x : ℝ) : ℝ :=
  match rule with
  | .largest => if 1 / 2 < x then 1 else 0
  | _ => 1

private theorem eventually_splitFactor (rule : PerimeterRule) {k : ℕ → ℕ} {x : ℝ}
    (hx : x ≠ 1 / 2) (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 x)) :
    ∀ᶠ n in atTop, splitFactor rule n (k n) = limitSplitFactor rule x := by
  cases rule with
  | infinite => exact Eventually.of_forall fun _ => rfl
  | pointed => exact Eventually.of_forall fun _ => rfl
  | largest =>
    by_cases h : 1 / 2 < x
    · filter_upwards [hk.eventually (lt_mem_nhds h), eventually_gt_atTop (0 : ℕ)] with n hratio hn
      have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
      have hh := (lt_div_iff₀ hn').mp hratio
      have hcut : n ≤ 2 * k n := by exact_mod_cast (show (n : ℝ) ≤ 2 * k n by linarith)
      simp only [splitFactor, limitSplitFactor, ite_eq_left hcut, ite_eq_left h]
    · have hlt : x < 1 / 2 := lt_of_le_of_ne (le_of_not_gt h) hx
      have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hratio : Tendsto (fun n : ℕ => (2 * (k n : ℝ) + 1) / n) atTop (𝓝 (2 * x)) := by
        simpa only [add_div, mul_div_assoc, one_div, add_zero] using (hk.const_mul 2).add hinv
      filter_upwards [hratio.eventually_lt_const (show 2 * x < 1 by linarith),
        eventually_gt_atTop (0 : ℕ)] with n hn hn'
      have hnR : 0 < (n : ℝ) := by exact_mod_cast hn'
      have hcut : 2 * k n + 1 < n := by
        have hh := (div_lt_iff₀ hnR).mp hn
        rw [one_mul] at hh
        exact_mod_cast hh
      simp only [splitFactor, limitSplitFactor, ite_eq_right h, ite_eq_right (show ¬ n ≤ 2 * k n by omega),
        ite_eq_right (show ¬ n = 2 * k n + 1 by omega)]

/-- At each positive arrival ratio below one, away from a tie, the rescaled
atom converges to the negative-step density with its weight and split factor. -/
theorem tendsto_perimeterAtom_down {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : PerimeterRule) {k : ℕ → ℕ} {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hhalf : x ≠ 1 / 2)
    (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (θ + 1) * (perimeterAtom rule q γ n (k n)).toReal)
      atTop (𝓝 (limitSplitFactor rule x *
        (c / Real.cos ((1 + θ) * Real.pi) * (1 - x) ^ (-θ - 1) *
          x ^ perimeterWeightExponent θ rule))) := by
  have hsmall : ∀ᶠ n in atTop, k n < n := by
    filter_upwards [hk.eventually_lt_const hx1, eventually_gt_atTop (0 : ℕ)] with n hh hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact_mod_cast (div_lt_one hn').mp hh
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsub : Tendsto (fun n => ((n - k n - 1 : ℕ) : ℝ) / n) atTop (𝓝 (1 - x)) := by
    have hb : Tendsto (fun n => 1 - (k n : ℝ) / n - (n : ℝ)⁻¹) atTop (𝓝 (1 - x)) := by
      simpa only [sub_zero] using (tendsto_const_nhds.sub hk).sub hinv
    apply hb.congr'
    filter_upwards [hsmall, eventually_gt_atTop (0 : ℕ)] with n hkn hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Nat.cast_sub (show 1 ≤ n - k n by omega), Nat.cast_sub hkn.le, Nat.cast_one, sub_div,
      sub_div, div_self hn'.ne', one_div]
  have hu := tendsto_rescaled_power (stepLaw_neg_equivalent hq) (sub_pos.mpr hx1)
    (tendsto_atTop_of_positive_fraction (sub_pos.mpr hx1) hsub) hsub
  have hr := tendsto_perimeterWeight_ratio hq rule hx0 hk
  apply ((hu.mul hr).const_mul (limitSplitFactor rule x)).congr'
  filter_upwards [hsmall, eventually_gt_atTop (0 : ℕ), eventually_splitFactor rule hhalf hk]
    with n hkn hn hf
  have he : (k n : ℤ) - n = -((n - k n - 1 : ℕ) : ℤ) - 1 := by omega
  rw [toReal_perimeterAtom hq rule hn, hf, he]
  change limitSplitFactor rule x * (((n : ℝ) ^ (-(-θ - 1)) * _) * _) = _
  rw [show -(-θ - 1) = θ + 1 by ring]
  ring

end GrowthFragmentationMartingales.P66
