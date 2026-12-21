/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Defs.Maps
public import BGW.Probability.MassPartition

public section

open Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.T68

open BGW.Probability

private theorem threshold_iff {p : ℝ} (y : EllDec p) (a : ℝ) (i : ℕ) :
    a < y i ↔ ((i+1 : ℕ) : ℕ∞) ≤ {k | a < y k}.encard := by
  constructor
  · intro h
    rw [← Nat.encard_range (i+1)]
    exact encard_mono (fun k hk => h.trans_le (y.2.1 (Nat.le_of_lt_succ hk)))
  · intro h
    by_contra hn
    have H : {k | a < y k}.encard ≤ (i : ℕ∞) := by
      rw [← Nat.encard_range i]
      apply encard_mono
      intro k hk
      exact lt_of_not_ge (fun hki => hn (hk.trans_le (y.2.1 hki)))
    exact Nat.not_succ_le_self i (by exact_mod_cast h.trans H)

theorem ranked_le_of_counts {p : ℝ} {y z : EllDec p}
    (h : ∀ a : ℝ, 0 < a → {i | a < y i}.encard ≤ {i | a < z i}.encard) (i : ℕ) :
    y i ≤ z i := by
  by_contra! hlt
  obtain ⟨a, hza, hay⟩ := exists_between hlt
  have ha := (z.2.2 i).trans_lt hza
  exact hza.not_ge ((threshold_iff z a i).mpr (((threshold_iff y a i).mp hay).trans (h a ha))).le

/-- Summability of the powers gives the specified decreasing rearrangement
and ensures that it preserves the total power mass. -/
theorem rankFamily_spec_and_sum {J : Type*} {p : ℝ} (hp : 1 ≤ p)
    (x : J → ℝ) (hx : ∀ j, 0 ≤ x j) (hs : Summable fun j => x j ^ p) :
    (∀ a : ℝ, 0 < a → {i | a < rankFamily p x i}.encard = {j | a < x j}.encard) ∧
      (∑' i, rankFamily p x i ^ p) = ∑' j, x j ^ p := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let m (j : J) : ℝ≥0 := ⟨x j ^ p, Real.rpow_nonneg (hx j) _⟩
  have hm : Summable m := NNReal.summable_coe.mp hs
  let r (i : ℕ) : ℝ := ((rankedMasses m i : ℝ≥0) : ℝ) ^ p⁻¹
  have hr0 (i : ℕ) : 0 ≤ r i := Real.rpow_nonneg (rankedMasses m i).2 _
  have hrp (i : ℕ) : r i ^ p = (rankedMasses m i : ℝ) := by
    calc
      r i ^ p = (rankedMasses m i : ℝ) ^ (p⁻¹*p) :=
        (Real.rpow_mul (rankedMasses m i).2 _ _).symm
      _ = _ := by rw [inv_mul_cancel₀ hp0.ne', Real.rpow_one]
  have hr : Memℓp r (ENNReal.ofReal (max 1 p)) := by
    apply memℓp_gen
    simpa only [max_eq_right hp, ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg (hr0 _), hrp]
      using NNReal.summable_coe.mpr (summable_rankedMasses hm)
  let y : EllDec p := ⟨⟨r, hr⟩, fun i j hij =>
    Real.rpow_le_rpow (rankedMasses m j).2 (NNReal.coe_le_coe.mpr (antitone_rankedMasses hij))
      (inv_nonneg.mpr hp0.le), hr0⟩
  have hcounts (a : ℝ) (ha : 0 < a) : {i | a < y i}.encard = {j | a < x j}.encard := by
    let A : ℝ≥0 := ⟨a ^ p, Real.rpow_nonneg ha.le _⟩
    have hA : 0 < A := Real.rpow_pos_of_pos ha _
    have hl : {i | a < y i} = {i | A < rankedMasses m i} := by
      ext i
      change a < r i ↔ a ^ p < (rankedMasses m i : ℝ)
      rw [← hrp]
      exact (Real.rpow_lt_rpow_iff ha.le (hr0 i) hp0).symm
    have hh : {j | a < x j} = {j | A < m j} := by
      ext j
      exact (Real.rpow_lt_rpow_iff ha.le (hx j) hp0).symm
    rw [hl, hh]
    exact exceedance_rankedMasses hm hA
  have hex : ∃ z : EllDec p, ∀ a : ℝ, 0 < a → {i | a < z i}.encard = {j | a < x j}.encard :=
    ⟨y, hcounts⟩
  have hspec := hex.choose_spec
  have hy : hex.choose = y := by
    apply DFunLike.ext
    intro i
    exact le_antisymm (ranked_le_of_counts (fun a ha => (hspec a ha).trans_le (hcounts a ha).symm.le) i)
      (ranked_le_of_counts (fun a ha => (hcounts a ha).trans_le (hspec a ha).symm.le) i)
  unfold rankFamily
  rw [dite_eq_left hex, hy]
  refine ⟨hcounts, ?_⟩
  change (∑' i, r i ^ p) = ∑' j, x j ^ p
  simp only [hrp]
  exact tsum_coe_rankedMasses hm

private theorem sub_rpow_le_sub {p a b : ℝ} (hp : 1 ≤ p) (hb : 0 ≤ b) (h : b ≤ a) :
    (a-b)^p ≤ a^p - b^p := by
  have ha : 0 ≤ a := hb.trans h
  have h₁ : (a-b) ^ (p-1) ≤ a ^ (p-1) :=
    Real.rpow_le_rpow (sub_nonneg.mpr h) (by linarith) (by linarith)
  have h₂ : b ^ (p-1) ≤ a ^ (p-1) := Real.rpow_le_rpow hb h (by linarith)
  have H (z : ℝ) (hz : 0 ≤ z) : z^p = z^(p-1) * z := by
    calc
      z^p = z^(p-1+1) := by rw [sub_add_cancel]
      _ = z^(p-1) * z^1 := Real.rpow_add' hz (by linarith)
      _ = _ := by rw [Real.rpow_one]
  have ha' := H a ha
  have hb' := H b hb
  have hc' := H (a-b) (sub_nonneg.mpr h)
  rw [ha', hb', hc']
  nlinarith [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr h), mul_le_mul_of_nonneg_right h₂ hb]

/-- Removing or decreasing pieces changes the ranked vector by at most
the removed power mass, in the power of the target metric. -/
theorem dist_rankFamily_rpow_le_of_le {J : Type*} {p : ℝ} (hp : 1 ≤ p)
    (x z : J → ℝ) (hz : ∀ j, 0 ≤ z j) (hle : ∀ j, z j ≤ x j)
    (hs : Summable fun j => x j ^ p) :
    dist (rankFamily p x) (rankFamily p z) ^ p ≤
      (∑' j, x j ^ p) - ∑' j, z j ^ p := by
  have hx (j : J) : 0 ≤ x j := (hz j).trans (hle j)
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hsz := hs.of_nonneg_of_le (fun j => Real.rpow_nonneg (hz j) p)
    (fun j => Real.rpow_le_rpow (hz j) (hle j) hp0.le)
  obtain ⟨hxc, hxs⟩ := rankFamily_spec_and_sum hp x hx hs
  obtain ⟨hzc, hzs⟩ := rankFamily_spec_and_sum hp z hz hsz
  let a := rankFamily p x
  let b := rankFamily p z
  have hba : ∀ i, b i ≤ a i := ranked_le_of_counts fun t ht => by
    rw [hxc t ht, hzc t ht]
    exact encard_mono (fun j hj => hj.trans_le (hle j))
  change dist a.1 b.1 ^ p ≤ _
  rw [dist_eq_norm]
  have he : (ENNReal.ofReal (max 1 p)).toReal = p := by
    rw [max_eq_right hp, ENNReal.toReal_ofReal hp0.le]
  have ht := lp.norm_rpow_eq_tsum (show 0 < (ENNReal.ofReal (max 1 p)).toReal by rwa [he]) (a.1-b.1)
  rw [he] at ht
  rw [ht, ← hxs, ← hzs]
  have summ (w : EllDec p) : Summable fun i => w i ^ p := by
    have H := (lp.memℓp w.1).summable (show 0 < (ENNReal.ofReal (max 1 p)).toReal by rwa [he])
    apply H.congr
    intro i
    rw [he, Real.norm_of_nonneg (show 0 ≤ w.1 i from w.2.2 i)]
    rfl
  rw [← (summ a).tsum_sub (summ b)]
  apply Summable.tsum_le_tsum
  · intro i
    change ‖a i - b i‖ ^ p ≤ _
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (hba i))]
    exact sub_rpow_le_sub hp (b.2.2 i) (hba i)
  · simpa only [he] using (lp.memℓp (a.1-b.1)).summable
      (show 0 < (ENNReal.ofReal (max 1 p)).toReal by rwa [he])
  · exact (summ a).sub (summ b)

end GrowthFragmentationMartingales.T68
