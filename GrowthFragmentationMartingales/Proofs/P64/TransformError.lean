/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P64.FibreVolume

public section

open Filter
open scoped BigOperators Topology

namespace GrowthFragmentationMartingales.P64

private theorem one_sub_prod_le_sum {ι : Type*} (I : Finset ι) (a : ι → ℝ)
    (h₀ : ∀ i ∈ I, 0 ≤ a i) (h₁ : ∀ i ∈ I, a i ≤ 1) :
    1 - ∏ i ∈ I, a i ≤ ∑ i ∈ I, (1 - a i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have h₀' (j : ι) (hj : j ∈ I) := h₀ j (Finset.mem_insert_of_mem hj)
    have h₁' (j : ι) (hj : j ∈ I) := h₁ j (Finset.mem_insert_of_mem hj)
    have ha := h₁ i (Finset.mem_insert_self i I)
    have hp := Finset.prod_le_one₀ h₀' h₁'
    have hm := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hp)
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hs := ih h₀' h₁'
    linarith

private theorem one_sub_pow_le (s : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (k : ℕ) :
    1 - s ^ k ≤ (k : ℝ) * (1 - s) := by
  rw [← geom_sum_mul_neg]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hs₁)
  calc
    _ ≤ ∑ _ ∈ Finset.range k, (1 : ℝ) := Finset.sum_le_sum fun j _ => pow_le_one₀ hs₀ hs₁
    _ = _ := by simp

/-- Error bound for the deficit of a marked volume transform after the
boundary contributions have been extracted. The only products of two
expected volumes involve distinct holes. -/
theorem marked_transform_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ℕ) (s t : ℝ) (L : ι → ℕ) (d g : ι → ℝ)
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hd : ∀ i, 0 ≤ d i) (hg₀ : ∀ i, 0 ≤ g i) (hg₁ : ∀ i, g i ≤ 1)
    (hg : ∀ i, 1 - g i ≤ (1 - s) * d i) :
    let U := (b : ℝ) + ∑ i, d i
    let V := s ^ b * ((b : ℝ) * ∏ i, g i) +
      s ^ b * ∑ j, (d j * (s * t ^ L j)) * ∏ i ∈ Finset.univ.erase j, g i
    let C := ∑ j, d j * (1 - t ^ L j)
    0 ≤ U - V - C ∧
      U - V - C ≤ (1 - s) *
        ((b : ℝ) * U + ∑ j, d j * ((b : ℝ) + 1 + ∑ i ∈ Finset.univ.erase j, d i)) := by
  intro U V C
  have hgprod (I : Finset ι) (k : ℕ) :
      0 ≤ 1 - s ^ k * ∏ i ∈ I, g i ∧
      1 - s ^ k * (∏ i ∈ I, g i) ≤ (1 - s) * ((k : ℝ) + ∑ i ∈ I, d i) := by
    have hpk := pow_le_one₀ hs₀ hs₁ (n := k)
    have hp := Finset.prod_le_one₀ (fun i _ => hg₀ i) (fun i _ => hg₁ i) (s := I)
    have hp₀ := Finset.prod_nonneg (fun i (_ : i ∈ I) => hg₀ i)
    have hone := one_sub_prod_le_sum I g (fun i _ => hg₀ i) (fun i _ => hg₁ i)
    refine ⟨sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hpk hp₀).trans (by simpa using hp)), ?_⟩
    have hsum : (∑ i ∈ I, (1 - g i)) ≤ (1 - s) * ∑ i ∈ I, d i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hg i
    have hmul := mul_le_mul_of_nonneg_right hpk (sub_nonneg.mpr hp)
    have hpow := one_sub_pow_le s hs₀ hs₁ k
    linarith
  let R (j : ι) :=
    d j * t ^ L j * (1 - s ^ (b + 1) * ∏ i ∈ Finset.univ.erase j, g i)
  have he : U - V - C = (b : ℝ) * (1 - s ^ b * ∏ i, g i) + ∑ j, R j := by
    dsimp only [U, V, C, R]
    simp only [pow_succ, mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
    have hsum : (∑ j, s ^ b * (d j * (s * t ^ L j) * ∏ i ∈ Finset.univ.erase j, g i)) =
        ∑ j, d j * t ^ L j * (s ^ b * s * ∏ i ∈ Finset.univ.erase j, g i) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    ring
  rw [he]
  refine ⟨add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hgprod Finset.univ b).1)
    (Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hd j) (pow_nonneg ht₀ _))
      (hgprod (Finset.univ.erase j) (b + 1)).1), ?_⟩
  have hleft := mul_le_mul_of_nonneg_left (hgprod Finset.univ b).2 (Nat.cast_nonneg b : 0 ≤ (b : ℝ))
  have hright : (∑ j, R j) ≤ (1 - s) *
      ∑ j, d j * ((b : ℝ) + 1 + ∑ i ∈ Finset.univ.erase j, d i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hb := hgprod (Finset.univ.erase j) (b + 1)
    have hdt : d j * t ^ L j ≤ d j := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ ht₀ ht₁) (hd j)
    calc
      R j ≤ d j * (1 - s ^ (b + 1) * ∏ i ∈ Finset.univ.erase j, g i) :=
        mul_le_mul_of_nonneg_right hdt hb.1
      _ ≤ d j * ((1 - s) * (((b + 1 : ℕ) : ℝ) + ∑ i ∈ Finset.univ.erase j, d i)) :=
        mul_le_mul_of_nonneg_left hb.2 (hd j)
      _ = _ := by push_cast; ring
  dsimp only [U]
  linarith

/-- If at most one filling has a large mean volume, the cross terms
are bounded by a constant times the sum of the means. -/
theorem sum_cross_means_le {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hd : ∀ i, 0 ≤ d i)
    (h : ∀ i j, i ≠ j → d i ≤ B ∨ d j ≤ B) :
    (∑ j, d j * ∑ i ∈ Finset.univ.erase j, d i) ≤
      (2 * B * (Fintype.card ι : ℝ)) * ∑ i, d i := by
  calc
    _ ≤ ∑ j : ι, ∑ i ∈ Finset.univ.erase j, B * (d i + d j) := by
      apply Finset.sum_le_sum
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      rcases h i j (Finset.ne_of_mem_erase hi) with hi | hj
      · have hb := mul_le_mul_of_nonneg_left hi (hd j)
        nlinarith [mul_nonneg hB (hd i)]
      · have hb := mul_le_mul_of_nonneg_right hj (hd i)
        nlinarith [mul_nonneg hB (hd j)]
    _ ≤ ∑ j : ι, ∑ i : ι, B * (d i + d j) := by
      exact Finset.sum_le_sum fun j _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun i _ _ =>
          mul_nonneg hB (add_nonneg (hd i) (hd j))
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, ← Finset.mul_sum]
      ring

/-- The normalized marked-transform deficit of a fixed profile converges
to the sum of the mean filling volumes weighted by their half-perimeters. -/
theorem tendsto_marked_transform_deficit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ℕ) (s t : ℕ → ℝ) (L : ι → ℕ) (d : ι → ℝ) (g : ℕ → ι → ℝ)
    (hs₀ : ∀ k, 0 ≤ s k) (hs₁ : ∀ k, s k ≤ 1) (ht₀ : ∀ k, 0 ≤ t k)
    (ht₁ : ∀ k, t k < 1) (hlim : Tendsto t atTop (𝓝 1))
    (hratio : Tendsto (fun k => (1 - s k) / (1 - t k)) atTop (𝓝 0))
    (hd : ∀ i, 0 ≤ d i) (hg₀ : ∀ k i, 0 ≤ g k i) (hg₁ : ∀ k i, g k i ≤ 1)
    (hg : ∀ k i, 1 - g k i ≤ (1 - s k) * d i) :
    let U := (b : ℝ) + ∑ i, d i
    let V (k : ℕ) := s k ^ b * ((b : ℝ) * ∏ i, g k i) +
      s k ^ b * ∑ j, (d j * (s k * t k ^ L j)) * ∏ i ∈ Finset.univ.erase j, g k i
    Tendsto (fun k => (U - V k) / (1 - t k)) atTop (𝓝 (∑ i, d i * (L i : ℝ))) := by
  intro U V
  let C (k : ℕ) := ∑ j, d j * ∑ i ∈ Finset.range (L j), t k ^ i
  let B := (b : ℝ) * U + ∑ j, d j * ((b : ℝ) + 1 + ∑ i ∈ Finset.univ.erase j, d i)
  have hc : Tendsto C atTop (𝓝 (∑ i, d i * (L i : ℝ))) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    have h := tendsto_finsetSum (Finset.range (L i)) (fun j _ => hlim.pow j)
    simpa only [one_pow, Finset.sum_const, nsmul_one, Finset.card_range] using h.const_mul (d i)
  have hB : Tendsto (fun k => C k + ((1 - s k) / (1 - t k)) * B)
      atTop (𝓝 (∑ i, d i * (L i : ℝ))) := by
    simpa only [zero_mul, add_zero] using hc.add (hratio.mul_const B)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hc hB ?_ ?_
  · intro k
    have he := (marked_transform_error b (s k) (t k) L d (g k)
      (hs₀ k) (hs₁ k) (ht₀ k) (ht₁ k).le hd (hg₀ k) (hg₁ k) (hg k)).1
    have hC : C k * (1 - t k) = ∑ j, d j * (1 - t k ^ L j) := by
      unfold C
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc, geom_sum_mul_neg]
    apply (le_div_iff₀ (sub_pos.mpr (ht₁ k))).mpr
    change 0 ≤ U - V k - (∑ j, d j * (1 - t k ^ L j)) at he
    linarith
  · intro k
    have he := (marked_transform_error b (s k) (t k) L d (g k)
      (hs₀ k) (hs₁ k) (ht₀ k) (ht₁ k).le hd (hg₀ k) (hg₁ k) (hg k)).2
    have hC : C k * (1 - t k) = ∑ j, d j * (1 - t k ^ L j) := by
      unfold C
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc, geom_sum_mul_neg]
    apply (div_le_iff₀ (sub_pos.mpr (ht₁ k))).mpr
    change U - V k - (∑ j, d j * (1 - t k ^ L j)) ≤ (1 - s k) * B at he
    rw [add_mul, hC, mul_right_comm, div_mul_cancel₀ _ (sub_ne_zero.mpr (ht₁ k).ne')]
    linarith

end GrowthFragmentationMartingales.P64
