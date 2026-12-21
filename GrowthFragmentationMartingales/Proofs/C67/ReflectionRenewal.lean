/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.ReflectionAssembly

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.C67

private theorem abs_prod_sub_prod_le (S : Finset ℕ) {a b : ℕ → ℝ}
    (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1) (hb : ∀ j, b j ∈ Icc (0 : ℝ) 1) :
    |(∏ j ∈ S, a j) - ∏ j ∈ S, b j| ≤ ∑ j ∈ S, |a j - b j| := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons j S hj ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Finset.sum_cons]
    let A := ∏ l ∈ S, a l
    let B := ∏ l ∈ S, b l
    have hA : A ∈ Icc (0 : ℝ) 1 :=
      ⟨Finset.prod_nonneg fun l _ => (ha l).1, Finset.prod_le_one₀
        (fun l _ => (ha l).1) (fun l _ => (ha l).2)⟩
    change |a j * A - b j * B| ≤ _
    rw [show a j * A - b j * B = A * (a j - b j) + b j * (A - B) by ring]
    calc
      _ ≤ |A * (a j - b j)| + |b j * (A - B)| := abs_add_le _ _
      _ ≤ |a j - b j| + |A - B| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hA.1, abs_of_nonneg (hb j).1]
        exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hA.2)
          (mul_le_of_le_one_left (abs_nonneg _) (hb j).2)
      _ ≤ _ := add_le_add_right ih _

private theorem hasProd_of_mem_Icc {f : ℕ → ℝ} (hf : ∀ i, f i ∈ Icc (0 : ℝ) 1) :
    HasProd f (∏' i, f i) := by
  let g (s : Finset ℕ) := ∏ i ∈ s, f i
  have hm : Antitone g := by
    intro s t hst
    exact Finset.prod_le_prod_of_subset_of_le_one₀ hst (fun i _ => (hf i).1) (fun i _ _ => (hf i).2)
  have hb : BddBelow (range g) := ⟨0, by
    rintro _ ⟨s, rfl⟩
    exact Finset.prod_nonneg fun i _ => (hf i).1⟩
  have hh : HasProd f (⨅ s, g s) := tendsto_atTop_ciInf hm hb
  rwa [← hh.tprod_eq] at hh

private theorem abs_tprod_sub_tprod_le {f g w : ℕ → ℝ}
    (hf : ∀ i, f i ∈ Icc (0 : ℝ) 1) (hg : ∀ i, g i ∈ Icc (0 : ℝ) 1)
    (hw : ∀ i, 0 ≤ w i) (hs : Summable w) (hle : ∀ i, |f i - g i| ≤ w i) :
    |(∏' i, f i) - ∏' i, g i| ≤ ∑' i, w i := by
  apply le_of_tendsto' (((hasProd_of_mem_Icc hf).sub (hasProd_of_mem_Icc hg)).abs)
  intro s
  exact (abs_prod_sub_prod_le s hf hg).trans
    ((Finset.sum_le_sum (fun i _ => hle i)).trans (hs.sum_le_tsum s (fun i _ => hw i)))

private theorem tprod_mem_Icc {f : ℕ → ℝ} (hf : ∀ i, f i ∈ Icc (0 : ℝ) 1) :
    (∏' i, f i) ∈ Icc (0 : ℝ) 1 := by
  apply isClosed_Icc.mem_of_tendsto (hasProd_of_mem_Icc hf)
  exact Eventually.of_forall fun s =>
    ⟨Finset.prod_nonneg fun i _ => (hf i).1,
      Finset.prod_le_one₀ (fun i _ => (hf i).1) (fun i _ => (hf i).2)⟩

/-- On a bounded time interval a common first-cut recursion determines the
Laplace transforms when the total expected weight of the continued
branches is bounded strictly below one. -/
theorem eq_of_reflection_renewal {E : Type*} [MeasurableSpace E] {T : ℝ≥0}
    {ν : Iic T → Measure E} [∀ t, IsProbabilityMeasure (ν t)]
    {u : Iic T → E → ℕ → Iic T} {w : Iic T → E → ℕ → ℝ≥0}
    {A : Iic T → ℝ≥0 → E → ℝ}
    {F G : Iic T → ℝ≥0 → ℝ}
    (hmA : ∀ t l, Measurable (A t l)) (hA : ∀ t l p, A t l p ∈ Icc (0 : ℝ) 1)
    (hmu : ∀ t i, Measurable (fun p => u t p i))
    (hmw : ∀ t i, Measurable (fun p => w t p i))
    (hmF : Measurable (Function.uncurry F)) (hmG : Measurable (Function.uncurry G))
    (hF : ∀ t l, F t l ∈ Icc (0 : ℝ) 1) (hG : ∀ t l, G t l ∈ Icc (0 : ℝ) 1)
    (hw : ∀ t, ∀ᵐ p ∂ν t, Summable (fun i => (w t p i : ℝ)))
    (hwI : ∀ t, Integrable (fun p => ∑' i, (w t p i : ℝ)) (ν t))
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hρ : ∀ t, (∫ p, ∑' i, (w t p i : ℝ) ∂ν t) ≤ ρ)
    (hrecF : ∀ t l, F t l = ∫ p, A t l p * ∏' i, F (u t p i) (l * w t p i) ∂ν t)
    (hrecG : ∀ t l, G t l = ∫ p, A t l p * ∏' i, G (u t p i) (l * w t p i) ∂ν t)
    {K : ℝ} (hK : 0 ≤ K) (hinit : ∀ t l, |F t l - G t l| ≤ K * l) :
    F = G := by
  have hstep (C : ℝ) (hC : 0 ≤ C) (hCbound : ∀ t l, |F t l - G t l| ≤ C * l)
      (t : Iic T) (l : ℝ≥0) : |F t l - G t l| ≤ (C * ρ) * l := by
    let B (L : Iic T → ℝ≥0 → ℝ) (p : E) := A t l p * ∏' i, L (u t p i) (l * w t p i)
    have hB (L : Iic T → ℝ≥0 → ℝ) (hL : Measurable (Function.uncurry L))
        (hLb : ∀ t l, L t l ∈ Icc (0 : ℝ) 1) : Integrable (B L) (ν t) := by
      refine (integrable_const (1 : ℝ)).mono' ((hmA t l).mul (Measurable.tprod fun i =>
        hL.comp ((hmu t i).prodMk ((hmw t i).const_mul l)))).aestronglyMeasurable ?_
      exact ae_of_all _ fun p => by
        have hprod := tprod_mem_Icc (fun i => hLb (u t p i) (l * w t p i))
        change ‖A t l p * ∏' i, L (u t p i) (l * w t p i)‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hA t l p).1 hprod.1)]
        exact (mul_le_of_le_one_left hprod.1 (hA t l p).2).trans hprod.2
    have hdiff : ∀ᵐ p ∂ν t, |B F p - B G p| ≤ (C * l) * ∑' i, (w t p i : ℝ) := by
      filter_upwards [hw t] with p hp
      dsimp only [B]
      rw [← mul_sub, abs_mul, abs_of_nonneg (hA t l p).1, ← tsum_mul_left]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hA t l p).2).trans ?_
      refine abs_tprod_sub_tprod_le (fun _ => hF _ _) (fun _ => hG _ _)
        (fun i => mul_nonneg (mul_nonneg hC l.coe_nonneg) (w t p i).coe_nonneg)
        (hp.mul_left (C * l)) (fun i => ?_)
      simpa only [NNReal.coe_mul, mul_assoc] using hCbound (u t p i) (l * w t p i)
    have hiF := hB F hmF hF
    have hiG := hB G hmG hG
    rw [hrecF t l, hrecG t l]
    change |(∫ p, B F p ∂ν t) - ∫ p, B G p ∂ν t| ≤ _
    rw [← integral_sub hiF hiG]
    calc
      _ ≤ ∫ p, |B F p - B G p| ∂ν t := abs_integral_le_integral_abs
      _ ≤ ∫ p, (C * l) * ∑' i, (w t p i : ℝ) ∂ν t :=
        integral_mono_ae (hiF.sub hiG).abs ((hwI t).const_mul _) hdiff
      _ ≤ _ := by
        rw [integral_const_mul]
        calc
          _ ≤ (C * l) * ρ := mul_le_mul_of_nonneg_left (hρ t) (mul_nonneg hC l.coe_nonneg)
          _ = _ := by ring
  have hiter (n : ℕ) : ∀ t l, |F t l - G t l| ≤ (K * ρ ^ n) * l := by
    induction n with
    | zero => simpa only [pow_zero, mul_one] using hinit
    | succ n ih =>
      simpa only [pow_succ, ← mul_assoc] using
        hstep (K * ρ ^ n) (mul_nonneg hK (pow_nonneg hρ₀ n)) ih
  funext t l
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  have hlim : Tendsto (fun n : ℕ => (K * ρ ^ n) * (l : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁).const_mul K).mul_const (l : ℝ)
  exact ge_of_tendsto' hlim (fun n => hiter n t l)

end GrowthFragmentationMartingales.C67
