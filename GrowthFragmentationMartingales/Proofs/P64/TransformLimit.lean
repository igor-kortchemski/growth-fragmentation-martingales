/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P64.Transforms
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

public section

open MeasureTheory Filter BGW BGW.StableTrees BGW.StableTrees.LeafConditioning
open BGW.StableTrees.LeafConditioning.Conditioning.AbsCont
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.P64

private theorem tendsto_tsum_of_dominated {α : Type*} [Countable α]
    {F : ℕ → α → ℝ≥0∞} {f b : α → ℝ≥0∞} (hb : ∑' x, b x ≠ ∞)
    (hbound : ∀ n x, F n x ≤ b x)
    (hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∑' x, F n x) atTop (𝓝 (∑' x, f x)) := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  simp only [← lintegral_count]
  exact tendsto_lintegral_of_dominated_convergence b
    (fun n => measurable_of_countable (F n)) (fun n => Eventually.of_forall (hbound n))
    (by simpa only [lintegral_count] using hb) (Eventually.of_forall hlim)

/-- The probability generating function of the mobile tree has left limit one. -/
theorem tendsto_leafTransform_one {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {s : ℕ → ℝ≥0∞} (hs : ∀ n, s n ≤ 1) (hs₁ : Tendsto s atTop (𝓝 1)) :
    Tendsto (fun n => leafTransform (P61.mobileOffspring q γ hq) (s n)) atTop (𝓝 1) := by
  let μ := P61.mobileOffspring q γ hq
  have he : (∑' t : PlaneTree, treeWeight μ t) = 1 := by
    simpa only [leafTransform, one_pow, one_mul] using leafTransform_one hq
  rw [← he]
  unfold leafTransform
  apply tendsto_tsum_of_dominated (he.trans_ne ENNReal.one_ne_top)
  · intro n t
    exact (mul_le_mul_left (pow_le_one' (hs n) _) _).trans_eq (one_mul _)
  · intro t
    simpa only [one_pow, one_mul] using ENNReal.Tendsto.mul_const (ENNReal.Tendsto.pow (n := t.degreeCount 0) hs₁)
      (Or.inl (by simp [one_pow]))

private noncomputable def offspringGeom (μ : PMF ℕ) (t : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' k : ℕ, μ k * ∑ j ∈ Finset.range k, t ^ j

private theorem tendsto_offspringGeom_one {μ : PMF ℕ} (hμ : IsCritical μ)
    {t : ℕ → ℝ≥0∞} (ht : ∀ n, t n ≤ 1) (ht₁ : Tendsto t atTop (𝓝 1)) :
    Tendsto (fun n => offspringGeom μ (t n)) atTop (𝓝 1) := by
  have he : (∑' k, μ k * (k : ℝ≥0∞)) = 1 := by
    simpa only [IsCritical, mul_comm] using hμ
  rw [← he]
  apply tendsto_tsum_of_dominated (he.trans_ne ENNReal.one_ne_top)
  · intro n k
    apply mul_le_mul_right
    calc
      _ ≤ ∑ _ ∈ Finset.range k, (1 : ℝ≥0∞) :=
        Finset.sum_le_sum fun j _ => pow_le_one' (ht n) j
      _ = _ := by simp
  · intro k
    have h := tendsto_finsetSum (Finset.range k) (fun j _ => ENNReal.Tendsto.pow (n := j) ht₁)
    simpa only [one_pow, Finset.sum_const, nsmul_one, Finset.card_range] using
      ENNReal.Tendsto.const_mul h (Or.inr (PMF.apply_ne_top _ _))

/-- The mobile leaf transform is strictly below one at a parameter below one. -/
theorem leafTransform_lt_one {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {s : ℝ≥0∞} (hs : s < 1) : leafTransform (P61.mobileOffspring q γ hq) s < 1 := by
  let μ := P61.mobileOffspring q γ hq
  let t := leafTransform μ s
  have ht : t ≤ 1 := by
    rw [← leafTransform_one hq]
    unfold t leafTransform
    simp only [one_pow, one_mul]
    exact ENNReal.tsum_le_tsum fun i => by
      simpa only [one_mul] using mul_le_mul_left (pow_le_one' hs.le _) (treeWeight μ i)
  refine lt_of_le_of_ne ht fun he => ?_
  change t = 1 at he
  have h := leafTransform_eq_offspring μ s
  change t = μ 0 * s + ∑' k : ℕ, μ (k + 1) * t ^ (k + 1) at h
  rw [he] at h
  simp only [one_pow, mul_one] at h
  have hm := μ.tsum_coe
  rw [tsum_eq_zero_add' ENNReal.summable] at hm
  have hfin : (∑' k : ℕ, μ (k + 1)) ≠ ∞ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    rw [← hm]
    exact le_add_left le_rfl
  have hmul : μ 0 * s < μ 0 := by
    simpa only [mul_one] using ENNReal.mul_lt_mul_right
      (P61.mobileOffspring_zero_pos hq).ne' (μ.apply_ne_top 0) hs
  exact (ne_of_lt ((ENNReal.add_lt_add_iff_right hfin).mpr hmul)) (h.symm.trans hm.symm)

/-- The deficit from one for the critical offspring recursion controls the
relative deficit of the leaf generating function. -/
theorem leafTransform_ratio_tendsto_zero {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {s : ℕ → ℝ≥0∞} (hs : ∀ n, s n < 1)
    (hs₁ : Tendsto s atTop (𝓝 1)) :
    Tendsto (fun n => (1 - (s n).toReal) /
      (1 - (leafTransform (P61.mobileOffspring q γ hq) (s n)).toReal)) atTop (𝓝 0) := by
  let μ := P61.mobileOffspring q γ hq
  let T (n : ℕ) := leafTransform μ (s n)
  have ht (n : ℕ) : T n ≤ 1 := by
    unfold T
    rw [← leafTransform_one hq]
    unfold leafTransform
    apply ENNReal.tsum_le_tsum
    intro x
    simp only [one_pow, one_mul]
    exact (mul_le_mul_left (pow_le_one' (hs n).le _) _).trans_eq (one_mul _)
  have hcrit := P61.mobileOffspring_critical hq
  have hGeom (n : ℕ) : offspringGeom μ (T n) ≤ 1 := by
    have he : (∑' k, μ k * (k : ℝ≥0∞)) = 1 := by
      simpa only [IsCritical, mul_comm] using hcrit
    unfold offspringGeom
    rw [← he]
    apply ENNReal.tsum_le_tsum
    intro k
    apply mul_le_mul_right
    calc
      _ ≤ ∑ _ ∈ Finset.range k, (1 : ℝ≥0∞) :=
        Finset.sum_le_sum fun j _ => pow_le_one' (ht n) j
      _ = _ := by simp
  have hG := tendsto_offspringGeom_one hcrit ht (tendsto_leafTransform_one hq (fun n => (hs n).le) hs₁)
  have hbalance (n : ℕ) : (1 - T n) * offspringGeom μ (T n) +
      (T n + μ 0 * (1 - s n)) = 1 := by
    have hbranch : T n + μ 0 * (1 - s n) = ∑' k, μ k * (T n) ^ k := by
      have h := leafTransform_eq_offspring μ (s n)
      change T n = _ at h
      conv_lhs => rw [h, add_right_comm, ← mul_add, add_tsub_cancel_of_le (hs n).le, mul_one]
      conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable, pow_zero, mul_one]
    rw [hbranch]
    unfold offspringGeom
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    have hgeom (k : ℕ) :
        (∑ j ∈ Finset.range k, (T n) ^ j) * (1 - T n) + (T n) ^ k = 1 := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, add_mul, pow_succ]
        calc
          _ = (∑ j ∈ Finset.range k, (T n) ^ j) * (1 - T n) +
            (T n) ^ k * ((1 - T n) + T n) := by ring
          _ = _ := by rw [tsub_add_cancel_of_le (ht n), mul_one, ih]
    have hterm (k : ℕ) : (1 - T n) * (μ k * ∑ j ∈ Finset.range k, (T n) ^ j) +
        μ k * (T n) ^ k = μ k := by
      rw [show (1 - T n) * (μ k * ∑ j ∈ Finset.range k, (T n) ^ j) =
        μ k * ((∑ j ∈ Finset.range k, (T n) ^ j) * (1 - T n)) from by ac_rfl,
        ← mul_add, hgeom k, mul_one]
    simp_rw [hterm]
    exact μ.tsum_coe
  have hμ₀ : 0 < (μ 0).toReal :=
    ENNReal.toReal_pos (P61.mobileOffspring_zero_pos hq).ne' (PMF.apply_ne_top _ _)
  have heq (n : ℕ) : (1 - (s n).toReal) / (1 - (T n).toReal) =
      (1 - (offspringGeom μ (T n)).toReal) / (μ 0).toReal := by
    have htf := ne_top_of_le_ne_top ENNReal.one_ne_top (ht n)
    have hsf := ne_top_of_lt (lt_trans (hs n) ENNReal.one_lt_top)
    have hgf := ne_top_of_le_ne_top ENNReal.one_ne_top (hGeom n)
    have hh := congrArg ENNReal.toReal (hbalance n)
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) hgf)
        (ENNReal.add_ne_top.mpr ⟨htf, ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (by simp)⟩),
      ENNReal.toReal_mul, ENNReal.toReal_add htf (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (by simp)),
      ENNReal.toReal_mul, ENNReal.toReal_sub_of_le (ht n) ENNReal.one_ne_top,
      ENNReal.toReal_sub_of_le (hs n).le ENNReal.one_ne_top, ENNReal.toReal_one] at hh
    have hsreal : (s n).toReal < 1 := by
      simpa using (ENNReal.toReal_lt_toReal hsf ENNReal.one_ne_top).mpr (hs n)
    have htreal : (T n).toReal ≠ 1 := by
      intro he
      rw [he] at hh
      nlinarith
    apply (div_eq_div_iff (sub_ne_zero.mpr htreal.symm) hμ₀.ne').mpr
    linarith
  have htG := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hG
  have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hlim : Tendsto (fun n => (1 - (offspringGeom μ (T n)).toReal) / (μ 0).toReal)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_one, sub_self, zero_div] using
      (hconst.sub htG).div_const (μ 0).toReal
  exact hlim.congr fun n => (heq n).symm

end GrowthFragmentationMartingales.P64
