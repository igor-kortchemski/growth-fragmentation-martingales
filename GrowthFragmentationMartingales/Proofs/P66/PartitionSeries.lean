/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.OffspringInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

public section

open Set Filter MeasureTheory BGW
open BGW.StableTrees.LeafConditioning.Conditioning.AbsCont
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.P66

private theorem leafTransform_le_one {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {s : ℝ≥0∞} (hs : s ≤ 1) :
    P64.leafTransform (P61.mobileOffspring q γ hq) s ≤ 1 := by
  calc
    _ ≤ P64.leafTransform (P61.mobileOffspring q γ hq) 1 := by
      unfold P64.leafTransform
      exact ENNReal.tsum_le_tsum fun _ => mul_le_mul_left (pow_le_pow_left' hs _) _
    _ = _ := P64.leafTransform_one hq

/-- The offspring inverse sends the leaf transform back to its parameter. -/
theorem offspringInverse_leafTransform {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    offspringInverse (P61.mobileOffspring q γ hq)
      (P64.leafTransform (P61.mobileOffspring q γ hq) (ENNReal.ofReal s)).toReal = s := by
  let μ := P61.mobileOffspring q γ hq
  let t := P64.leafTransform μ (ENNReal.ofReal s)
  have ht : t ≤ 1 := leafTransform_le_one hq (ENNReal.ofReal_le_one.mpr hs.2)
  have hsum : (∑' k : ℕ, μ (k + 1) * t ^ (k + 1)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top (ht.trans' ?_)
    calc
      _ ≤ μ 0 * ENNReal.ofReal s + ∑' k : ℕ, μ (k + 1) * t ^ (k + 1) := le_add_left le_rfl
      _ = t := (P64.leafTransform_eq_offspring μ (ENNReal.ofReal s)).symm
  have he := congrArg ENNReal.toReal (P64.leafTransform_eq_offspring μ (ENNReal.ofReal s))
  change t.toReal = (μ 0 * ENNReal.ofReal s + ∑' k : ℕ, μ (k + 1) * t ^ (k + 1)).toReal at he
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (μ.apply_ne_top _) ENNReal.ofReal_ne_top) hsum,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hs.1, ENNReal.tsum_toReal_eq
      (fun k => ENNReal.mul_ne_top (μ.apply_ne_top _)
        (ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top ht)))] at he
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow] at he
  have h0 := ENNReal.toReal_pos (P61.mobileOffspring_zero_pos hq).ne' (μ.apply_ne_top 0)
  rw [offspringInverse, div_eq_iff h0.ne']
  linarith

private theorem mobile_offspring_inverse_strictMono {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) :
    StrictMonoOn (offspringInverse (P61.mobileOffspring q γ hq)) (Icc 0 1) := by
  apply strictMonoOn_offspringInverse (P61.mobileOffspring_critical hq)
    (P61.mobileOffspring_zero_pos hq)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (P61.mobileOffspring_eventually_pos hq)
  exact ⟨N + 1, by omega, hN _ (by omega)⟩

private theorem offspringInverse_mem_unit {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    offspringInverse (P61.mobileOffspring q γ hq) x ∈ Icc 0 1 := by
  have hm := (mobile_offspring_inverse_strictMono hq).monotoneOn
  exact ⟨by simpa only [offspringInverse_zero] using hm ⟨le_rfl, zero_le_one⟩ hx hx.1,
    by simpa only [offspringInverse_one (P61.mobileOffspring_zero_pos hq)] using
      hm hx ⟨zero_le_one, le_rfl⟩ hx.2⟩

/-- On the unit interval the offspring inverse and the leaf transform are mutual inverses. -/
theorem leafTransform_offspringInverse {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    (P64.leafTransform (P61.mobileOffspring q γ hq)
      (ENNReal.ofReal (offspringInverse (P61.mobileOffspring q γ hq) x))).toReal = x := by
  have hmem := offspringInverse_mem_unit hq hx
  refine (mobile_offspring_inverse_strictMono hq).injOn ⟨ENNReal.toReal_nonneg, ?_⟩ hx
    (offspringInverse_leafTransform hq hmem)
  exact (ENNReal.toReal_mono ENNReal.one_ne_top
    (leafTransform_le_one hq (ENNReal.ofReal_le_one.mpr hmem.2))).trans_eq ENNReal.toReal_one

/-- Removing the pointing bias amounts to integrating against the derivative
of the inverse leaf generating function. -/
theorem partWfull_mul_pow_eq_offspring_integral {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {m : ℕ} (hm : 0 < m) :
    (partWfull q m).toReal * γ ^ m =
      hDown m * ∫ x in (0 : ℝ)..1, x ^ m * offspringInverseDeriv (P61.mobileOffspring q γ hq) x := by
  let μ := P61.mobileOffspring q γ hq
  let L : ℝ → ℝ≥0∞ := fun x => P64.leafTransform μ (ENNReal.ofReal x)
  let F : ℝ → ℝ := fun x => (L x).toReal ^ m
  have hL : Measurable L := by
    unfold L P64.leafTransform
    exact Measurable.tsum (fun _ => by fun_prop)
  have hF : IntegrableOn F (Ioc (0 : ℝ) 1) := by
    apply Integrable.of_bound (hL.ennreal_toReal.pow_const _).aestronglyMeasurable 1
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    have h := ENNReal.toReal_mono ENNReal.one_ne_top (leafTransform_le_one hq
      (ENNReal.ofReal_le_one.mpr hx.2))
    have hx₁ : (L x).toReal ≤ 1 := h.trans_eq ENNReal.toReal_one
    rw [Real.norm_of_nonneg (pow_nonneg ENNReal.toReal_nonneg _)]
    exact pow_le_one₀ ENNReal.toReal_nonneg hx₁
  have hI : (∫⁻ s in Ioc (0 : ℝ) 1, L s ^ m).toReal = ∫ s in (0 : ℝ)..1, F s := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hn : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ F s :=
      ae_of_all _ fun _ => pow_nonneg ENNReal.toReal_nonneg _
    have he := ofReal_integral_eq_lintegral_ofReal hF hn
    rw [← lintegral_congr_ae (g := fun s => ENNReal.ofReal (F s)) (f := fun s => L s ^ m)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => by
        dsimp only [F]
        rw [← ENNReal.toReal_pow, ENNReal.ofReal_toReal
          (ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top
            (leafTransform_le_one hq (ENNReal.ofReal_le_one.mpr hs.2))))])] at he
    rw [← he, ENNReal.toReal_ofReal (integral_nonneg_of_ae hn)]
  have hlarge : ∃ k : ℕ, 0 < k ∧ 0 < μ (k + 1) := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (P61.mobileOffspring_eventually_pos hq)
    exact ⟨N + 1, by omega, hN _ (by omega)⟩
  have hchange :=
    intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := 0) (b := 1) (g := F)
      (by simpa only [uIcc_of_le zero_le_one] using continuousOn_offspringInverse μ)
      (fun x hx => hasDerivAt_offspringInverse (P61.mobileOffspring_critical hq)
        (by simpa using hx))
      (fun x hx => (offspringInverseDeriv_pos (P61.mobileOffspring_critical hq)
        (P61.mobileOffspring_zero_pos hq) hlarge (by simpa using hx)).le)
  rw [offspringInverse_zero, offspringInverse_one (P61.mobileOffspring_zero_pos hq)] at hchange
  have hintegral :
      (∫ x in (0 : ℝ)..1, F (offspringInverse μ x) * offspringInverseDeriv μ x) =
        ∫ x in (0 : ℝ)..1, x ^ m * offspringInverseDeriv μ x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    dsimp only [F, L]
    rw [leafTransform_offspringInverse hq hx]
  change (∫ x in (0 : ℝ)..1, F (offspringInverse μ x) * offspringInverseDeriv μ x) =
    ∫ x in (0 : ℝ)..1, F x at hchange
  change (∫ x in (0 : ℝ)..1, F (offspringInverse μ x) * offspringInverseDeriv μ x) =
    ∫ x in (0 : ℝ)..1, F x at hchange
  rw [partWfull_mul_pow_eq_leaf_integral hq hm, hI, ← hchange, hintegral]

/-- Exact series for the tilted disk partition function, indexed by positive
offspring degrees. -/
theorem partWfull_mul_pow_eq_offspring_series {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {m : ℕ} (hm : 0 < m) :
    let μ := P61.mobileOffspring q γ hq
    (partWfull q m).toReal * γ ^ m =
      hDown m / (μ 0).toReal *
        ∑' k : ℕ, (μ (k + 1)).toReal * ((k : ℝ) + 1) * k /
          (((m : ℝ) + 1) * ((m : ℝ) + k + 1)) := by
  intro μ
  let a : ℕ → ℝ := fun k => ((k : ℝ) + 1) * (μ (k + 1)).toReal
  let f (k : ℕ) (x : ℝ) := a k * x ^ m * (1 - x ^ k)
  have ha := offspring_first_moment (P61.mobileOffspring_critical hq)
  change HasSum a 1 at ha
  have ha0 (k : ℕ) : 0 ≤ a k := by dsimp [a]; positivity
  have hsum (x : ℝ) (hx : x ∈ Icc 0 1) :
      x ^ m * offspringInverseDeriv μ x = (∑' k : ℕ, f k x) / (μ 0).toReal := by
    have h₁ : Summable (fun k : ℕ => a k * x ^ k) :=
      Summable.of_nonneg_of_le (fun k => mul_nonneg (ha0 k) (pow_nonneg hx.1 _))
        (fun k => mul_le_of_le_one_right (ha0 k) (pow_le_one₀ hx.1 hx.2)) ha.summable
    have hterm (k : ℕ) : f k x = x ^ m * (a k - a k * x ^ k) := by
      unfold f
      ring
    simp_rw [hterm]
    rw [tsum_mul_left, ha.summable.tsum_sub h₁, ha.tsum_eq]
    unfold offspringInverseDeriv
    ring
  have hc (k : ℕ) : Continuous (f k) := by unfold f; fun_prop
  have hn (k : ℕ) (x : ℝ) (hx : x ∈ Ioc 0 1) : ‖f k x‖ₑ ≤ ENNReal.ofReal (a k) := by
    have hpow (r : ℕ) := pow_le_one₀ hx.1.le hx.2 (n := r)
    have hpow0 (r : ℕ) := pow_nonneg hx.1.le r
    rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg
      (mul_nonneg (ha0 k) (hpow0 m)) (sub_nonneg.mpr (hpow k)))]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_of_le_one_right (mul_nonneg (ha0 k) (hpow0 m)) (by linarith [hpow0 k])).trans
      (mul_le_of_le_one_right (ha0 k) (hpow m))
  have hfin : (∑' k : ℕ, ∫⁻ x in Ioc (0 : ℝ) 1, ‖f k x‖ₑ) ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    calc
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (a k) := by
        apply ENNReal.tsum_le_tsum
        intro k
        calc
          _ ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal (a k) :=
            lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono (hn k))
          _ = _ := by simp [Real.volume_Ioc]
      _ = 1 := by rw [← ENNReal.ofReal_tsum_of_nonneg ha0 ha.summable, ha.tsum_eq, ENNReal.ofReal_one]
  have hInt (k : ℕ) : (∫ x in (0 : ℝ)..1, f k x) =
      (μ (k + 1)).toReal * ((k : ℝ) + 1) * k /
        (((m : ℝ) + 1) * ((m : ℝ) + k + 1)) := by
    have he (x : ℝ) : f k x = a k * (x ^ m - x ^ (m + k)) := by
      rw [pow_add]
      unfold f
      ring
    simp_rw [he]
    have h₁ : IntervalIntegrable (fun x : ℝ => x ^ m) volume 0 1 :=
      (continuous_id.pow m).intervalIntegrable _ _
    have h₂ : IntervalIntegrable (fun x : ℝ => x ^ (m + k)) volume 0 1 :=
      (continuous_id.pow (m + k)).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h₁ h₂,
      integral_pow, integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add, a]
    have hm₁ : 0 < (m : ℝ) + 1 := by positivity
    have hm₂ : 0 < (m : ℝ) + k + 1 := by positivity
    field_simp [hm₁.ne', hm₂.ne']
    ring
  rw [partWfull_mul_pow_eq_offspring_integral hq hm]
  have heq : (∫ x in (0 : ℝ)..1, x ^ m * offspringInverseDeriv μ x) =
      (∫ x in (0 : ℝ)..1, ∑' k : ℕ, f k x) / (μ 0).toReal := by
    rw [← intervalIntegral.integral_div]
    exact intervalIntegral.integral_congr (fun x hx => hsum x (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx))
  rw [heq]
  simp_rw [intervalIntegral.integral_of_le zero_le_one] at hInt ⊢
  rw [integral_tsum (fun k => (hc k).aestronglyMeasurable) hfin]
  simp_rw [hInt]
  ring

end GrowthFragmentationMartingales.P66
