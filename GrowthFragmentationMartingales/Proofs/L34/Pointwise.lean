/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L34.Resolvent
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N14

private theorem lintegral_discount_rescale {a : ℝ} (ha : 0 < a) {F : ℝ → ℝ≥0∞}
    (hF : Measurable F) :
    ENNReal.ofReal a * (∫⁻ t in Ici (0 : ℝ), discount a t * F t) =
      ∫⁻ u in Ici (0 : ℝ), discount 1 u * F (u / a) := by
  let G (u : ℝ) := discount 1 u * F (u / a)
  have hG : Measurable G := (measurable_discount 1).mul (hF.comp (measurable_id.div_const a))
  have he (t : ℝ) : G (a * t) = discount a t * F t := by
    have hh : a * t / a = t := by rw [mul_comm, mul_div_cancel_right₀ _ ha.ne']
    simp [G, hh, discount]
  have h := lintegral_mul_time ha hG
  simp_rw [he] at h
  change _ = ∫⁻ u in Ici (0 : ℝ), G u
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one, one_mul]

private theorem tendsto_normalized_discount {F : ℝ → ℝ≥0∞} (hF : Measurable F)
    {C z : ℝ≥0∞} (hC : C ≠ ⊤) (hb : ∀ t, F t ≤ C)
    (hz : Tendsto F (𝓝[Ici (0 : ℝ)] 0) (𝓝 z)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (n + 1) *
      (∫⁻ t in Ici (0 : ℝ), discount (n + 1) t * F t)) atTop (𝓝 z) := by
  have ha (n : ℕ) : 0 < (n : ℝ) + 1 := by positivity
  simp_rw [lintegral_discount_rescale (ha _) hF]
  have he : (∫⁻ t in Ici (0 : ℝ), discount 1 t) = 1 := by
    rw [lintegral_discount_tail zero_lt_one]
    simp
  have hz' : (∫⁻ t in Ici (0 : ℝ), discount 1 t * z) = z := by
    rw [lintegral_mul_const _ (measurable_discount 1), he, one_mul]
  rw [← hz']
  apply tendsto_lintegral_of_dominated_convergence (fun t => discount 1 t * C)
  · intro n
    exact (measurable_discount 1).mul (hF.comp (measurable_id.div_const _))
  · intro n
    exact ae_of_all _ fun t => by
      change discount 1 t * F (t / ((n : ℝ) + 1)) ≤ discount 1 t * C
      gcongr
      exact hb _
  · rw [lintegral_mul_const _ (measurable_discount 1), he, one_mul]
    exact hC
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ici] with t ht
    have htime : Tendsto (fun n : ℕ => t / ((n : ℝ) + 1)) atTop (𝓝[Ici (0 : ℝ)] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, Eventually.of_forall fun n => div_nonneg ht (ha n).le⟩
      simpa only [Nat.cast_add, Nat.cast_one, Function.comp_def] using
        (tendsto_const_div_atTop_nhds_zero_nat t).comp (tendsto_add_atTop_nat 1)
    exact ENNReal.Tendsto.const_mul (hz.comp htime) (Or.inr ENNReal.ofReal_ne_top)

theorem transition_le_of_bounded {ρ : ℝ≥0 → ℝ → Measure ℝ}
    (hfin : ∀ t x, ρ t x univ ≤ 1) {f : ℝ → ℝ≥0∞} {C : ℝ≥0∞}
    (hb : ∀ y, f y ≤ C) (t x : ℝ) : transition ρ t f x ≤ C := by
  calc
    _ ≤ ∫⁻ _ : ℝ, C ∂ρ t.toNNReal x := lintegral_mono hb
    _ = C * (ρ t.toNNReal x) univ := lintegral_const _
    _ ≤ C * 1 := by gcongr; exact hfin _ _
    _ = C := mul_one _

private theorem transition_discount_shift {ρ : ℝ≥0 → ℝ → Measure ℝ}
    (hm : Measurable (fun p : ℝ≥0 × ℝ => ρ p.1 p.2))
    (hfin : ∀ t x, ρ t x univ ≤ 1)
    (hcomp : ∀ s t : ℝ≥0, ∀ x, 0 < x → ∀ B : Set ℝ, MeasurableSet B →
      ρ (s + t) x B = ∫⁻ y, ρ t y B ∂ρ s x)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) {x s : ℝ} (hx : 0 < x) (hs : 0 ≤ s)
    (a : ℝ) :
    transition ρ s (timeIntegral ρ (discount a) f) x =
      ∫⁻ t in Ici s, discount a (t - s) * transition ρ t f x := by
  rw [transition_timeIntegral hm hf (measurable_discount a) hfin]
  rw [← lintegral_time_shift s (fun t => discount a (t - s) * transition ρ t f x)]
  apply setLIntegral_congr_fun measurableSet_Ici
  intro t ht
  change discount a t * transition ρ s (fun y => transition ρ t f y) x =
    discount a (s + t - s) * transition ρ (s + t) f x
  rw [transition_semigroup hm hcomp hf hs ht hx, add_sub_cancel_left]

/-- Recover a fixed transition time from almost-everywhere equality of the time profiles.
Right continuity at time zero is required only for the reference semigroup. -/
theorem transition_eq_of_ae {ρ η : ℝ≥0 → ℝ → Measure ℝ}
    (hmρ : Measurable (fun p : ℝ≥0 × ℝ => ρ p.1 p.2))
    (hmη : Measurable (fun p : ℝ≥0 × ℝ => η p.1 p.2))
    (hsρ : ∀ t x, ρ t x (Iic 0) = 0) (hsη : ∀ t x, η t x (Iic 0) = 0)
    (hfinρ : ∀ t x, ρ t x univ ≤ 1) (hfinη : ∀ t x, η t x univ ≤ 1)
    (hcρ : ∀ s t : ℝ≥0, ∀ x, 0 < x → ∀ B : Set ℝ, MeasurableSet B →
      ρ (s + t) x B = ∫⁻ y, ρ t y B ∂ρ s x)
    (hcη : ∀ s t : ℝ≥0, ∀ x, 0 < x → ∀ B : Set ℝ, MeasurableSet B →
      η (s + t) x B = ∫⁻ y, η t y B ∂η s x)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hbound : ∀ z, f z ≤ C)
    (hae : ∀ x, 0 < x → (fun t => transition ρ t f x) =ᵐ[volume.restrict (Ici (0 : ℝ))]
      (fun t => transition η t f x))
    (hright : ∀ x, 0 < x → Tendsto (fun t => transition η t f x) (𝓝[Ici (0 : ℝ)] 0) (𝓝 (f x)))
    {s x : ℝ} (hs : 0 ≤ s) (hx : 0 < x) :
    transition ρ s f x = transition η s f x := by
  let A (n : ℕ) (y : ℝ) := ENNReal.ofReal (n + 1) * timeIntegral η (discount (n + 1)) f y
  have hmA (n : ℕ) : Measurable (A n) :=
    (measurable_timeIntegral hmη (measurable_discount _) hf).const_mul _
  have hAbound (n : ℕ) (y : ℝ) : A n y ≤ C := by
    have ha : 0 < (n : ℝ) + 1 := by positivity
    change ENNReal.ofReal (n + 1) * (∫⁻ t in Ici (0 : ℝ), discount (n + 1) t * transition η t f y) ≤ C
    have hF : Measurable (fun t => transition η t f y) :=
      (measurable_transition hmη hf).comp measurable_prodMk_right
    rw [lintegral_discount_rescale ha hF]
    calc
      _ ≤ ∫⁻ u in Ici (0 : ℝ), discount 1 u * C :=
        lintegral_mono fun u => by gcongr; exact transition_le_of_bounded hfinη hbound _ _
      _ = C := by
        rw [lintegral_mul_const _ (measurable_discount 1), lintegral_discount_tail zero_lt_one]
        simp
  have hAlim (y : ℝ) (hy : 0 < y) : Tendsto (fun n => A n y) atTop (𝓝 (f y)) :=
    tendsto_normalized_discount ((measurable_transition hmη hf).comp measurable_prodMk_right)
      hC (fun t => transition_le_of_bounded hfinη hbound t y) (hright y hy)
  have hEq (n : ℕ) : transition ρ s (A n) x = transition η s (A n) x := by
    have hR (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :
        timeIntegral η (discount (n + 1)) f y = timeIntegral ρ (discount (n + 1)) f y := by
      apply lintegral_congr_ae
      filter_upwards [(hae y hy).symm] with t ht
      exact congrArg (fun z => discount (n + 1) t * z) ht
    have hrow :
        transition ρ s (timeIntegral η (discount (n + 1)) f) x =
          transition ρ s (timeIntegral ρ (discount (n + 1)) f) x := by
      apply lintegral_congr_ae
      filter_upwards [transition_pos_ae hsρ s x] with y hy
      exact hR y hy
    have hshift :
        transition ρ s (timeIntegral ρ (discount (n + 1)) f) x =
          transition η s (timeIntegral η (discount (n + 1)) f) x := by
      rw [transition_discount_shift hmρ hfinρ hcρ hf hx hs,
        transition_discount_shift hmη hfinη hcη hf hx hs]
      apply lintegral_congr_ae
      have hmono : (volume : Measure ℝ).restrict (Ici s) ≤ volume.restrict (Ici 0) :=
        Measure.restrict_mono (Ici_subset_Ici.mpr hs) le_rfl
      filter_upwards [ae_mono hmono (hae x hx)] with t ht
      exact congrArg (fun z => discount (n + 1) (t - s) * z) ht
    change (∫⁻ y, ENNReal.ofReal (n + 1) * timeIntegral η (discount (n + 1)) f y ∂ρ s.toNNReal x) =
      ∫⁻ y, ENNReal.ofReal (n + 1) * timeIntegral η (discount (n + 1)) f y ∂η s.toNNReal x
    rw [lintegral_const_mul _ (measurable_timeIntegral hmη (measurable_discount _) hf),
      lintegral_const_mul _ (measurable_timeIntegral hmη (measurable_discount _) hf)]
    exact congrArg (ENNReal.ofReal (n + 1) * ·) (hrow.trans hshift)
  have hlim (κ : ℝ≥0 → ℝ → Measure ℝ) (hfin : ∀ t x, κ t x univ ≤ 1)
      (hsupp : ∀ t x, κ t x (Iic 0) = 0) :
      Tendsto (fun n => transition κ s (A n) x) atTop (𝓝 (transition κ s f x)) := by
    apply tendsto_lintegral_of_dominated_convergence (fun _ => C) hmA
    · exact fun n => ae_of_all _ (hAbound n)
    · rw [lintegral_const]
      exact (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hC)
        ((hfin _ _).trans_lt ENNReal.one_lt_top)).ne
    · filter_upwards [transition_pos_ae hsupp s x] with y hy
      exact hAlim y hy
  exact tendsto_nhds_unique (hlim ρ hfinρ hsρ)
    ((hlim η hfinη hsη).congr' (Eventually.of_forall fun n => (hEq n).symm))

end GrowthFragmentationMartingales.N14
