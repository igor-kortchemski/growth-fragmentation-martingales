/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L34.Potential
public import GrowthFragmentationMartingales.Proofs.L34.Discount

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N14

/-- The nonnegative test-function action of a transition family. -/
@[expose] noncomputable def transition (ρ : ℝ≥0 → ℝ → Measure ℝ) (t : ℝ) (f : ℝ → ℝ≥0∞)
    (x : ℝ) : ℝ≥0∞ := ∫⁻ y, f y ∂ρ t.toNNReal x

/-- Integrating a transition family against a nonnegative time weight. -/
@[expose] noncomputable def timeIntegral (ρ : ℝ≥0 → ℝ → Measure ℝ) (w : ℝ → ℝ≥0∞)
    (f : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ici (0 : ℝ), w t * transition ρ t f x

variable {ρ : ℝ≥0 → ℝ → Measure ℝ}
  (hm : Measurable (fun p : ℝ≥0 × ℝ => ρ p.1 p.2))

include hm

theorem measurable_transition {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun p : ℝ × ℝ => transition ρ p.1 f p.2) :=
  ((Measure.measurable_lintegral hf).comp hm).comp
    ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)

theorem measurable_timeIntegral {w f : ℝ → ℝ≥0∞} (hw : Measurable w) (hf : Measurable f) :
    Measurable (timeIntegral ρ w f) :=
  ((hw.comp measurable_snd).mul ((measurable_transition hm hf).comp measurable_swap)).lintegral_prod_right'

omit hm in
theorem transition_pos_ae
    (hs : ∀ t x, ρ t x (Iic 0) = 0) (t x : ℝ) : ∀ᵐ y ∂ρ t.toNNReal x, 0 < y := by
  rw [ae_iff]
  simp only [not_lt]
  exact hs _ _

theorem transition_timeIntegral {f w : ℝ → ℝ≥0∞} (hf : Measurable f) (hw : Measurable w)
    (hfin : ∀ t x, ρ t x univ ≤ 1) (s x : ℝ) :
    transition ρ s (timeIntegral ρ w f) x =
      ∫⁻ t in Ici (0 : ℝ), w t * transition ρ s (fun y => transition ρ t f y) x := by
  let : IsFiniteMeasure (ρ s.toNNReal x) := ⟨(hfin _ _).trans_lt ENNReal.one_lt_top⟩
  have hh : Measurable (fun p : ℝ × ℝ => w p.2 * transition ρ p.2 f p.1) :=
    (hw.comp measurable_snd).mul ((measurable_transition hm hf).comp measurable_swap)
  change (∫⁻ y, (∫⁻ t in Ici (0 : ℝ), w t * transition ρ t f y) ∂ρ s.toNNReal x) = _
  rw [lintegral_lintegral_swap (f := fun y t => w t * transition ρ t f y) hh.aemeasurable]
  apply lintegral_congr
  intro t
  exact lintegral_const_mul _ ((measurable_transition hm hf).comp (measurable_prodMk_left (x := t)))

theorem transition_semigroup
    (hcomp : ∀ s t : ℝ≥0, ∀ x, 0 < x → ∀ B : Set ℝ, MeasurableSet B →
      ρ (s + t) x B = ∫⁻ y, ρ t y B ∂ρ s x)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) {s t x : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : 0 < x) :
    transition ρ s (fun y => transition ρ t f y) x = transition ρ (s + t) f x := by
  let η (y : ℝ) := ρ t.toNNReal y
  have hη : Measurable η := hm.comp (measurable_prodMk_left (x := t.toNNReal))
  have he : (ρ s.toNNReal x).bind η = ρ (s.toNNReal + t.toNNReal) x := by
    refine Measure.ext fun B hB => ?_
    rw [Measure.bind_apply hB hη.aemeasurable, hcomp _ _ x hx B hB]
  unfold transition
  rw [Real.toNNReal_add hs ht, ← he, Measure.lintegral_bind hη.aemeasurable hf.aemeasurable]

/-- The two orders of composing time integrals are given by adding the two times. -/
theorem timeIntegral_comp
    (hfin : ∀ t x, ρ t x univ ≤ 1)
    (hcomp : ∀ s t : ℝ≥0, ∀ x, 0 < x → ∀ B : Set ℝ, MeasurableSet B →
      ρ (s + t) x B = ∫⁻ y, ρ t y B ∂ρ s x)
    {f v w : ℝ → ℝ≥0∞} (hf : Measurable f) (hw : Measurable w) {x : ℝ} (hx : 0 < x) :
    timeIntegral ρ v (timeIntegral ρ w f) x =
      ∫⁻ s in Ici (0 : ℝ), v s * (∫⁻ t in Ici (0 : ℝ), w t * transition ρ (s + t) f x) := by
  apply setLIntegral_congr_fun measurableSet_Ici
  intro s hs
  change v s * transition ρ s (timeIntegral ρ w f) x =
    v s * (∫⁻ t in Ici (0 : ℝ), w t * transition ρ (s + t) f x)
  rw [transition_timeIntegral hm hf hw hfin]
  congr 1
  apply setLIntegral_congr_fun measurableSet_Ici
  intro t ht
  change w t * transition ρ s (fun y => transition ρ t f y) x =
    w t * transition ρ (s + t) f x
  rw [transition_semigroup hm hcomp hf hs ht hx]

/-- The resolvent identity in either order, in additive form so that it applies
even to tests with infinite undiscounted potential. -/
theorem timeIntegral_resolvent_identity
    (hfin : ∀ t x, ρ t x univ ≤ 1)
    (hcomp : ∀ s t : ℝ≥0, ∀ x, 0 < x → ∀ B : Set ℝ, MeasurableSet B →
      ρ (s + t) x B = ∫⁻ y, ρ t y B ∂ρ s x)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    (ENNReal.ofReal a * timeIntegral ρ (discount a) (timeIntegral ρ 1 f) x +
      timeIntegral ρ (discount a) f x = timeIntegral ρ 1 f x) ∧
    (ENNReal.ofReal a * timeIntegral ρ 1 (timeIntegral ρ (discount a) f) x +
      timeIntegral ρ (discount a) f x = timeIntegral ρ 1 f x) := by
  have hF : Measurable (fun s : ℝ => transition ρ s f x) :=
    (measurable_transition hm hf).comp measurable_prodMk_right
  have hfirst := lintegral_discount_convolution ha hF
  have hleft := timeIntegral_comp hm hfin hcomp hf
    (show Measurable (1 : ℝ → ℝ≥0∞) from measurable_const) (v := discount a) hx
  have he : timeIntegral ρ 1 (timeIntegral ρ (discount a) f) x =
      timeIntegral ρ (discount a) (timeIntegral ρ 1 f) x := by
    rw [timeIntegral_comp hm hfin hcomp hf (measurable_discount a) hx, hleft]
    simp only [Pi.one_apply, one_mul]
    have hG : Measurable (fun p : ℝ × ℝ => discount a p.2 * transition ρ (p.1 + p.2) f x) :=
      ((measurable_discount a).comp measurable_snd).mul
        (hF.comp (measurable_fst.add measurable_snd))
    rw [lintegral_lintegral_swap hG.aemeasurable]
    apply lintegral_congr
    intro t
    have hshift : Measurable (fun s : ℝ => transition ρ (s + t) f x) :=
      hF.comp (measurable_id.add measurable_const)
    rw [lintegral_const_mul _ hshift]
    simp only [add_comm]
  constructor
  · rw [hleft]
    simpa only [Pi.one_apply, one_mul, timeIntegral] using hfirst
  · rw [he, hleft]
    simpa only [Pi.one_apply, one_mul, timeIntegral] using hfirst

omit hm in
private theorem timeIntegral_congr_pos
    (hs : ∀ t x, ρ t x (Iic 0) = 0) {f g : ℝ → ℝ≥0∞}
    (hfg : EqOn f g (Ioi 0)) (v : ℝ → ℝ≥0∞) (x : ℝ) :
    timeIntegral ρ v f x = timeIntegral ρ v g x := by
  apply lintegral_congr
  intro t
  congr 1
  apply lintegral_congr_ae
  filter_upwards [transition_pos_ae hs t x] with y hy
  exact hfg hy

omit hm in
private theorem timeIntegral_mul_add {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    {ρ : ℝ≥0 → ℝ → Measure ℝ} (hm : Measurable (fun p : ℝ≥0 × ℝ => ρ p.1 p.2))
    {v : ℝ → ℝ≥0∞} (hv : Measurable v) (b : ℝ≥0∞) (x : ℝ) :
    timeIntegral ρ v (fun y => b * f y + g y) x =
      b * timeIntegral ρ v f x + timeIntegral ρ v g x := by
  have he (t : ℝ) : transition ρ t (fun y => b * f y + g y) x =
      b * transition ρ t f x + transition ρ t g x := by
    unfold transition
    rw [lintegral_add_right _ hg, lintegral_const_mul _ hf]
  have h₁ : Measurable (fun t => v t * transition ρ t f x) :=
    hv.mul ((measurable_transition hm hf).comp measurable_prodMk_right)
  have h₂ : Measurable (fun t => v t * transition ρ t g x) :=
    hv.mul ((measurable_transition hm hg).comp measurable_prodMk_right)
  unfold timeIntegral
  simp_rw [he, mul_add, mul_left_comm _ b]
  rw [lintegral_add_right _ h₂, lintegral_const_mul _ h₁]

/-- Two measurable sub-Markov semigroups carried by positive reals with the same
potential have equal discounted potentials on tests with finite potential. -/
theorem timeIntegral_discount_eq {η : ℝ≥0 → ℝ → Measure ℝ}
    (hmη : Measurable (fun p : ℝ≥0 × ℝ => η p.1 p.2))
    (hsη : ∀ t x, η t x (Iic 0) = 0)
    (hfinρ : ∀ t x, ρ t x univ ≤ 1) (hfinη : ∀ t x, η t x univ ≤ 1)
    (hcompρ : ∀ s t : ℝ≥0, ∀ x, 0 < x → ∀ B : Set ℝ, MeasurableSet B →
      ρ (s + t) x B = ∫⁻ y, ρ t y B ∂ρ s x)
    (hcompη : ∀ s t : ℝ≥0, ∀ x, 0 < x → ∀ B : Set ℝ, MeasurableSet B →
      η (s + t) x B = ∫⁻ y, η t y B ∂η s x)
    (hU : ∀ f : ℝ → ℝ≥0∞, Measurable f →
      EqOn (timeIntegral ρ 1 f) (timeIntegral η 1 f) (Ioi 0))
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) {a x : ℝ} (ha : 0 < a) (hx : 0 < x)
    (hfinite : timeIntegral ρ 1 f x ≠ ⊤) :
    timeIntegral ρ (discount a) f x = timeIntegral η (discount a) f x := by
  let U := timeIntegral ρ 1
  let V := timeIntegral η 1
  let R := timeIntegral ρ (discount a)
  let S := timeIntegral η (discount a)
  let b := ENNReal.ofReal a
  have hRf : Measurable (R f) := measurable_timeIntegral hm (measurable_discount a) hf
  have hURf : Measurable (U (R f)) := measurable_timeIntegral hm measurable_const hRf
  have hρ (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) : b * U (R f) y + R f y = U f y :=
    (timeIntegral_resolvent_identity hm hfinρ hcompρ hf ha hy).2
  have hη (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
      b * S (V g) x + S g x = V g x :=
    (timeIntegral_resolvent_identity hmη hfinη hcompη hg ha hx).1
  have hSR : S (U f) x = V (R f) x := by
    calc
      _ = S (fun y => b * U (R f) y + R f y) x :=
        timeIntegral_congr_pos hsη (fun y hy => (hρ y hy).symm) _ _
      _ = b * S (U (R f)) x + S (R f) x :=
        timeIntegral_mul_add hURf hRf hmη (measurable_discount a) b x
      _ = b * S (V (R f)) x + S (R f) x := by
        have hUV : S (U (R f)) x = S (V (R f)) x :=
          timeIntegral_congr_pos hsη (hU _ hRf) _ _
        rw [hUV]
      _ = _ := hη _ hRf
  have hx' : x ∈ Ioi (0 : ℝ) := hx
  have hcommon : b * U (R f) x + S f x = U f x := by
    calc
      _ = b * S (V f) x + S f x := by
        have hUV : S (U f) x = S (V f) x :=
          timeIntegral_congr_pos hsη (hU f hf) _ _
        have hUR : U (R f) x = V (R f) x := hU _ hRf hx'
        rw [← hUV, hSR, ← hUR]
      _ = _ := (hη f hf).trans (hU f hf hx').symm
  have hterm : b * U (R f) x ≠ ⊤ := by
    apply ne_top_of_le_ne_top hfinite
    change b * U (R f) x ≤ U f x
    rw [← hρ x hx']
    exact le_self_add
  exact (ENNReal.add_right_inj hterm).mp ((hρ x hx').trans hcommon.symm)

/-- A positive test of finite potential allows the discounted identity to extend
to all nonnegative measurable tests by monotone approximation. -/
theorem timeIntegral_discount_eq_all {η : ℝ≥0 → ℝ → Measure ℝ}
    (hmη : Measurable (fun p : ℝ≥0 × ℝ => η p.1 p.2))
    (hsρ : ∀ t x, ρ t x (Iic 0) = 0) (hsη : ∀ t x, η t x (Iic 0) = 0)
    (hfinρ : ∀ t x, ρ t x univ ≤ 1) (hfinη : ∀ t x, η t x univ ≤ 1)
    (hcompρ : ∀ s t : ℝ≥0, ∀ x, 0 < x → ∀ B : Set ℝ, MeasurableSet B →
      ρ (s + t) x B = ∫⁻ y, ρ t y B ∂ρ s x)
    (hcompη : ∀ s t : ℝ≥0, ∀ x, 0 < x → ∀ B : Set ℝ, MeasurableSet B →
      η (s + t) x B = ∫⁻ y, η t y B ∂η s x)
    (hU : ∀ f : ℝ → ℝ≥0∞, Measurable f →
      EqOn (timeIntegral ρ 1 f) (timeIntegral η 1 f) (Ioi 0))
    {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hgpos : ∀ y, 0 < y → g y ≠ 0) {a x : ℝ} (ha : 0 < a) (hx : 0 < x)
    (hfinite : timeIntegral ρ 1 g x ≠ ⊤) :
    timeIntegral ρ (discount a) f x = timeIntegral η (discount a) f x := by
  let F (n : ℕ) (y : ℝ) := min (g y * n) (f y)
  have hF (n : ℕ) : Measurable (F n) := (hg.mul_const _).min hf
  have hmono : Monotone F := by
    intro i j hij y
    change min (g y * i) (f y) ≤ min (g y * j) (f y)
    gcongr
  have hsup (y : ℝ) (hy : 0 < y) : (⨆ n, F n y) = f y := by
    change (⨆ n : ℕ, (g y * n) ⊓ f y) = f y
    rw [← iSup_inf_eq, ← ENNReal.mul_iSup, ENNReal.iSup_natCast, ENNReal.mul_top (hgpos y hy),
      top_inf_eq]
  have hlim (κ : ℝ≥0 → ℝ → Measure ℝ)
      (hmκ : Measurable (fun p : ℝ≥0 × ℝ => κ p.1 p.2))
      (hsκ : ∀ t x, κ t x (Iic 0) = 0) :
      timeIntegral κ (discount a) f x = ⨆ n, timeIntegral κ (discount a) (F n) x := by
    have he (t : ℝ) : transition κ t f x = ⨆ n, transition κ t (F n) x := by
      unfold transition
      rw [← lintegral_iSup hF hmono]
      apply lintegral_congr_ae
      filter_upwards [transition_pos_ae hsκ t x] with y hy
      exact (hsup y hy).symm
    unfold timeIntegral
    simp_rw [he, ENNReal.mul_iSup]
    have hm (n : ℕ) : Measurable (fun t => discount a t * transition κ t (F n) x) :=
      (measurable_discount a).mul ((measurable_transition hmκ (hF n)).comp measurable_prodMk_right)
    have hmono' : Monotone (fun (n : ℕ) t => discount a t * transition κ t (F n) x) := by
      intro i j hij t
      change discount a t * (∫⁻ y, F i y ∂κ t.toNNReal x) ≤
        discount a t * ∫⁻ y, F j y ∂κ t.toNNReal x
      gcongr
      exact hmono hij _
    exact lintegral_iSup hm hmono'
  have hFn (n : ℕ) : timeIntegral ρ 1 (F n) x ≠ ⊤ := by
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hfinite)
    have hb (t : ℝ) : transition ρ t (F n) x ≤ (n : ℝ≥0∞) * transition ρ t g x := by
      unfold transition
      rw [← lintegral_const_mul _ hg]
      exact lintegral_mono (fun y => (min_le_left (g y * n) (f y)).trans_eq (mul_comm _ _))
    change (∫⁻ t in Ici (0 : ℝ), (1 : ℝ≥0∞) * transition ρ t (F n) x) ≤ _ * timeIntegral ρ 1 g x
    have hmg : Measurable (fun t => transition ρ t g x) :=
      (measurable_transition hm hg).comp measurable_prodMk_right
    simp only [one_mul, timeIntegral, Pi.one_apply]
    rw [← lintegral_const_mul _ hmg]
    exact lintegral_mono hb
  rw [hlim ρ hm hsρ, hlim η hmη hsη]
  exact iSup_congr fun n => timeIntegral_discount_eq hm hmη hsη hfinρ hfinη
    hcompρ hcompη hU (hF n) ha hx (hFn n)

end GrowthFragmentationMartingales.N14
