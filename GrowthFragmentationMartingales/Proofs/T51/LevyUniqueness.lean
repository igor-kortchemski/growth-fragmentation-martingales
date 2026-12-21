/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T51.Laplace
public import GrowthFragmentationMartingales.Proofs.Shift.Identity

/-! Identification of the Lévy characteristics from a finite Laplace germ. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace GrowthFragmentationMartingales.T51

open N2Shift

@[expose] noncomputable def tailKernel (q y : ℝ) : ℝ := Real.exp (q * y) - 1

private lemma tailKernel_nonneg_ae (c : Characteristics) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ᵐ[c.levy.restrict (Ioi 1)] tailKernel q := by
  filter_upwards [ae_restrict_mem (μ := c.levy) measurableSet_Ioi] with y hy
  exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hq (by linarith [mem_Ioi.mp hy])))

lemma integrable_tailKernel (c : Characteristics) {q : ℝ}
    (hq : 0 ≤ q) (hfin : largeMoment c q ≠ ⊤) :
    IntegrableOn (tailKernel q) (Ioi 1) c.levy :=
  (lintegral_ofReal_ne_top_iff_integrable (by unfold tailKernel; fun_prop)
    (tailKernel_nonneg_ae c hq)).mp hfin

lemma integral_tailKernel (c : Characteristics) {q : ℝ} (hq : 0 ≤ q) :
    ∫ y in Ioi 1, tailKernel q y ∂c.levy = (largeMoment c q).toReal := by
  exact integral_eq_lintegral_of_nonneg_ae (tailKernel_nonneg_ae c hq)
    (by unfold tailKernel; fun_prop)

private noncomputable def secondKernel (h y : ℝ) : ℝ :=
  Real.exp (h * y) + Real.exp (-(h * y)) - 2

private lemma secondKernel_eq (h y : ℝ) :
    secondKernel h y = Real.exp (-(h * y)) * (Real.exp (h * y) - 1) ^ 2 := by
  have he : Real.exp (-(h * y)) * Real.exp (h * y) = 1 := by rw [← Real.exp_add]; simp
  unfold secondKernel
  linear_combination (2 - Real.exp (h * y)) * he

private lemma secondKernel_nonneg (h y : ℝ) : 0 ≤ secondKernel h y := by
  rw [secondKernel_eq]
  positivity

private lemma secondKernel_pos {h y : ℝ} (hh : h ≠ 0) (hy : y ≠ 0) :
    0 < secondKernel h y := by
  rw [secondKernel_eq]
  apply mul_pos (Real.exp_pos _)
  have he : Real.exp (h * y) ≠ 1 := by
    rw [← Real.exp_zero, ne_eq, Real.exp_eq_exp]
    exact mul_ne_zero hh hy
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr he)

private lemma secondKernel_small (p h y : ℝ) :
    smallIntegrand (p + h) y + smallIntegrand (p - h) y - 2 * smallIntegrand p y =
      Real.exp (p * y) * secondKernel h y := by
  unfold smallIntegrand secondKernel
  rw [add_mul, Real.exp_add, sub_mul, show p * y - h * y = p * y + -(h * y) by ring, Real.exp_add]
  ring

private lemma secondKernel_tail (p h y : ℝ) :
    tailKernel (p + h) y + tailKernel (p - h) y - 2 * tailKernel p y =
      Real.exp (p * y) * secondKernel h y := by
  unfold tailKernel secondKernel
  rw [add_mul, Real.exp_add, sub_mul, show p * y - h * y = p * y + -(h * y) by ring, Real.exp_add]
  ring

private lemma integrable_secondKernel (c : Characteristics) {p h : ℝ}
    (hp : 0 ≤ p) (hph : 0 ≤ p + h) (hmh : 0 ≤ p - h)
    (hfin : largeMoment c p ≠ ⊤) (hfph : largeMoment c (p + h) ≠ ⊤)
    (hfmh : largeMoment c (p - h) ≠ ⊤) :
    Integrable (fun y => Real.exp (p * y) * secondKernel h y) c.levy := by
  have hs := ((integrable_smallIntegrand c hph).add (integrable_smallIntegrand c hmh)).sub
    ((integrable_smallIntegrand c hp).const_mul 2)
  have ht := ((integrable_tailKernel c hph hfph).add (integrable_tailKernel c hmh hfmh)).sub
    ((integrable_tailKernel c hp hfin).const_mul 2)
  have hsmall : IntegrableOn (fun y => Real.exp (p * y) * secondKernel h y) (Iic 1) c.levy :=
    hs.congr (Eventually.of_forall (secondKernel_small p h))
  have htail : IntegrableOn (fun y => Real.exp (p * y) * secondKernel h y) (Ioi 1) c.levy :=
    ht.congr (Eventually.of_forall (secondKernel_tail p h))
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (1 : ℝ))]
  exact hsmall.union htail

private lemma psi_secondDifference (c : Characteristics) {p h : ℝ}
    (hp : 0 ≤ p) (hph : 0 ≤ p + h) (hmh : 0 ≤ p - h)
    (hfin : largeMoment c p ≠ ⊤) (hfph : largeMoment c (p + h) ≠ ⊤)
    (hfmh : largeMoment c (p - h) ≠ ⊤) :
    (c.Psi (p + h)).toReal + (c.Psi (p - h)).toReal - 2 * (c.Psi p).toReal =
      c.sigmaSq * h ^ 2 + ∫ y, Real.exp (p * y) * secondKernel h y ∂c.levy := by
  rw [psi_toReal c _ hfph, psi_toReal c _ hfmh, psi_toReal c _ hfin,
    ← integral_tailKernel c hph, ← integral_tailKernel c hmh, ← integral_tailKernel c hp,
    ← integral_add_compl (s := Iic 1) measurableSet_Iic
      (integrable_secondKernel c hp hph hmh hfin hfph hfmh), compl_Iic]
  simp_rw [← secondKernel_small p h] at *
  rw [integral_sub (f := fun y => smallIntegrand (p + h) y + smallIntegrand (p - h) y)
    ((integrable_smallIntegrand c hph).add (integrable_smallIntegrand c hmh))
    ((integrable_smallIntegrand c hp).const_mul 2),
    integral_add (integrable_smallIntegrand c hph) (integrable_smallIntegrand c hmh),
    integral_const_mul]
  have htail : ∫ y in Ioi 1, (smallIntegrand (p + h) y + smallIntegrand (p - h) y -
      2 * smallIntegrand p y) ∂c.levy =
      ∫ y in Ioi 1, (tailKernel (p + h) y + tailKernel (p - h) y - 2 * tailKernel p y) ∂c.levy := by
    congr 1
    funext y
    rw [secondKernel_small, secondKernel_tail]
  rw [htail, integral_sub (f := fun y => tailKernel (p + h) y + tailKernel (p - h) y)
    ((integrable_tailKernel c hph hfph).add (integrable_tailKernel c hmh hfmh))
    ((integrable_tailKernel c hp hfin).const_mul 2),
    integral_add (integrable_tailKernel c hph hfph) (integrable_tailKernel c hmh hfmh),
    integral_const_mul]
  ring

private noncomputable def secondWeight (a h y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (a * y) * secondKernel h y)

private lemma measurable_secondWeight (a h : ℝ) : Measurable (secondWeight a h) := by
  unfold secondWeight secondKernel
  fun_prop

private lemma secondWeight_ne_top (a h y : ℝ) : secondWeight a h y ≠ ⊤ :=
  ENNReal.ofReal_ne_top

private lemma secondWeight_toReal_mul (a h t y : ℝ) :
    (secondWeight a h y).toReal * Real.exp (t * y) =
      Real.exp ((a + t) * y) * secondKernel h y := by
  rw [secondWeight, ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le
    (secondKernel_nonneg _ _)), add_mul, Real.exp_add]
  ring

private noncomputable def secondMeasure (c : Characteristics) (a h : ℝ) : Measure ℝ :=
  c.levy.withDensity (secondWeight a h) +
    ENNReal.ofReal ((c.sigmaSq : ℝ) * h ^ 2) • Measure.dirac 0

private lemma integrable_secondMeasure (c : Characteristics) {a h t : ℝ}
    (hi : Integrable (fun y => Real.exp ((a + t) * y) * secondKernel h y) c.levy) :
    Integrable (fun y => Real.exp (t * y)) (secondMeasure c a h) := by
  apply integrable_add_measure.mpr
  constructor
  · rw [integrable_withDensity_iff_integrable_smul' (measurable_secondWeight a h)
      (.of_forall fun y => (secondWeight_ne_top a h y).lt_top)]
    simpa only [smul_eq_mul, secondWeight_toReal_mul] using hi
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private lemma mgf_secondMeasure (c : Characteristics) {a h t : ℝ}
    (hi : Integrable (fun y => Real.exp ((a + t) * y) * secondKernel h y) c.levy) :
    mgf id (secondMeasure c a h) t =
      c.sigmaSq * h ^ 2 + ∫ y, Real.exp ((a + t) * y) * secondKernel h y ∂c.levy := by
  have hh := integrable_add_measure.mp (integrable_secondMeasure c hi)
  simp only [mgf, id_eq, secondMeasure]
  rw [integral_add_measure hh.1 hh.2,
    integral_withDensity_eq_integral_toReal_smul (measurable_secondWeight a h)
      (.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_smul_measure, integral_dirac]
  simp only [smul_eq_mul, mul_zero, Real.exp_zero, mul_one, secondWeight_toReal_mul,
    ENNReal.toReal_ofReal (show 0 ≤ (c.sigmaSq : ℝ) * h ^ 2 by positivity)]
  ac_rfl

private lemma secondMeasure_sigma (c : Characteristics) (a h : ℝ) :
    secondMeasure c a h {0} = ENNReal.ofReal ((c.sigmaSq : ℝ) * h ^ 2) := by
  rw [secondMeasure, Measure.add_apply, withDensity_apply _ (measurableSet_singleton _),
    Measure.restrict_eq_zero.mpr c.levy_zero]
  simp

private lemma secondMeasure_restrict (c : Characteristics) (a h : ℝ) :
    (secondMeasure c a h).restrict ({0}ᶜ) = c.levy.withDensity (secondWeight a h) := by
  classical
  have hc : c.levy.restrict ({0}ᶜ) = c.levy := by
    apply Measure.restrict_eq_self_of_ae_mem
    exact mem_ae_iff.mpr (by simpa using c.levy_zero)
  rw [secondMeasure, Measure.restrict_add, restrict_withDensity (measurableSet_singleton _).compl,
    hc, Measure.restrict_smul, restrict_dirac]
  simp

private lemma secondMeasure_recover_levy (c : Characteristics) (a : ℝ) {h : ℝ} (hh : h ≠ 0) :
    ((secondMeasure c a h).restrict ({0}ᶜ)).withDensity (fun y => (secondWeight a h y)⁻¹) =
      c.levy := by
  rw [secondMeasure_restrict]
  apply withDensity_inv_same (measurable_secondWeight a h) _
    (.of_forall (secondWeight_ne_top a h))
  have hz : ∀ᵐ y ∂c.levy, y ∈ ({0}ᶜ : Set ℝ) :=
    mem_ae_iff.mpr (by simpa using c.levy_zero)
  filter_upwards [hz] with y hy
  exact ne_of_gt (ENNReal.ofReal_pos.mpr
    (mul_pos (Real.exp_pos _) (secondKernel_pos hh (by simpa using hy))))

/-- The finite germ of the Laplace exponent identifies all four characteristics. -/
lemma psi_eqOn_injective (c d : Characteristics) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hfinite : ∀ q ∈ Ioo a b, c.Psi q ≠ ⊤)
    (heq : EqOn c.Psi d.Psi (Ioo a b)) : c = d := by
  let m := (a + b) / 2
  let h := (b - a) / 8
  have hh : 0 < h := by dsimp [h]; linarith
  have hargs (t : ℝ) (ht : t ∈ Ioo (-h) h) :
      m + t ∈ Ioo a b ∧ m + t + h ∈ Ioo a b ∧ m + t - h ∈ Ioo a b := by
    rcases ht with ⟨hl, hu⟩
    dsimp [m, h] at *
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hpos {q : ℝ} (hq : q ∈ Ioo a b) : 0 ≤ q := ha.le.trans hq.1.le
  have hfin {q : ℝ} (hq : q ∈ Ioo a b) :
      largeMoment c q ≠ ⊤ ∧ largeMoment d q ≠ ⊤ := by
    have hc := hfinite q hq
    exact ⟨(psi_ne_top_iff c q).mp hc, (psi_ne_top_iff d q).mp ((heq hq) ▸ hc)⟩
  have hmem (t : ℝ) (ht : t ∈ Ioo (-h) h) :
      t ∈ integrableExpSet id (secondMeasure c m h) ∧
        t ∈ integrableExpSet id (secondMeasure d m h) := by
    obtain ⟨hp, hph, hmh⟩ := hargs t ht
    exact ⟨integrable_secondMeasure c (integrable_secondKernel c (hpos hp) (hpos hph) (hpos hmh)
        (hfin hp).1 (hfin hph).1 (hfin hmh).1),
      integrable_secondMeasure d (integrable_secondKernel d (hpos hp) (hpos hph) (hpos hmh)
        (hfin hp).2 (hfin hph).2 (hfin hmh).2)⟩
  have hzero : (0 : ℝ) ∈ Ioo (-h) h := ⟨neg_lt_zero.mpr hh, hh⟩
  have hfiniteMeasure {μ : Measure ℝ} (hμ : 0 ∈ integrableExpSet id μ) : IsFiniteMeasure μ := by
    change Integrable (fun y : ℝ => Real.exp (0 * id y)) μ at hμ
    simp only [zero_mul, Real.exp_zero] at hμ
    exact (integrable_const_iff_isFiniteMeasure (by norm_num : (1 : ℝ) ≠ 0)).mp hμ
  let hcμ : IsFiniteMeasure (secondMeasure c m h) := hfiniteMeasure (hmem 0 hzero).1
  let hdμ : IsFiniteMeasure (secondMeasure d m h) := hfiniteMeasure (hmem 0 hzero).2
  have hm : secondMeasure c m h = secondMeasure d m h := by
    apply measure_eq_of_mgf_germ hh (fun _ ht => (hmem _ ht).1) (fun _ ht => (hmem _ ht).2)
    intro t ht
    obtain ⟨hp, hph, hmh⟩ := hargs t ht
    rw [mgf_secondMeasure c (integrable_secondKernel c (hpos hp) (hpos hph) (hpos hmh)
        (hfin hp).1 (hfin hph).1 (hfin hmh).1),
      mgf_secondMeasure d (integrable_secondKernel d (hpos hp) (hpos hph) (hpos hmh)
        (hfin hp).2 (hfin hph).2 (hfin hmh).2),
      ← psi_secondDifference c (hpos hp) (hpos hph) (hpos hmh) (hfin hp).1 (hfin hph).1 (hfin hmh).1,
      ← psi_secondDifference d (hpos hp) (hpos hph) (hpos hmh) (hfin hp).2 (hfin hph).2 (hfin hmh).2,
      heq hp, heq hph, heq hmh]
  have hlevy : c.levy = d.levy := by
    rw [← secondMeasure_recover_levy c m hh.ne', ← secondMeasure_recover_levy d m hh.ne', hm]
  have hσ : c.sigmaSq = d.sigmaSq := by
    have hσ := congrArg (fun μ : Measure ℝ => μ {0}) hm
    rw [secondMeasure_sigma, secondMeasure_sigma] at hσ
    have hreal := congrArg ENNReal.toReal hσ
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hreal
    exact NNReal.eq <| mul_right_cancel₀ (pow_ne_zero _ hh.ne') hreal
  have haff {q : ℝ} (hq : q ∈ Ioo a b) :
      -(c.killing : ℝ) + c.drift * q = -(d.killing : ℝ) + d.drift * q := by
    have hqreal := congrArg EReal.toReal (heq hq)
    rw [psi_toReal c q (hfin hq).1, psi_toReal d q (hfin hq).2, hσ, hlevy] at hqreal
    have htail : largeMoment c q = largeMoment d q := by simp only [largeMoment, hlevy]
    rw [htail] at hqreal
    linarith
  obtain ⟨hp, hph, _⟩ := hargs 0 hzero
  simp only [add_zero] at hp hph
  have hd : c.drift = d.drift := by
    apply mul_right_cancel₀ hh.ne'
    linear_combination haff hph - haff hp
  have hk : c.killing = d.killing := by
    apply NNReal.eq
    have h := haff hp
    rw [hd] at h
    linarith
  cases c
  cases d
  simp_all

end GrowthFragmentationMartingales.T51
