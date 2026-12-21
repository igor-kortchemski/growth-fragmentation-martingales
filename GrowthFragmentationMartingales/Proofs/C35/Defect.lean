/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C35.PerpetuityRenewal
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N22

private theorem lintegral_expWeight_Iic {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    (∫⁻ s in Iic t, expWeight (β * s)) = ENNReal.ofReal (Real.exp (β * t) / β) := by
  unfold expWeight
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Iic hβ t)
    (ae_of_all _ fun _ => Real.exp_nonneg _), integral_exp_mul_Iic hβ]

private theorem lintegral_expWeight_Ico {β : ℝ} (hβ : 0 < β) {s t : ℝ} (hst : s ≤ t) :
    (∫⁻ u in Ico s t, expWeight (β * u)) =
      ENNReal.ofReal ((Real.exp (β * t) - Real.exp (β * s)) / β) := by
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
  have hI : Iic s ∪ Ioc s t = Iic t := by
    ext x
    simp only [mem_union, mem_Iic, mem_Ioc]
    exact ⟨fun h => h.elim (fun h => h.trans hst) And.right,
      fun h => (le_or_gt x s).elim Or.inl (fun h' => Or.inr ⟨h', h⟩)⟩
  have hd : Disjoint (Iic s) (Ioc s t) := by
    rw [Set.disjoint_left]
    exact fun _ h h' => (not_lt_of_ge h) h'.1
  have he : (∫⁻ u in Iic t, expWeight (β * u)) =
      (∫⁻ u in Iic s, expWeight (β * u)) + ∫⁻ u in Ioc s t, expWeight (β * u) := by
    rw [← hI, lintegral_union measurableSet_Ioc hd]
  rw [lintegral_expWeight_Iic hβ, lintegral_expWeight_Iic hβ] at he
  have hcancel : (∫⁻ u in Ioc s t, expWeight (β * u)) =
      ENNReal.ofReal (Real.exp (β * t) / β) - ENNReal.ofReal (Real.exp (β * s) / β) :=
    ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top (by rw [add_comm]; exact he.symm)
  rw [hcancel]
  rw [← ENNReal.ofReal_sub _ (div_nonneg (Real.exp_nonneg _) hβ.le), sub_div]

/-- Integrating one log-scale tail difference gives the difference of the two powers. -/
theorem lintegral_expWeight_window {β x y : ℝ} (hβ : 0 < β)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    (∫⁻ t in {t | x ≤ Real.exp t ∧ Real.exp t < y}, expWeight (β * t)) =
      ENNReal.ofReal ((y ^ β - x ^ β) / β) := by
  by_cases hy : y = 0
  · have hx' : x = 0 := le_antisymm (hy ▸ hxy) hx
    simp [hy, hx', Real.zero_rpow hβ.ne', (Real.exp_pos _).not_gt]
  · have hy' : 0 < y := lt_of_le_of_ne (hx.trans hxy) (Ne.symm hy)
    by_cases hz : x = 0
    · have he : {t | x ≤ Real.exp t ∧ Real.exp t < y} = Iio (Real.log y) := by
        ext t
        simp [hz, Real.exp_nonneg, Real.lt_log_iff_exp_lt hy']
      rw [he, Measure.restrict_congr_set Iio_ae_eq_Iic, lintegral_expWeight_Iic hβ, hz,
        Real.zero_rpow hβ.ne', sub_zero, Real.rpow_def_of_pos hy', mul_comm β]
    · have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm hz)
      have he : {t | x ≤ Real.exp t ∧ Real.exp t < y} = Ico (Real.log x) (Real.log y) := by
        ext t
        exact and_congr (Real.log_le_iff_le_exp hx').symm (Real.lt_log_iff_exp_lt hy').symm
      rw [he, lintegral_expWeight_Ico hβ (Real.log_le_log hx' hxy),
        Real.rpow_def_of_pos hx', Real.rpow_def_of_pos hy']
      ring_nf

/-- The nonnegative defect of a log-scale tail pair has exactly the integrated
power-increment mass. -/
theorem lintegral_logTailDefect {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (h0 : ∀ᵐ v ∂P, 0 ≤ X v) (hle : ∀ᵐ v ∂P, X v ≤ Y v)
    {β : ℝ} (hβ : 0 < β) :
    (∫⁻ t, expWeight (β * t) * P {v | X v ≤ Real.exp t ∧ Real.exp t < Y v}) =
      ∫⁻ v, ENNReal.ofReal ((Y v ^ β - X v ^ β) / β) ∂P := by
  let A (t : ℝ) : Set Ω := {v | X v ≤ Real.exp t ∧ Real.exp t < Y v}
  let H (p : ℝ × Ω) :=
    if p.2 ∈ A p.1 then expWeight (β * p.1) else 0
  have hm : Measurable H := by
    have hXe : Measurable (fun p : ℝ × Ω => X p.2) := hX.comp measurable_snd
    have hYe : Measurable (fun p : ℝ × Ω => Y p.2) := hY.comp measurable_snd
    have he : Measurable (fun p : ℝ × Ω => Real.exp p.1) := measurable_fst.exp
    have hW : Measurable (fun p : ℝ × Ω => expWeight (β * p.1)) := by
      unfold expWeight
      fun_prop
    exact hW.ite ((measurableSet_le hXe he).inter (measurableSet_lt he hYe)) measurable_const
  have hA (t : ℝ) : MeasurableSet (A t) :=
    (measurableSet_le hX measurable_const).inter (measurableSet_lt measurable_const hY)
  have he (t : ℝ) : (∫⁻ v, H (t, v) ∂P) = expWeight (β * t) * P (A t) := by
    rw [← setLIntegral_const, ← lintegral_indicator (hA t)]
    apply lintegral_congr
    intro v
    classical
    by_cases hv : v ∈ A t <;> simp [H, hv]
  calc
    _ = ∫⁻ t, ∫⁻ v, H (t, v) ∂P := lintegral_congr (fun t => (he t).symm)
    _ = ∫⁻ v, ∫⁻ t, H (t, v) ∂volume ∂P := lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [h0, hle] with v hv hxy
      have hset : MeasurableSet {t | X v ≤ Real.exp t ∧ Real.exp t < Y v} :=
        (measurableSet_le measurable_const Real.measurable_exp).inter
          (measurableSet_lt Real.measurable_exp measurable_const)
      rw [← lintegral_expWeight_window hβ hv hxy, ← lintegral_indicator hset]
      apply lintegral_congr
      intro t
      classical
      by_cases ht : t ∈ {t | X v ≤ Real.exp t ∧ Real.exp t < Y v}
      · have hv' : v ∈ A t := ht
        rw [indicator_of_mem ht]
        exact ite_eq_left hv'
      · have hv' : v ∉ A t := ht
        rw [indicator_of_notMem ht]
        exact ite_eq_right hv'

/-- The defect mass is positive if the increment is strict with positive probability. -/
theorem lintegral_logTailDefect_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (h0 : ∀ᵐ v ∂P, 0 ≤ X v) (hle : ∀ᵐ v ∂P, X v ≤ Y v)
    (hstrict : 0 < P {v | X v < Y v}) {β : ℝ} (hβ : 0 < β) :
    0 < ∫⁻ t, expWeight (β * t) * P {v | X v ≤ Real.exp t ∧ Real.exp t < Y v} := by
  rw [lintegral_logTailDefect hX hY h0 hle hβ]
  by_contra! h
  have hm : Measurable (fun v => ENNReal.ofReal ((Y v ^ β - X v ^ β) / β)) := by fun_prop
  have he := (lintegral_eq_zero_iff hm).mp (nonpos_iff_eq_zero.mp h)
  have hnot : ∀ᵐ v ∂P, ¬ X v < Y v := by
    filter_upwards [h0, he] with v hv he' hs
    have hpow := Real.rpow_lt_rpow hv hs hβ
    exact ((ENNReal.ofReal_pos.mpr (div_pos (sub_pos.mpr hpow) hβ)).ne') he'
  exact hstrict.ne' (by simpa only [not_not] using ae_iff.mp hnot)

/-- The nonnegative forcing term in the weighted perpetuity renewal equation. -/
noncomputable def perpetuityDefect (M : Measure (ℝ × ℝ≥0∞)) (D : Measure ℝ≥0∞)
    (β t : ℝ) : ℝ≥0∞ :=
  expWeight (β * t) * (perpetuityTail M D t - productTail M D t)

noncomputable def productTerm (v : (ℝ × ℝ≥0∞) × ℝ≥0∞) : ℝ≥0∞ :=
  expWeight v.1.1 * v.2

noncomputable def sumTerm (v : (ℝ × ℝ≥0∞) × ℝ≥0∞) : ℝ≥0∞ :=
  v.1.2 + productTerm v

private theorem measurable_productTerm : Measurable productTerm := by
  unfold productTerm expWeight
  fun_prop

private theorem measurable_sumTerm : Measurable sumTerm :=
  measurable_fst.snd.add measurable_productTerm

private theorem ae_product_sumTerm_finite (M : Measure (ℝ × ℝ≥0∞)) (D : Measure ℝ≥0∞)
    [IsFiniteMeasure M] [IsFiniteMeasure D] (hM : ∀ᵐ p ∂M, p.2 < ⊤)
    (hD : ∀ᵐ i ∂D, i < ⊤) :
    ∀ᵐ v ∂M.prod D, productTerm v < ⊤ ∧ sumTerm v < ⊤ := by
  have hm : MeasurableSet {v | productTerm v < ⊤ ∧ sumTerm v < ⊤} :=
    (measurableSet_lt measurable_productTerm measurable_const).inter
      (measurableSet_lt measurable_sumTerm measurable_const)
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  filter_upwards [hM] with p hp
  filter_upwards [hD] with i hi
  have hP : productTerm (p, i) < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hi
  exact ⟨hP, ENNReal.add_lt_top.mpr ⟨hp, hP⟩⟩

private theorem perpetuityDefect_eq_window (M : Measure (ℝ × ℝ≥0∞)) (D : Measure ℝ≥0∞)
    [IsFiniteMeasure M] [IsFiniteMeasure D] (β t : ℝ) :
    perpetuityDefect M D β t =
      expWeight (β * t) * (M.prod D) {v | productTerm v ≤ expWeight t ∧ expWeight t < sumTerm v} := by
  let A : Set ((ℝ × ℝ≥0∞) × ℝ≥0∞) := {v | expWeight t < productTerm v}
  let B : Set ((ℝ × ℝ≥0∞) × ℝ≥0∞) := {v | expWeight t < sumTerm v}
  have hA : MeasurableSet A := measurableSet_lt measurable_const measurable_productTerm
  have hB : MeasurableSet B := measurableSet_lt measurable_const measurable_sumTerm
  have hab : A ⊆ B := fun v hv =>
    (show expWeight t < productTerm v from hv).trans_le (le_add_self : productTerm v ≤ v.1.2 + productTerm v)
  have heA : (M.prod D) A = productTail M D t := Measure.prod_apply hA
  have heB : (M.prod D) B = perpetuityTail M D t := Measure.prod_apply hB
  have he : B \ A = {v | productTerm v ≤ expWeight t ∧ expWeight t < sumTerm v} := by
    ext v
    change (expWeight t < sumTerm v ∧ ¬ expWeight t < productTerm v) ↔
      (productTerm v ≤ expWeight t ∧ expWeight t < sumTerm v)
    rw [not_lt, and_comm]
  rw [perpetuityDefect, ← heA, ← heB, ← measure_sdiff hab hA.nullMeasurableSet (measure_ne_top _ _), he]

theorem measurable_perpetuityDefect (M : Measure (ℝ × ℝ≥0∞)) (D : Measure ℝ≥0∞)
    [IsFiniteMeasure M] [IsFiniteMeasure D] (β : ℝ) :
    Measurable (perpetuityDefect M D β) := by
  have hm : MeasurableSet {p : ℝ × ((ℝ × ℝ≥0∞) × ℝ≥0∞) |
      productTerm p.2 ≤ expWeight p.1 ∧ expWeight p.1 < sumTerm p.2} := by
    have hexp : Measurable (fun t => expWeight t) := Real.measurable_exp.ennreal_ofReal
    exact (measurableSet_le (measurable_productTerm.comp measurable_snd) (hexp.comp measurable_fst)).inter
      (measurableSet_lt (hexp.comp measurable_fst) (measurable_sumTerm.comp measurable_snd))
  have he : Measurable (fun t => expWeight (β * t)) := by unfold expWeight; fun_prop
  have hm' : Measurable (fun t : ℝ => (M.prod D)
      {v | productTerm v ≤ expWeight t ∧ expWeight t < sumTerm v}) :=
    measurable_measure_prodMk_left hm
  have heq : perpetuityDefect M D β = fun t => expWeight (β * t) *
      (M.prod D) {v | productTerm v ≤ expWeight t ∧ expWeight t < sumTerm v} :=
    funext (perpetuityDefect_eq_window M D β)
  rw [heq]
  exact he.mul hm'

/-- The defect mass equals the mean power increase of the perpetuity coupling, divided
by the tail exponent. -/
theorem lintegral_perpetuityDefect (M : Measure (ℝ × ℝ≥0∞)) (D : Measure ℝ≥0∞)
    [IsFiniteMeasure M] [IsFiniteMeasure D] (hM : ∀ᵐ p ∂M, p.2 < ⊤)
    (hD : ∀ᵐ i ∂D, i < ⊤) {β : ℝ} (hβ : 0 < β) :
    (∫⁻ t, perpetuityDefect M D β t) =
      ∫⁻ v, ENNReal.ofReal (((sumTerm v).toReal ^ β - (productTerm v).toReal ^ β) / β) ∂M.prod D := by
  have hfin := ae_product_sumTerm_finite M D hM hD
  have hw (t : ℝ) :
      (M.prod D) {v | productTerm v ≤ expWeight t ∧ expWeight t < sumTerm v} =
        (M.prod D) {v | (productTerm v).toReal ≤ Real.exp t ∧ Real.exp t < (sumTerm v).toReal} := by
    apply measure_congr
    filter_upwards [hfin] with v hv
    have hexp : (expWeight t).toReal = Real.exp t := ENNReal.toReal_ofReal (Real.exp_nonneg _)
    change (productTerm v ≤ expWeight t ∧ expWeight t < sumTerm v) =
      ((productTerm v).toReal ≤ Real.exp t ∧ Real.exp t < (sumTerm v).toReal)
    apply propext
    have hne : expWeight t ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [← hexp, ENNReal.toReal_le_toReal hv.1.ne hne, ENNReal.toReal_lt_toReal hne hv.2.ne]
  simp_rw [perpetuityDefect_eq_window M D, hw]
  exact lintegral_logTailDefect measurable_productTerm.ennreal_toReal measurable_sumTerm.ennreal_toReal
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    (hfin.mono fun _ hv => ENNReal.toReal_mono hv.2.ne le_add_self) hβ


/-- The defect mass is positive when the elapsed-clock term is positive almost surely
and the perpetuity coupling is finite. -/
theorem lintegral_perpetuityDefect_pos (M : Measure (ℝ × ℝ≥0∞)) (D : Measure ℝ≥0∞)
    [IsProbabilityMeasure M] [IsProbabilityMeasure D]
    (hM : ∀ᵐ p ∂M, p.2 < ⊤) (hB : ∀ᵐ p ∂M, 0 < p.2)
    (hD : ∀ᵐ i ∂D, i < ⊤) {β : ℝ} (hβ : 0 < β) :
    0 < ∫⁻ t, perpetuityDefect M D β t := by
  rw [lintegral_perpetuityDefect M D hM hD hβ]
  by_contra! h
  have hm : Measurable (fun v =>
      ENNReal.ofReal (((sumTerm v).toReal ^ β - (productTerm v).toReal ^ β) / β)) :=
    ((measurable_sumTerm.ennreal_toReal.pow_const β).sub
      (measurable_productTerm.ennreal_toReal.pow_const β)).div_const β |>.ennreal_ofReal
  have hz := (lintegral_eq_zero_iff hm).mp (nonpos_iff_eq_zero.mp h)
  have hpos : ∀ᵐ v ∂M.prod D, 0 < v.1.2 := by
    exact (Measure.ae_prod_iff_ae_ae (p := fun v : (ℝ × ℝ≥0∞) × ℝ≥0∞ => 0 < v.1.2)
      (measurableSet_lt measurable_const measurable_fst.snd)).mpr
      (hB.mono fun _ hp => ae_of_all _ fun _ => hp)
  have hfalse : ∀ᵐ v ∂M.prod D, False := by
    filter_upwards [hz, ae_product_sumTerm_finite M D hM hD, hpos] with v hv hf hp
    have hlt : productTerm v < sumTerm v := by
      change productTerm v < v.1.2 + productTerm v
      simpa only [zero_add] using (ENNReal.add_lt_add_right (a := productTerm v) hf.1.ne hp)
    have hpow := Real.rpow_lt_rpow ENNReal.toReal_nonneg
      ((ENNReal.toReal_lt_toReal hf.1.ne hf.2.ne).mpr hlt) hβ
    exact (ENNReal.ofReal_pos.mpr (div_pos (sub_pos.mpr hpow) hβ)).ne' hv
  exact hfalse.exists.choose_spec

private theorem power_increment_bound {β x u : ℝ} (hβ : 1 < β)
    (hx : 0 ≤ x) (hu : 0 ≤ u) :
    ((u + x) ^ β - x ^ β) / β ≤ (2 : ℝ) ^ (β - 1) * (u ^ β + u * x ^ (β - 1)) := by
  rcases hu.eq_or_lt with rfl | hup
  · simp [Real.zero_rpow (by linarith : β ≠ 0)]
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hcont : Continuous (fun x : ℝ => x ^ β) := Real.continuous_rpow_const hβ0.le
  obtain ⟨y, hy, hd⟩ := exists_deriv_eq_slope (fun x : ℝ => x ^ β)
    (show x < u + x by linarith) hcont.continuousOn
    (fun z hz => (Real.hasDerivAt_rpow_const (Or.inl (hx.trans_lt hz.1).ne')).differentiableAt.differentiableWithinAt)
  rw [(Real.hasDerivAt_rpow_const (Or.inl (hx.trans_lt hy.1).ne')).deriv,
    show u + x - x = u by ring] at hd
  have hd' : ((u + x) ^ β - x ^ β) / β = u * y ^ (β - 1) := by
    have he := (eq_div_iff hup.ne').mp hd
    apply (div_eq_iff hβ0.ne').mpr
    nlinarith
  have hexp : 0 ≤ β - 1 := sub_nonneg.mpr hβ.le
  have hpow : y ^ (β - 1) ≤ (2 : ℝ) ^ (β - 1) * (u ^ (β - 1) + x ^ (β - 1)) := by
    have hy' : y ≤ 2 * max u x := by linarith [le_max_left u x, le_max_right u x, hy.2]
    calc
      _ ≤ (2 * max u x) ^ (β - 1) := Real.rpow_le_rpow (hx.trans hy.1.le) hy' hexp
      _ = _ * (max u x) ^ (β - 1) := Real.mul_rpow (by norm_num) (hu.trans (le_max_left _ _))
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
        rcases le_total u x with h | h <;> simp [max_eq_right h, max_eq_left h,
          Real.rpow_nonneg hu, Real.rpow_nonneg hx]
  calc
    _ = u * y ^ (β - 1) := hd'
    _ ≤ u * ((2 : ℝ) ^ (β - 1) * (u ^ (β - 1) + x ^ (β - 1))) :=
      mul_le_mul_of_nonneg_left hpow hu
    _ = _ := by rw [Real.rpow_sub_one hup.ne']; field_simp [hup.ne']

private theorem weighted_clock_moment_le (a u : ℝ≥0∞) {β : ℝ} (hβ : 1 < β) :
    u * a ^ (β - 1) ≤ u ^ β + a ^ β := by
  have he (x : ℝ≥0∞) : x * x ^ (β - 1) = x ^ β := by
    have hh := (ENNReal.rpow_add_of_nonneg (x := x) 1 (β - 1) zero_le_one
      (sub_nonneg.mpr hβ.le)).symm
    rw [ENNReal.rpow_one, show (1 : ℝ) + (β - 1) = β by ring] at hh
    exact hh
  rcases le_total a u with h | h
  · calc
      _ ≤ u * u ^ (β - 1) := mul_le_mul_right (ENNReal.rpow_le_rpow h (sub_nonneg.mpr hβ.le)) _
      _ ≤ _ := by rw [he u]; exact le_self_add
  · calc
      _ ≤ a * a ^ (β - 1) := mul_le_mul_left h _
      _ ≤ _ := by rw [he a]; exact le_add_self

/-- Finite clock and multiplier moments control the whole defect mass. Only for
exponents greater than one is a lower power moment of the perpetuity needed. -/
theorem lintegral_perpetuityDefect_lt_top (M : Measure (ℝ × ℝ≥0∞)) (D : Measure ℝ≥0∞)
    [IsFiniteMeasure M] [IsFiniteMeasure D] (hM : ∀ᵐ p ∂M, p.2 < ⊤)
    (hD : ∀ᵐ i ∂D, i < ⊤) {β : ℝ} (hβ : 0 < β)
    (hA : (∫⁻ p, expWeight (β * p.1) ∂M) < ⊤) (hB : (∫⁻ p, p.2 ^ β ∂M) < ⊤)
    (hsmall : 1 < β → (∫⁻ i, i ^ (β - 1) ∂D) < ⊤) :
    (∫⁻ t, perpetuityDefect M D β t) < ⊤ := by
  rw [lintegral_perpetuityDefect M D hM hD hβ]
  have hterm : ∀ᵐ p ∂M.prod D, p.1.2 ≠ ⊤ := by
    exact (Measure.ae_prod_iff_ae_ae (p := fun v : (ℝ × ℝ≥0∞) × ℝ≥0∞ => v.1.2 ≠ ⊤)
      (measurableSet_eq_fun measurable_fst.snd measurable_const).compl).mpr
      (hM.mono fun _ hp => ae_of_all _ fun _ => hp.ne)
  have hfin := ae_product_sumTerm_finite M D hM hD
  have hpβ : Measurable (fun x : ℝ≥0∞ => x ^ β) := ENNReal.continuous_rpow_const.measurable
  have hpb : Measurable (fun p : ℝ × ℝ≥0∞ => p.2 ^ β) := hpβ.comp measurable_snd
  have hb : (∫⁻ v : (ℝ × ℝ≥0∞) × ℝ≥0∞, v.1.2 ^ β ∂M.prod D) < ⊤ := by
    have hm : Measurable (fun v : (ℝ × ℝ≥0∞) × ℝ≥0∞ => v.1.2 ^ β) :=
      hpb.comp measurable_fst
    rw [lintegral_prod _ hm.aemeasurable]
    simp_rw [lintegral_const, lintegral_mul_const _ hpb]
    exact ENNReal.mul_lt_top hB (measure_lt_top _ _)
  have hconv (v : (ℝ × ℝ≥0∞) × ℝ≥0∞) (hf : sumTerm v < ⊤) :
      (sumTerm v).toReal = v.1.2.toReal + (productTerm v).toReal :=
    ENNReal.toReal_add (ne_top_of_le_ne_top hf.ne le_self_add)
      (ne_top_of_le_ne_top hf.ne le_add_self)
  by_cases h : β ≤ 1
  · have hbound : ∀ᵐ v ∂M.prod D, ENNReal.ofReal (((sumTerm v).toReal ^ β -
        (productTerm v).toReal ^ β) / β) ≤ ENNReal.ofReal β⁻¹ * v.1.2 ^ β := by
      filter_upwards [hterm, hfin] with v hv hf
      have he := Real.rpow_add_le_add_rpow (a := v.1.2.toReal) (b := (productTerm v).toReal)
        ENNReal.toReal_nonneg ENNReal.toReal_nonneg hβ.le h
      have hBr : v.1.2 ^ β = ENNReal.ofReal (v.1.2.toReal ^ β) := by
        rw [← ENNReal.ofReal_toReal hv, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hβ.le,
          ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      rw [hconv v hf.2, hBr, ← ENNReal.ofReal_mul (inv_nonneg.mpr hβ.le)]
      exact ENNReal.ofReal_mono (by rw [div_eq_inv_mul]; gcongr; linarith)
    refine lt_of_le_of_lt (lintegral_mono_ae hbound) ?_
    have hh : Measurable (fun v : (ℝ × ℝ≥0∞) × ℝ≥0∞ => v.1.2 ^ β) := hpb.comp measurable_fst
    rw [lintegral_const_mul _ hh]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb
  · have hβ1 := lt_of_not_ge h
    let B (p : ℝ × ℝ≥0∞) := p.2
    let A (p : ℝ × ℝ≥0∞) := expWeight p.1
    let U (p : ℝ × ℝ≥0∞) := B p * A p ^ (β - 1)
    have hAm : Measurable A := by dsimp [A, expWeight]; fun_prop
    have hBm : Measurable B := measurable_snd
    have hp' : Measurable (fun x : ℝ≥0∞ => x ^ (β - 1)) := ENNReal.continuous_rpow_const.measurable
    have hUm : Measurable U := hBm.mul (hp'.comp hAm)
    have hma : Measurable (fun p => A p ^ β) := hpβ.comp hAm
    have hmb : Measurable (fun p => B p ^ β) := hpβ.comp hBm
    have hu : (∫⁻ p, U p ∂M) < ⊤ := by
      have haux : ∀ᵐ p ∂M, U p ≤ B p ^ β + A p ^ β :=
        ae_of_all _ fun p => weighted_clock_moment_le _ _ hβ1
      refine lt_of_le_of_lt (lintegral_mono_ae haux) ?_
      rw [lintegral_add_left hmb]
      have he (p : ℝ × ℝ≥0∞) : A p ^ β = expWeight (β * p.1) := by
        unfold A expWeight
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) hβ.le,
          Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
      simp_rw [he]
      exact ENNReal.add_lt_top.mpr ⟨hB, hA⟩
    have hprod : (∫⁻ v : (ℝ × ℝ≥0∞) × ℝ≥0∞, U v.1 * v.2 ^ (β - 1) ∂M.prod D) < ⊤ := by
      rw [lintegral_prod_mul hUm.aemeasurable hp'.aemeasurable]
      exact ENNReal.mul_lt_top hu (hsmall hβ1)
    let L := ENNReal.ofReal ((2 : ℝ) ^ (β - 1))
    have hbound : ∀ᵐ v ∂M.prod D, ENNReal.ofReal (((sumTerm v).toReal ^ β -
        (productTerm v).toReal ^ β) / β) ≤ L * (v.1.2 ^ β + U v.1 * v.2 ^ (β - 1)) := by
      filter_upwards [hfin, hterm] with v hf hv
      have hh := power_increment_bound hβ1 (x := (productTerm v).toReal)
        (u := v.1.2.toReal) ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      rw [hconv v hf.2]
      apply (ENNReal.ofReal_le_ofReal hh).trans_eq
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
        ENNReal.ofReal_add (Real.rpow_nonneg ENNReal.toReal_nonneg _) (by positivity),
        ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hβ.le,
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr hβ1.le),
        ENNReal.ofReal_toReal hv, ENNReal.ofReal_toReal hf.1.ne]
      rw [productTerm, ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr hβ1.le), ← mul_assoc]
    refine lt_of_le_of_lt (lintegral_mono_ae hbound) ?_
    have hBm' : Measurable (fun v : (ℝ × ℝ≥0∞) × ℝ≥0∞ => v.1.2 ^ β) :=
      hpb.comp measurable_fst
    have hsum : Measurable (fun v : (ℝ × ℝ≥0∞) × ℝ≥0∞ => v.1.2 ^ β + U v.1 * v.2 ^ (β - 1)) :=
      hBm'.add ((hUm.comp measurable_fst).mul (hp'.comp measurable_snd))
    rw [lintegral_const_mul _ hsum, lintegral_add_left hBm']
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hb, hprod⟩)


end GrowthFragmentationMartingales.N22
