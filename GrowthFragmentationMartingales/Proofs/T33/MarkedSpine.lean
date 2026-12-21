/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T33.SwitchTransform
public import GrowthFragmentationMartingales.Proofs.T33.ShiftedLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal
open BGW.Probability BGW.Skorokhod

namespace GrowthFragmentationMartingales.N13

open N2Shift

abbrev SpineSample (Ω : Type*) := Ω × ((ℕ → ℝ) × (ℕ → ℝ))

/-- The probability distribution of a logarithmic daughter mark. -/
noncomputable def daughterMarkProbability (c : Characteristics) (w : ℝ)
    (hroot : c.IsRoot w) (hneg : c.levy (Iio 0) ≠ 0) : ProbabilityMeasure ℝ :=
  ⟨daughterMarkLaw c w, isProbabilityMeasure_daughterMarkLaw hroot hneg⟩

/-- Add the marked jumps to the independent Esscher mother path. -/
noncomputable def markedSpinePath {Ω : Type*} (η : Ω → Path) (rate : ℝ)
    (p : SpineSample Ω) (t : ℝ≥0) : ℝ :=
  η p.1 t + (markedSwitchPath rate p.2 t).1

theorem measurable_markedSpinePath {Ω : Type*} [MeasurableSpace Ω] {η : Ω → Path}
    (hη : ∀ t, Measurable (fun v => η v t)) (rate : ℝ) (t : ℝ≥0) :
    Measurable (fun p : SpineSample Ω => markedSpinePath η rate p t) :=
  ((hη t).comp measurable_fst).add
    (((measurable_markedSwitchPath rate).comp
      (measurable_snd.prodMk measurable_const)).fst)

theorem isCadlag_markedSpinePath {Ω : Type*} {η : Ω → Path}
    (hη : ∀ v, IsCadlag (η v)) {rate : ℝ} (hr : 0 < rate) (p : SpineSample Ω) :
    IsCadlag (markedSpinePath η rate p) :=
  (hη p.1).add ((isCadlag_markedSwitchPath hr p.2).continuous_comp continuous_fst)

private theorem hasIndepIncrements_add_markedSwitch {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {η : Ω → Path}
    (hη : ∀ t, Measurable (fun v => η v t))
    (hind : HasIndepIncrements (fun t v => η v t) ν)
    {rate : ℝ} (hr : 0 ≤ rate) (J : ProbabilityMeasure ℝ) :
    HasIndepIncrements (fun t (p : SpineSample Ω) =>
      (markedSpinePath η rate p t, (switchCount rate p.2.1 t : ℝ)))
      (ν.prod (markedSwitchLaw J)) := by
  intro l t ht
  let X (i : Fin l) (v : Ω) := η v (t i.succ) - η v (t i.castSucc)
  let Y (i : Fin l) (p : (ℕ → ℝ) × (ℕ → ℝ)) :=
    markedSwitchPath rate p (t i.succ) - markedSwitchPath rate p (t i.castSucc)
  have hX (i : Fin l) : Measurable (X i) := (hη _).sub (hη _)
  have hstep (s : ℝ≥0) : Measurable (fun p : (ℕ → ℝ) × (ℕ → ℝ) => markedSwitchPath rate p s) :=
    (measurable_markedSwitchPath rate).comp (measurable_id.prodMk measurable_const)
  have hY (i : Fin l) : Measurable (Y i) := (hstep _).sub (hstep _)
  have h : iIndepFun (fun (i : Fin l) (p : SpineSample Ω) => (Y i p.2, X i p.1))
      (ν.prod (markedSwitchLaw J)) := by
    refine iIndepFun_of_conditional_sections hX (hind l t ht)
      (fun i => ((hY i).comp measurable_snd).prodMk ((hX i).comp measurable_fst)) ?_ ?_
    · intro a
      exact (hasIndepIncrements_markedSwitchPath hr J l t ht).comp (fun i p => (p, X i a))
        (fun _ => measurable_id.prodMk measurable_const)
    · intro i S hS
      refine ⟨fun x => (markedSwitchLaw J) ((fun p => (Y i p, x)) ⁻¹' S), ?_, fun _ => rfl⟩
      have hm : MeasurableSet ((fun p : ℝ × ((ℕ → ℝ) × (ℕ → ℝ)) => (Y i p.2, p.1)) ⁻¹' S) :=
        (((hY i).comp measurable_snd).prodMk measurable_fst) hS
      exact measurable_measure_prodMk_left hm
  refine (h.comp (fun _ p => (p.2 + p.1.1, p.1.2)) (by fun_prop)).congr ?_
  intro i
  exact ae_of_all _ fun p => Prod.ext (by
    simp only [Function.comp_apply, X, Y, Prod.fst_sub, markedSpinePath]
    ring) rfl

private theorem lintegral_exp_increment {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {d : Characteristics} {η : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hη : IsDriver d η ζ ν) {s t : ℝ≥0} (hst : s ≤ t) {q : ℝ}
    (hq : 0 ≤ q) (hfin : d.Psi q ≠ ⊤) :
    (∫⁻ v, ENNReal.ofReal (Real.exp (q * (η v t - η v s))) ∂ν) =
      ENNReal.ofReal (Real.exp (((t : ℝ) - s) * ((d.Psi q).toReal + d.killing))) := by
  let := hη.isProbabilityMeasure
  have he := hη.laplace s t hst q hq hfin
  have hi : Integrable (fun v => Real.exp (q * (η v t - η v s))) ν :=
    mgf_pos_iff.mp (he ▸ Real.exp_pos _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact congrArg ENNReal.ofReal he

/-- The independent superposition of the Esscher mother and marked switches is
the marked Lévy driver of the spine. -/
theorem isMarkedDriver_markedSpine {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {c : Characteristics} {w : ℝ} (hw : 0 < w) (hroot : c.kappa w = 0)
    (hneg : c.levy (Iio 0) ≠ 0) {hexp} {η : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hη : IsDriver (esscherCharacteristics c w hw (hroot.symm ▸ EReal.zero_ne_top) hexp) η ζ ν) :
    let a := -(c.Psi w).toReal
    IsMarkedDriver c w (markedSpinePath η a) (fun p => switchCount a p.2.1)
      (ν.prod (markedSwitchLaw (daughterMarkProbability c w ⟨hw.le, hroot⟩ hneg))) := by
  let hroot' : c.IsRoot w := ⟨hw.le, hroot⟩
  let rate := -(c.Psi w).toReal
  let D := daughterMarkProbability c w hroot' hneg
  let d := esscherCharacteristics c w hw (hroot.symm ▸ EReal.zero_ne_top) hexp
  let := hη.isProbabilityMeasure
  have hr : 0 < rate := neg_pos.mpr (N5.root_psi_toReal_neg hroot' hneg)
  have hkill : d.killing = 0 := rfl
  change IsMarkedDriver c w (markedSpinePath η rate) (fun p => switchCount rate p.2.1)
    (ν.prod (markedSwitchLaw D))
  refine ⟨inferInstance, measurable_markedSpinePath hη.measurable rate, ?_,
    isCadlag_markedSpinePath hη.cadlag hr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    exact (measurable_switchCount rate).comp (measurable_snd.fst.prodMk measurable_const)
  · intro p
    simp [markedSpinePath, hη.zero, markedSwitchPath_zero]
  · intro p
    exact switchCount_zero _ _
  · intro p
    exact monotone_switchCount hr.le _
  · intro p
    exact isCadlag_switchCount_comp hr p.2.1 Nat.cast
  · exact hasIndepIncrements_add_markedSwitch hη.measurable hη.indep hr.le D
  · intro s t hst q hq hQ z hz hz1
    have hcQ := (psi_ne_top_iff c (q + w)).mpr (largeMoment_ne_top_of_kappa_ne_top hQ)
    obtain ⟨hdQ, hd⟩ :=
      esscherCharacteristics_psi hw (hroot.symm ▸ EReal.zero_ne_top) hexp hq hcQ
    let m := daughterLevy c w univ
    let B := c.daughterIntegral (q + w)
    have hm : m = ENNReal.ofReal rate := daughterLevy_rate hroot'
    have hB : B ≠ ⊤ := negativeMoment_ne_top_of_kappa_ne_top hQ
    have hm0 : m ≠ 0 := hm ▸ (ENNReal.ofReal_pos.mpr hr).ne'
    have hA : (∫⁻ x, ENNReal.ofReal (Real.exp (q * x)) ∂(D : Measure ℝ)) = m⁻¹ * B := by
      change (∫⁻ x, ENNReal.ofReal (Real.exp (q * x)) ∂daughterMarkLaw c w) = _
      rw [daughterMarkLaw, lintegral_smul_measure, lintegral_daughterLevy_exp, smul_eq_mul]
    have hAz : (ENNReal.ofReal z * (m⁻¹ * B)).toReal = z * rate⁻¹ * B.toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, hm,
        ENNReal.toReal_ofReal hz, ENNReal.toReal_ofReal hr.le, mul_assoc]
    have hκ := kappa_toReal_eq_esscher_add_daughter hw hroot hexp hq hQ
    change (c.kappa (q + w)).toReal = (d.Psi q).toReal + _ - m.toReal at hκ
    rw [lintegral_daughterLevy_exp, hm, ENNReal.toReal_ofReal hr.le] at hκ
    let F (p : SpineSample Ω) := Real.exp (q * (markedSpinePath η rate p t -
          markedSpinePath η rate p s)) *
        z ^ (switchCount rate p.2.1 t - switchCount rate p.2.1 s)
    have hF0 (p : SpineSample Ω) : 0 ≤ F p :=
      mul_nonneg (Real.exp_pos _).le (pow_nonneg hz _)
    have hFm : Measurable F := by
      have hN (t' : ℝ≥0) : Measurable (fun p : SpineSample Ω => switchCount rate p.2.1 t') :=
        (measurable_switchCount rate).comp (measurable_snd.fst.prodMk measurable_const)
      unfold F
      exact ((((measurable_markedSpinePath hη.measurable rate t).sub
        (measurable_markedSpinePath hη.measurable rate s)).const_mul q).exp).mul
          ((measurable_of_countable (fun k : ℕ => z ^ k)).comp ((hN t).sub (hN s)))
    let E := Real.exp (((t : ℝ) - s) * ((c.kappa (q + w)).toReal + (z - 1) * B.toReal))
    have hFE : (∫⁻ p, ENNReal.ofReal (F p) ∂ν.prod (markedSwitchLaw D)) = ENNReal.ofReal E := by
      have hsplit (p : SpineSample Ω) : ENNReal.ofReal (F p) =
          ENNReal.ofReal (Real.exp (q * (η p.1 t - η p.1 s))) *
            (ENNReal.ofReal (Real.exp (q * ((markedSwitchPath rate p.2 t).1 -
            (markedSwitchPath rate p.2 s).1))) *
            (ENNReal.ofReal z) ^ (switchCount rate p.2.1 t - switchCount rate p.2.1 s)) := by
        have harg : q * (markedSpinePath η rate p t - markedSpinePath η rate p s) =
          q * (η p.1 t - η p.1 s) +
          q * ((markedSwitchPath rate p.2 t).1 - (markedSwitchPath rate p.2 s).1) := by
          unfold markedSpinePath
          ring
        dsimp only [F]
        rw [harg, Real.exp_add, ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le
          (Real.exp_pos _).le), ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow hz, mul_assoc]
      have hL : Measurable (fun v => ENNReal.ofReal (Real.exp (q * (η v t - η v s)))) :=
        (((hη.measurable t).sub (hη.measurable s)).const_mul q).exp.ennreal_ofReal
      have hp (s' : ℝ≥0) : Measurable (fun p : (ℕ → ℝ) × (ℕ → ℝ) =>
          (markedSwitchPath rate p s').1) :=
        ((measurable_markedSwitchPath rate).comp (measurable_id.prodMk measurable_const)).fst
      have hn (s' : ℝ≥0) : Measurable (fun p : (ℕ → ℝ) × (ℕ → ℝ) => switchCount rate p.1 s') :=
        (measurable_switchCount rate).comp (measurable_fst.prodMk measurable_const)
      have hR : Measurable (fun p : (ℕ → ℝ) × (ℕ → ℝ) =>
          ENNReal.ofReal (Real.exp (q * ((markedSwitchPath rate p t).1 -
            (markedSwitchPath rate p s).1))) *
          (ENNReal.ofReal z) ^ (switchCount rate p.1 t - switchCount rate p.1 s)) :=
        ((((hp t).sub (hp s)).const_mul q).exp.ennreal_ofReal).mul
          ((measurable_of_countable (fun n : ℕ => ENNReal.ofReal z ^ n)).comp ((hn t).sub (hn s)))
      simp_rw [hsplit]
      rw [lintegral_prod_mul hL.aemeasurable hR.aemeasurable,
        lintegral_exp_increment hη hst hq hdQ, hkill, NNReal.coe_zero, add_zero,
        lintegral_markedSwitch_increment D hr.le hst q _ ENNReal.ofReal_ne_top
          (by rw [hA]; exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hm0) hB),
        hA, hAz, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      unfold E
      rw [hκ]
      congr 2
      field_simp [hr.ne']
      ring
    have hInt : Integrable F (ν.prod (markedSwitchLaw D)) :=
      (lintegral_ofReal_ne_top_iff_integrable hFm.aestronglyMeasurable (ae_of_all _ hF0)).mp
        (hFE ▸ ENNReal.ofReal_ne_top)
    have hEf : 0 ≤ ∫ p, F p ∂ν.prod (markedSwitchLaw D) := integral_nonneg hF0
    exact (ENNReal.ofReal_eq_ofReal_iff hEf (Real.exp_pos _).le).mp
      ((ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hF0)).trans hFE)

end GrowthFragmentationMartingales.N13
