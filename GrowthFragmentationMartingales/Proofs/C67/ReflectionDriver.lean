/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.ReflectionRemainder
public import GrowthFragmentationMartingales.Proofs.T33.MarkedSpine
public import GrowthFragmentationMartingales.Proofs.T33.CanonicalMother
public import GrowthFragmentationMartingales.Proofs.ExistsCellDriving

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open BGW.Probability

namespace GrowthFragmentationMartingales.C67

open N2Shift N13

private theorem indepIncrements_markedSpine {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {η : Ω → Path}
    (hη : ∀ t, Measurable (fun v => η v t))
    (hind : HasIndepIncrements (fun t v => η v t) ν)
    {rate : ℝ} (hr : 0 ≤ rate) (J : ProbabilityMeasure ℝ) :
    HasIndepIncrements (fun t (p : SpineSample Ω) => markedSpinePath η rate p t)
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
  refine (h.comp (fun _ p => p.2 + p.1.1) (by fun_prop)).congr ?_
  intro i
  exact ae_of_all _ fun p => by
    simp only [Function.comp_apply, X, Y, Prod.fst_sub, markedSpinePath]
    ring

private theorem mgf_markedSwitch_negative (M : ProbabilityMeasure ℝ)
    (hM : ∀ᵐ y ∂(M : Measure ℝ), y < 0)
    {r : ℝ} (hr : 0 ≤ r) {s t : ℝ≥0} (hst : s ≤ t) {q : ℝ} (hq : 0 ≤ q) :
    mgf (fun p => (markedSwitchPath r p t).1 - (markedSwitchPath r p s).1)
        (markedSwitchLaw M) q =
      Real.exp (((t : ℝ) - s) * r * (∫ y, (Real.exp (q * y) - 1) ∂(M : Measure ℝ))) := by
  let f (y : ℝ) := Real.exp (q * y)
  have hf₀ (y : ℝ) : 0 ≤ f y := (Real.exp_pos _).le
  have hf : Integrable f (M : Measure ℝ) := by
    refine (integrable_const (1 : ℝ)).mono' (by unfold f; fun_prop) ?_
    filter_upwards [hM] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (hf₀ y)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hq hy.le)
  have hA := ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hf₀)
  have hB := lintegral_markedSwitch_increment M hr hst q 1 ENNReal.one_ne_top
    (hA ▸ ENNReal.ofReal_ne_top)
  let F (p : (ℕ → ℝ) × (ℕ → ℝ)) :=
    Real.exp (q * ((markedSwitchPath r p t).1 - (markedSwitchPath r p s).1))
  have hpath (u : ℝ≥0) : Measurable (fun p : (ℕ → ℝ) × (ℕ → ℝ) =>
      (markedSwitchPath r p u).1) :=
    ((measurable_markedSwitchPath r).comp (measurable_id.prodMk measurable_const)).fst
  have hF : Measurable F := (((hpath t).sub (hpath s)).const_mul q).exp
  simp only [one_pow, mul_one, one_mul] at hB
  change _ = ENNReal.ofReal (Real.exp (((t : ℝ) - s) * r *
    ((∫⁻ y, ENNReal.ofReal (f y) ∂(M : Measure ℝ)).toReal - 1))) at hB
  rw [← hA, ENNReal.toReal_ofReal (integral_nonneg hf₀)] at hB
  have hB' : ∫⁻ p, ENNReal.ofReal (F p) ∂markedSwitchLaw M =
      ENNReal.ofReal (Real.exp (((t : ℝ) - s) * r * ((∫ y, f y ∂(M : Measure ℝ)) - 1))) := hB
  have hF₀ : ∀ p, 0 ≤ F p := fun _ => (Real.exp_pos _).le
  have hI : Integrable F (markedSwitchLaw M) :=
    (lintegral_ofReal_ne_top_iff_integrable hF.aestronglyMeasurable (ae_of_all _ hF₀)).mp
      (hB' ▸ ENNReal.ofReal_ne_top)
  have he := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hF₀)
      (Real.exp_pos _).le).mp ((ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hF₀)).trans hB')
  change (∫ p, F p ∂markedSwitchLaw M) = _
  rw [integral_sub hf (integrable_const _)]
  simpa using he

/-- Adding an independent finite negative-jump process restores the driver
with the full Laplace exponent. -/
theorem isDriver_add_marked_negative {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {b c : Characteristics} {η : Ω → Path} {l : Ω → ℝ≥0∞}
    (hη : IsDriver b η l ν) (hb : b.killing = 0) (hc : c.killing = 0)
    {r : ℝ} (hr : 0 < r) (M : ProbabilityMeasure ℝ)
    (hM : ∀ᵐ y ∂(M : Measure ℝ), y < 0)
    (hΨ : ∀ q ≥ 0, c.Psi q =
      b.Psi q + ((r * ∫ y, (Real.exp (q * y) - 1) ∂(M : Measure ℝ) : ℝ) : EReal)) :
    IsDriver c (markedSpinePath η r) (fun _ => ⊤ : SpineSample Ω → ℝ≥0∞)
      (ν.prod (markedSwitchLaw M)) := by
  let := hη.isProbabilityMeasure
  refine ⟨inferInstance, measurable_markedSpinePath hη.measurable r, measurable_const,
    isCadlag_markedSpinePath hη.cadlag hr, ?_,
    indepIncrements_markedSpine hη.measurable hη.indep hr.le M, ?_,
    indepFun_const_left ⊤ _, ?_⟩
  · intro p
    simp [markedSpinePath, hη.zero, markedSwitchPath_zero]
  · intro s t hst q hq hfin
    have hfin' : b.Psi q ≠ ⊤ := by
      exact (EReal.add_ne_top_iff_ne_top_left (EReal.coe_ne_bot _) (EReal.coe_ne_top _)).mp
        (hΨ q hq ▸ hfin)
    have hψ := EReal.toReal_add hfin' (psi_ne_bot b q)
      (EReal.coe_ne_top (r * ∫ y, (Real.exp (q * y) - 1) ∂(M : Measure ℝ)))
      (EReal.coe_ne_bot _)
    let X (v : Ω) := η v t - η v s
    let Y (p : (ℕ → ℝ) × (ℕ → ℝ)) := (markedSwitchPath r p t).1 - (markedSwitchPath r p s).1
    have hX : Measurable X := (hη.measurable t).sub (hη.measurable s)
    have hpath (u : ℝ≥0) : Measurable (fun p : (ℕ → ℝ) × (ℕ → ℝ) =>
        (markedSwitchPath r p u).1) :=
      ((measurable_markedSwitchPath r).comp (measurable_id.prodMk measurable_const)).fst
    have hY : Measurable Y := (hpath t).sub (hpath s)
    have he (p : SpineSample Ω) :
        markedSpinePath η r p t - markedSpinePath η r p s = X p.1 + Y p.2 := by
      unfold markedSpinePath X Y
      ring
    have hmX := mgf_map (μ := ν.prod (markedSwitchLaw M))
      (Y := Prod.fst) (X := X) measurable_fst.aemeasurable
      ((hX.const_mul q).exp.aestronglyMeasurable)
    have hmY := mgf_map (μ := ν.prod (markedSwitchLaw M))
      (Y := Prod.snd) (X := Y) measurable_snd.aemeasurable
      ((hY.const_mul q).exp.aestronglyMeasurable)
    rw [Measure.map_fst_prod, measure_univ, one_smul] at hmX
    rw [Measure.map_snd_prod, measure_univ, one_smul] at hmY
    simp_rw [he]
    change mgf (X ∘ Prod.fst + Y ∘ Prod.snd) _ q = _
    calc
      _ = mgf (X ∘ Prod.fst) (ν.prod (markedSwitchLaw M)) q *
          mgf (Y ∘ Prod.snd) (ν.prod (markedSwitchLaw M)) q :=
        (indepFun_prod hX hY).mgf_add' (hX.comp measurable_fst).aestronglyMeasurable
          (hY.comp measurable_snd).aestronglyMeasurable
      _ = _ := by
        rw [← hmX, ← hmY]
        change mgf (fun v => η v t - η v s) ν q *
          mgf (fun p => (markedSwitchPath r p t).1 - (markedSwitchPath r p s).1)
            (markedSwitchLaw M) q = _
        rw [hη.laplace s t hst q hq hfin', mgf_markedSwitch_negative M hM hr.le hst hq,
          ← Real.exp_add, hΨ q hq, hψ]
        simp only [hb, hc, NNReal.coe_zero, add_zero, EReal.toReal_coe]
        congr 1
        ring
  · intro t
    simp [hc]

/-- Without jumps below the half-size ratio the two characteristics coincide. -/
theorem eq_of_no_reflected_jumps {θ : ℝ} (hθ : 1 / 2 < θ) {c cL : Characteristics}
    (hκ : ∀ q ∈ Ioo θ (2 * θ + 1), c.kappa q = (kappaTheta θ q : EReal))
    (hL : IsKappaThetaCell θ cL) (hJ : c.levy (Iio (-Real.log 2)) = 0) : c = cL := by
  obtain ⟨_, _, hc, hcL, hσ, hk, hd⟩ := finite_reflection_triplet hθ hκ hL
  have hz : c.levy.restrict (Iio (-Real.log 2)) = 0 := Measure.restrict_eq_zero.mpr hJ
  rw [hz, add_zero] at hc
  rw [hz, Measure.map_zero, add_zero] at hcL
  simp only [hz, Measure.map_zero, integral_zero_measure, add_zero] at hd
  cases c
  cases cL
  cases hσ
  cases hk
  cases hd
  cases hc.trans hcL.symm
  rfl

/-- Applying the same measurable function to every mark retains the clock
and pushes forward only the mark law. -/
theorem map_markedSwitchLaw (M : ProbabilityMeasure ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    (markedSwitchLaw M).map
      (fun p : (ℕ → ℝ) × (ℕ → ℝ) => (p.1, fun i => f (p.2 i))) =
      markedSwitchLaw (M.map f) := by
  have hm : Measurable (fun m : ℕ → ℝ => fun i => f (m i)) :=
    measurable_pi_iff.mpr fun i => hf.comp (measurable_pi_apply i)
  change ((↑gapLaw : Measure (ℕ → ℝ)).prod (↑(RealWalk.iidLaw M) : Measure (ℕ → ℝ))).map
      (Prod.map id (fun m : ℕ → ℝ => fun i => f (m i))) = _
  rw [← Measure.map_prod_map _ _ measurable_id hm, Measure.map_id]
  unfold markedSwitchLaw
  change _ = (↑gapLaw : Measure (ℕ → ℝ)).prod
    (Measure.infinitePi (fun _ : ℕ => (M : Measure ℝ).map f))
  congr 1
  exact Measure.infinitePi_map_pi _ (fun _ : ℕ => hf)

private theorem isDriver_comp_of_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {ν : Measure Ω} {c : Characteristics} {η : Ω' → Path} {T : Ω → Ω'}
    (hT : Measurable T) (hν : IsProbabilityMeasure ν)
    (h : IsDriver c η (fun _ => ⊤) (ν.map T)) :
    IsDriver c (η ∘ T) (fun _ => ⊤) ν := by
  let := hν
  let := h.isProbabilityMeasure
  refine ⟨hν, fun t => (h.measurable t).comp hT, measurable_const,
    fun p => h.cadlag (T p), fun p => h.zero (T p), ?_, ?_,
    indepFun_const_left ⊤ _, ?_⟩
  · intro l t ht
    let V (i : Fin l) (v : Ω') := η v (t i.succ) - η v (t i.castSucc)
    have hV (i : Fin l) : Measurable (V i) := (h.measurable _).sub (h.measurable _)
    change iIndepFun (fun i => V i ∘ T) ν
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => ((hV i).comp hT).aemeasurable)]
    have he (i : Fin l) : ν.map (V i ∘ T) = (ν.map T).map (V i) :=
      (Measure.map_map (hV i) hT).symm
    simp_rw [he]
    change ν.map ((fun v i => V i v) ∘ T) = _
    rw [← Measure.map_map (Measurable.of_eval hV) hT]
    exact (h.indep l t ht).map_fun_eq_pi_map (fun i => (hV i).aemeasurable)
  · intro s t hst q hq hfin
    exact (mgf_map (X := fun v => η v t - η v s) hT.aemeasurable
      ((((h.measurable t).sub (h.measurable s)).const_mul q).exp.aestronglyMeasurable)).symm.trans
      (h.laplace s t hst q hq hfin)
  · intro t
    have hh := h.lifetime_gt t
    simpa using hh

/-- Apply a function to each mark of a spine sample, leaving the residual
driver and every clock gap intact. -/
def mapSpineMarks {Ω : Type*} (f : ℝ → ℝ) (p : SpineSample Ω) : SpineSample Ω :=
  (p.1, p.2.1, fun i => f (p.2.2 i))

theorem measurable_mapSpineMarks {Ω : Type*} [MeasurableSpace Ω] {f : ℝ → ℝ}
    (hf : Measurable f) : Measurable (mapSpineMarks (Ω := Ω) f) :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk (Measurable.of_eval fun i =>
    hf.comp ((measurable_pi_apply i).comp measurable_snd.snd)))

theorem map_spineLaw_marks {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [SFinite ν] (M : ProbabilityMeasure ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    (ν.prod (markedSwitchLaw M)).map (mapSpineMarks f) =
      ν.prod (markedSwitchLaw (M.map f)) := by
  have hm : Measurable (fun p : (ℕ → ℝ) × (ℕ → ℝ) =>
      (p.1, fun i => f (p.2 i))) :=
    measurable_fst.prodMk <| Measurable.of_eval fun i =>
      hf.comp ((measurable_pi_apply i).comp measurable_snd)
  change (ν.prod (markedSwitchLaw M)).map
    (Prod.map id (fun p : (ℕ → ℝ) × (ℕ → ℝ) => (p.1, fun i => f (p.2 i)))) = _
  rw [← Measure.map_prod_map _ _ measurable_id hm, Measure.map_id, map_markedSwitchLaw M hf]

/-- A common residual driver and a finite marked clock realize both
orientations of the negative jumps below the half-size ratio. -/
theorem exists_reflected_drivers {θ : ℝ} (hθ : 1 / 2 < θ) {c cL : Characteristics}
    (hκ : ∀ q ∈ Ioo θ (2 * θ + 1), c.kappa q = (kappaTheta θ q : EReal))
    (hL : IsKappaThetaCell θ cL) (hJ₀ : c.levy (Iio (-Real.log 2)) ≠ 0) :
    let J := c.levy.restrict (Iio (-Real.log 2))
    let r := (J univ).toReal
    ∃ (Q : Measure ZeroDriver) (M : ProbabilityMeasure ℝ),
      0 < r ∧ J = ENNReal.ofReal r • (M : Measure ℝ) ∧
      IsDriver (reflectionRemainder c) (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q ∧
      IsDriver c (markedSpinePath (fun f : ZeroDriver => f.1.1) r) (fun _ => ⊤)
        (Q.prod (markedSwitchLaw M)) ∧
      IsDriver cL ((markedSpinePath (fun f : ZeroDriver => f.1.1) r) ∘ mapSpineMarks jumpMap)
        (fun _ => ⊤) (Q.prod (markedSwitchLaw M)) := by
  intro J r
  let J' := J.map jumpMap
  let B := reflectionRemainder c
  obtain ⟨hJ, _, _, _, _, hk, _⟩ := finite_reflection_triplet hθ hκ hL
  let : IsFiniteMeasure J := hJ
  have hJpos : J univ ≠ 0 := by
    change c.levy.restrict (Iio (-Real.log 2)) univ ≠ 0
    simpa only [Measure.restrict_apply MeasurableSet.univ, univ_inter] using hJ₀
  have hJfin : J univ ≠ ⊤ := measure_ne_top _ _
  have hr : 0 < r := ENNReal.toReal_pos hJpos hJfin
  let M₀ : Measure ℝ := (J univ)⁻¹ • J
  let M : ProbabilityMeasure ℝ := ⟨M₀, ⟨by
    simp [M₀, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hJpos hJfin]⟩⟩
  have hscale : J = ENNReal.ofReal r • (M : Measure ℝ) := by
    change J = ENNReal.ofReal (J univ).toReal • ((J univ)⁻¹ • J)
    rw [ENNReal.ofReal_toReal hJfin, smul_smul, ENNReal.mul_inv_cancel hJpos hJfin, one_smul]
  have hM : ∀ᵐ y ∂(M : Measure ℝ), y ∈ Iio (-Real.log 2) := by
    change ∀ᵐ y ∂M₀, y ∈ Iio (-Real.log 2)
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Iio) _
  have hMneg : ∀ᵐ y ∂(M : Measure ℝ), y < 0 :=
    hM.mono fun _ hy => hy.trans (neg_lt_zero.mpr (Real.log_pos (by norm_num)))
  have hM' : ∀ᵐ y ∂(M.map jumpMap : Measure ℝ), y < 0 :=
    (ae_map_iff measurable_jumpMap.aemeasurable measurableSet_Iio).mpr
      (hMneg.mono fun _ hy => jumpMap_neg hy)
  have hc : c.killing = 0 := killing_eq_zero_of_kappaTheta hθ hκ hL
  have hcL : cL.killing = 0 := hk.symm.trans hc
  have hb : B.killing = 0 := hc
  obtain ⟨E, mE, P, η, l, hη⟩ := exists_driver B
  let Q : Measure ZeroDriver := P.map (fun v => ⟨N4.driverPath hη v, hη.zero v⟩)
  have hQ : IsDriver B (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q :=
    isDriver_zeroDriver_top hη hb
  let := hQ.isProbabilityMeasure
  have hscale' : J' = ENNReal.ofReal r • (M.map jumpMap : Measure ℝ) := by
    change J.map jumpMap = _
    rw [hscale, Measure.map_smul _ measurable_jumpMap.aemeasurable]
    rfl
  have hexp (A : Measure ℝ) (P : ProbabilityMeasure ℝ)
      (hA : A = ENNReal.ofReal r • (P : Measure ℝ)) (q : ℝ) :
      ∫ y, (Real.exp (q * y) - 1) ∂A =
        r * ∫ y, (Real.exp (q * y) - 1) ∂(P : Measure ℝ) := by
    rw [hA, integral_smul_measure, ENNReal.toReal_ofReal hr.le, smul_eq_mul]
  have hΨ (q : ℝ) (hq : 0 ≤ q) := psi_finite_reflection hθ hκ hL hq
  refine ⟨Q, M, hr, hscale, hQ, isDriver_add_marked_negative hQ hb hc hr M hMneg ?_, ?_⟩
  · intro q hq
    have hh := (hΨ q hq).1
    change c.Psi q = B.Psi q + ((∫ y, (Real.exp (q * y) - 1) ∂J : ℝ) : EReal) at hh
    rwa [hexp J M hscale q] at hh
  · refine isDriver_comp_of_map (measurable_mapSpineMarks measurable_jumpMap) inferInstance ?_
    rw [map_spineLaw_marks Q M measurable_jumpMap]
    refine isDriver_add_marked_negative hQ hb hcL hr (M.map jumpMap) hM' ?_
    intro q hq
    have hh := (hΨ q hq).2
    change cL.Psi q = B.Psi q + ((∫ y, (Real.exp (q * y) - 1) ∂J' : ℝ) : EReal) at hh
    rwa [hexp J' (M.map jumpMap) hscale' q] at hh

end GrowthFragmentationMartingales.C67
