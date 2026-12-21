/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Lemma3_2

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N22

open N6

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
  {α x w : ℝ}

/-- Integrating a size test over the labelled population ignores the generation labels. -/
private theorem lintegral_enrichedPop_size {y : Ulam → Path} {l : Ulam → ℝ≥0∞}
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (t : ℝ≥0) :
    (∫⁻ p, f p.1 ∂enrichedPop α x y l t) =
      ∑' u : Ulam, (open Classical in
        if 0 < cellAt α x y l u t then f (cellAt α x y l u t) else 0) := by
  classical
  rw [enrichedPop, lintegral_sum_measure]
  apply tsum_congr
  intro u
  split_ifs with hu
  · exact lintegral_dirac' _ (hf.comp measurable_fst)
  · simp

private theorem lintegral_pop_size {y : Ulam → Path} {l : Ulam → ℝ≥0∞}
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (t : ℝ≥0) :
    (∫⁻ z, f z ∂pop α x y l t) =
      ∑' u : Ulam, (open Classical in
        if 0 < cellAt α x y l u t then f (cellAt α x y l u t) else 0) := by
  rw [pop, lintegral_map hf measurable_fst, lintegral_enrichedPop_size hf]

private theorem measurable_popSum (hξ : IsCellDriving c ξ ζ μ) (t : ℝ≥0) :
    Measurable (fun v => popSum α x (ξ v) (ζ v) w t) := by
  classical
  apply Measurable.tsum
  intro u
  have hu := measurable_cellAt hξ α x u t
  exact (hu.pow_const w).ennreal_ofReal.ite (measurableSet_lt measurable_const hu) measurable_const

/-- The expected power sum after elapsed time `d` from one cell of size `z`. -/
@[expose] noncomputable def meanPopSum (α w : ℝ) (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞)
    (μ : Measure Ω) (d : ℝ≥0) (z : ℝ) : ℝ≥0∞ :=
  ∫⁻ v, popSum α z (ξ v) (ζ v) w d ∂μ

private theorem measurable_meanPopSum [IsProbabilityMeasure μ] (hξ : IsCellDriving c ξ ζ μ)
    (d : ℝ≥0) : Measurable (meanPopSum α w ξ ζ μ d) := by
  classical
  apply Measurable.lintegral_prod_right
  apply Measurable.tsum
  intro u
  have hu : Measurable (fun p : ℝ × Ω => cellAt α p.1 (ξ p.2) (ζ p.2) u d) :=
    measurable_cellAt_param (x := (Prod.fst : ℝ × Ω → ℝ))
      (y := fun p v => N4.driverPath (hξ.isDriver v) p.2)
      (l := ζ ∘ Prod.snd) measurable_fst
      (fun v => (N4.measurable_driverPath (hξ.isDriver v)).comp measurable_snd)
      (fun v => (hξ.isDriver v).measurable_lifetime.comp measurable_snd) α u measurable_const
  exact (hu.pow_const w).ennreal_ofReal.ite (measurableSet_lt measurable_const hu) measurable_const

omit mΩ in
private theorem popFiltration_le_enriched (s : ℝ≥0) :
    popFiltration α x ξ ζ s ≤ enrichedFiltration α x ξ ζ s := by
  apply iSup₂_le
  intro t ht
  exact ((Measure.measurable_map _ measurable_fst).comp
    (comap_measurable (fun v => enrichedPop α x (ξ v) (ζ v) t))).comap_le.trans
      (le_iSup₂_of_le t ht le_rfl)

omit mΩ in
private theorem measurable_pop_at_cut (s : ℝ≥0) :
    Measurable[popFiltration α x ξ ζ s] (fun v => pop α x (ξ v) (ζ v) s) :=
  (comap_measurable (fun v => pop α x (ξ v) (ζ v) s)).mono
    (le_iSup₂_of_le s le_rfl le_rfl) le_rfl

/-- The branching law identifies the conditional extended mean from the population at the cut. -/
theorem setLIntegral_popSum_branching [IsProbabilityMeasure μ]
    {wp : ℝ} (hadm : c.IsAdmissible wp) (hx : 0 < x) (hξ : IsCellDriving c ξ ζ μ)
    (s d : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[popFiltration α x ξ ζ s] A) :
    (∫⁻ v in A, popSum α x (ξ v) (ζ v) w (s + d) ∂μ) =
      ∫⁻ v in A, (∫⁻ z, meanPopSum α w ξ ζ μ d z ∂pop α x (ξ v) (ζ v) s) ∂μ := by
  classical
  let f (z : ℝ) := ENNReal.ofReal (z ^ w)
  have hf : Measurable f := by fun_prop
  let G (P : ℝ≥0 → Measure (ℝ × ℕ)) := ∫⁻ p, f p.1 ∂P d
  have hG : Measurable G :=
    (Measure.measurable_lintegral (hf.comp measurable_fst)).comp (measurable_pi_apply d)
  have he := lemma3_2_proof c wp α x hadm hx Ω μ ξ ζ hξ s G hG A
    (popFiltration_le_enriched s _ hA)
  convert he using 1
  · apply lintegral_congr
    intro v
    exact (lintegral_enrichedPop_size hf (s + d)).symm
  · apply lintegral_congr
    intro v
    rw [lintegral_pop_size (measurable_meanPopSum hξ d)]
    let z (u : Ulam) := cellAt α x (ξ v) (ζ v) u s
    let H (u : Ulam) (p : Ulam → Ω) :=
      if 0 < z u then popSum α (z u) (ξ (p u)) (ζ (p u)) w d else 0
    have hH u : Measurable (H u) := by
      by_cases hu : 0 < z u
      · simpa only [H, hu, ite_true, Function.comp_def] using
          (measurable_popSum (α := α) (x := z u) (w := w) hξ d).comp (measurable_pi_apply u)
      · simp [H, hu]
    have hrow (p : Ulam → Ω) :
        G (branchingPopulation α x ξ ζ s (v, p)) = ∑' u, H u p := by
      change (∫⁻ a, f a.1 ∂branchingPopulation α x ξ ζ s (v, p) d) = _
      rw [branchingPopulation, lintegral_sum_measure]
      apply tsum_congr
      intro u
      by_cases hu : 0 < z u
      · have hshift : Measurable (shiftGen u.length) :=
          measurable_fst.prodMk ((measurable_of_countable (fun n : ℕ => n + u.length)).comp
            measurable_snd)
        simp only [H, z, hu, ite_true] at *
        have htest : Measurable (fun a : ℝ × ℕ => f a.1) := hf.comp measurable_fst
        rw [lintegral_map htest hshift]
        exact lintegral_enrichedPop_size hf d
      · simp [H, z, hu]
    change _ = ∫⁻ p, G (branchingPopulation α x ξ ζ s (v, p)) ∂_
    simp_rw [hrow]
    rw [lintegral_tsum (fun u => (hH u).aemeasurable)]
    apply tsum_congr
    intro u
    by_cases hu : 0 < z u
    · simp only [← show z u = cellAt α x (ξ v) (ζ v) u s from rfl, hu, ite_true, H]
      exact ((measurePreserving_eval_infinitePi (fun _ : Ulam => μ) u).lintegral_comp
        (measurable_popSum (α := α) (x := z u) (w := w) hξ d)).symm
    · simp [H, z, hu]

/-- The expected power bound from one cell gives integrability and the supermartingale
inequality. Equality in the one-cell bound gives the martingale identity. -/
theorem condExp_popSum_of_mean_bound [IsProbabilityMeasure μ]
    {wp : ℝ} (hadm : c.IsAdmissible wp) (hx : 0 < x) (hξ : IsCellDriving c ξ ζ μ)
    (hbound : ∀ z > 0, ∀ d, meanPopSum α w ξ ζ μ d z ≤ ENNReal.ofReal (z ^ w))
    {s t : ℝ≥0} (hst : s ≤ t) :
    let M (d : ℝ≥0) (v : Ω) := (popSum α x (ξ v) (ζ v) w d).toReal
    Integrable (M t) μ ∧
      μ[M t | popFiltration α x ξ ζ s] ≤ᵐ[μ] M s ∧
      ((∀ z > 0, meanPopSum α w ξ ζ μ (t - s) z = ENNReal.ofReal (z ^ w)) →
        μ[M t | popFiltration α x ξ ζ s] =ᵐ[μ] M s) := by
  intro M
  classical
  let P (d : ℝ≥0) (v : Ω) := popSum α x (ξ v) (ζ v) w d
  let K (v : Ω) := ∫⁻ z, meanPopSum α w ξ ζ μ (t - s) z ∂pop α x (ξ v) (ζ v) s
  let F := popFiltration α x ξ ζ s
  let _ : MeasurableSpace Ω := mΩ
  have hF : F ≤ mΩ :=
    (popFiltration_le_enriched (α := α) (x := x) (ξ := ξ) (ζ := ζ) s).trans (enrichedFiltration_le hξ α x s)
  have hK : Measurable[F] K :=
    (Measure.measurable_lintegral (measurable_meanPopSum hξ (t - s))).comp (measurable_pop_at_cut s)
  have hKP (v : Ω) : K v ≤ P s v := by
    dsimp only [K, P]
    rw [lintegral_pop_size (measurable_meanPopSum hξ (t - s)), popSum]
    apply ENNReal.tsum_le_tsum
    intro u
    split_ifs with hu
    · exact hbound _ hu _
    · rfl
  have hP (d : ℝ≥0) : (∫⁻ v, P d v ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound x hx d)
  have hKfin : (∫⁻ v, K v ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top (hP s) (lintegral_mono hKP)
  have hKi := integrable_toReal_of_lintegral_ne_top
    (hK.mono hF le_rfl).aemeasurable hKfin
  have hMi (d : ℝ≥0) : Integrable (M d) μ :=
    integrable_toReal_of_lintegral_ne_top (measurable_popSum hξ d).aemeasurable (hP d)
  have hcond : μ[M t | F] =ᵐ[μ] fun v => (K v).toReal := by
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hF (hMi t) (fun _ _ _ => hKi.integrableOn)
      (fun A hA _ => ?_) hK.ennreal_toReal.stronglyMeasurable.aestronglyMeasurable
    have hg := setLIntegral_popSum_branching (w := w) hadm hx hξ s (t - s) hA
    rw [add_tsub_cancel_of_le hst] at hg
    change (∫ v in A, (K v).toReal ∂μ) = ∫ v in A, (P t v).toReal ∂μ
    rw [integral_toReal (hK.mono hF le_rfl).aemeasurable
        ((ae_lt_top (hK.mono hF le_rfl) hKfin).filter_mono (ae_mono Measure.restrict_le_self)),
      integral_toReal (measurable_popSum hξ t).aemeasurable
        ((ae_lt_top (measurable_popSum hξ t) (hP t)).filter_mono
          (ae_mono Measure.restrict_le_self))]
    exact congrArg ENNReal.toReal hg.symm
  refine ⟨hMi t, ?_, ?_⟩
  · filter_upwards [hcond, ae_lt_top (measurable_popSum hξ s) (hP s)] with v hv hfin
    exact hv.trans_le (ENNReal.toReal_mono hfin.ne (hKP v))
  · intro he
    refine hcond.trans (Filter.Eventually.of_forall fun v => ?_)
    change (K v).toReal = (P s v).toReal
    congr 1
    dsimp only [K, P]
    rw [lintegral_pop_size (measurable_meanPopSum hξ (t - s)), popSum]
    apply tsum_congr
    intro u
    split_ifs with hu
    · exact he _ hu
    · rfl

end GrowthFragmentationMartingales.N22
