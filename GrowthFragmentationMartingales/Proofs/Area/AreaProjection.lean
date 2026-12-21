/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Area.Nonexplosion
public import GrowthFragmentationMartingales.Proofs.P41.HistoryLimit
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N26

open N6 N19 N20

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

private theorem tendsto_setLIntegral_genMartingale_lower (h : IsCellDriving c ξ ζ μ) {α x m p : ℝ}
    (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hx : 0 < x) (s : Set Ω) :
    Tendsto (fun n => ∫⁻ w in s, genMartingale α x (ξ w) (ζ w) m n ∂μ) atTop
      (𝓝 (∫⁻ w in s, genLimit α x (ξ w) (ζ w) m ∂μ)) := by
  have hroot : c.IsRoot m := ⟨hm.1.le, hm.2.2.1⟩
  let B (n : ℕ) (w : Ω) := genMartingale α x (ξ w) (ζ w) m n
  let Z (w : Ω) := genLimit α x (ξ w) (ζ w) m
  have hB (n : ℕ) : Measurable (B n) := measurable_genSum h α x m (n + 1)
  have hZ : Measurable Z := measurable_genLimit h α x m
  have hfin (n : ℕ) : (∫⁻ w, B n w ∂μ) ≠ ⊤ :=
    (lintegral_genSum h hroot ha.1 hx α (n + 1)).trans_ne ENNReal.ofReal_ne_top
  have hfinZ : (∫⁻ w, Z w ∂μ) ≠ ⊤ := (lintegral_genLimit_lower h ha hm hx).trans_ne ENNReal.ofReal_ne_top
  have hi (n : ℕ) : Integrable (fun w => (B n w).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top (hB n).aemeasurable (hfin n)
  have hiZ : Integrable (fun w => (Z w).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hZ.aemeasurable hfinZ
  have hdiff (n : ℕ) : edist (∫ w in s, (B n w).toReal ∂μ) (∫ w in s, (Z w).toReal ∂μ) ≤
      ∫⁻ w, ‖(B n w).toReal - (Z w).toReal‖ₑ ∂μ := by
    rw [edist_eq_enorm_sub, ← integral_sub (hi n).restrict hiZ.restrict]
    exact (enorm_integral_le_lintegral_enorm _).trans (setLIntegral_le_lintegral _ _)
  have ht : Tendsto (fun n => ∫ w in s, (B n w).toReal ∂μ) atTop (𝓝 (∫ w in s, (Z w).toReal ∂μ)) := by
    rw [tendsto_iff_edist_tendsto_0]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_genMartingale_l1_lower h (α := α) ha hm hx) (fun _ => zero_le) hdiff
  have he (n : ℕ) : ENNReal.ofReal (∫ w in s, (B n w).toReal ∂μ) = ∫⁻ w in s, B n w ∂μ := by
    rw [integral_toReal (hB n).aemeasurable (ae_restrict_of_ae (ae_lt_top (hB n) (hfin n))),
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top (hfin n) (setLIntegral_le_lintegral _ _))]
  have heZ : ENNReal.ofReal (∫ w in s, (Z w).toReal ∂μ) = ∫⁻ w in s, Z w ∂μ := by
    rw [integral_toReal hZ.aemeasurable (ae_restrict_of_ae (ae_lt_top hZ hfinZ)),
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top hfinZ (setLIntegral_le_lintegral _ _))]
  simpa only [Function.comp_def, he, heZ, B, Z] using
    (ENNReal.continuous_ofReal.tendsto _).comp ht

private theorem tendsto_setLIntegral_bornAreaAtDepth (h : IsCellDriving c ξ ζ μ) {α x m p : ℝ}
    (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hx : 0 < x) (t : ℝ≥0) (s : Set Ω)
    {A : Ω → Measure (ℕ → ℕ)} (hA : ∀ᵐ w ∂μ, IsAreaMeasure α x (ξ w) (ζ w) m (A w)) :
    Tendsto (fun n => ∫⁻ w in s, bornAreaAtDepth α x m (ξ w) (ζ w) t n ∂μ) atTop
      (𝓝 (∫⁻ w in s, bornArea α x m (ξ w) (ζ w) t ∂μ)) := by
  let Z (w : Ω) := genLimit α x (ξ w) (ζ w) m
  have hq : c.IsRoot m := ⟨hm.1.le, hm.2.2.1⟩
  have hfin : (∫⁻ w, Z w ∂μ) ≠ ⊤ := (lintegral_genLimit_lower h ha hm hx).trans_ne ENNReal.ofReal_ne_top
  refine tendsto_lintegral_of_dominated_convergence Z (measurable_bornAreaAtDepth h α x m t) ?_
    (ne_top_of_le_ne_top hfin (setLIntegral_le_lintegral _ _)) ?_
  · intro n
    apply ae_restrict_of_ae
    filter_upwards [hA] with w hw
    change bornAreaAtDepth α x m (ξ w) (ζ w) t n ≤ genLimit α x (ξ w) (ζ w) m
    rw [bornAreaAtDepth_eq_measure hw, ← areaMeasure_univ_eq_genLimit hw]
    exact measure_mono (subset_univ _)
  · apply ae_restrict_of_ae
    filter_upwards [hA, ae_bornArea_eq_measure h hq ha.1 hx hA,
      ae_genMartingale_tendsto_genLimit h (α := α) hq ha.1 hx] with w hw he hf
    have : IsFiniteMeasure (A w) := ⟨(areaMeasure_univ_eq_genLimit hw).trans_lt hf.1.lt_top⟩
    simpa only [bornAreaAtDepth_eq_measure hw, he t] using tendsto_measure_bornCylinderEvent (A w) α x (ξ w) (ζ w) t

private theorem setLIntegral_genLimit_eq_bornArea_add_popSum_truncated (h : IsCellDriving c ξ ζ μ)
    {α x m p : ℝ} (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hx : 0 < x) (t : ℝ≥0) (k : ℕ)
    {S : Set (EnrichedHistory t)} (hS : MeasurableSet S)
    {A : Ω → Measure (ℕ → ℕ)} (hA : ∀ᵐ w ∂μ, IsAreaMeasure α x (ξ w) (ζ w) m (A w)) :
    let s := pastThrough α x ξ ζ t k ⁻¹' S
    (∫⁻ w in s, genLimit α x (ξ w) (ζ w) m ∂μ) =
      (∫⁻ w in s, bornArea α x m (ξ w) (ζ w) t ∂μ) + ∫⁻ w in s, popSum α x (ξ w) (ζ w) m t ∂μ := by
  classical
  intro s
  have hq : c.IsRoot m := ⟨hm.1.le, hm.2.2.1⟩
  have hs : MeasurableSet[enrichedFiltration α x ξ ζ t] s := by
    rw [enrichedFiltration_eq_comap_past]
    exact ⟨truncateHistory k ⁻¹' S, measurable_truncateHistory t k hS, rfl⟩
  have hL : Tendsto (fun n => ∫⁻ w in s, liveCutMass α x m (ξ w) (ζ w) t n ∂μ) atTop
      (𝓝 (∫⁻ w in s, popSum α x (ξ w) (ζ w) m t ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun w => popSum α x (ξ w) (ζ w) m t)
      (fun n => (measurable_liveCutMass t n).mono (enrichedFiltration_le h α x t) le_rfl)
      (fun n => ae_of_all _ fun w => liveCutMass_le_popSum α x m (ξ w) (ζ w) t n)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((setLIntegral_le_lintegral _ _).trans
        (lintegral_popSum_le h hq ha.1 hx t)))
      (ae_of_all _ fun w => tendsto_liveCutMass α x m (ξ w) (ζ w) t)
  have hD := tendsto_setLIntegral_bornAreaAtDepth h ha hm hx t s hA
  have hf (n : ℕ) : (∫⁻ w in s, genMartingale α x (ξ w) (ζ w) m (n + k) ∂μ) =
      (∫⁻ w in s, bornAreaAtDepth α x m (ξ w) (ζ w) t (n + k + 1) ∂μ) +
        ∫⁻ w in s, liveCutMass α x m (ξ w) (ζ w) t (n + k + 1) ∂μ := by
    have hs' : MeasurableSet[previousFiltration h (n + k + 1)] s :=
      genFiltration_le_previousFiltration h α x (by omega : k < n + k + 1) _
        (measurable_pastThrough_generation h t k hS)
    rw [setLIntegral_bornAreaAtDepth_eq_birthMass h ha hm hx t (n + k + 1) hs']
    have he := setLIntegral_unborn_eq_live h (α := α) hq ha.1 hx t (n + k + 1) hs
    change (∫⁻ w in s, unbornBirthMass α x m (ξ w) (ζ w) t (n + k + 1) ∂μ) =
      (∫⁻ w in s, liveCutMass α x m (ξ w) (ζ w) t (n + k + 1) ∂μ) at he
    rw [← he, ← lintegral_add_left (measurable_bornBirthMass h α x m t (n + k + 1))]
    apply lintegral_congr
    intro w
    exact (unborn_add_born_eq_genSum α x m (ξ w) (ζ w) t (n + k + 1)).symm.trans (add_comm _ _)
  refine tendsto_nhds_unique ((tendsto_setLIntegral_genMartingale_lower h ha hm hx s).comp
    (tendsto_add_atTop_nat k)) ?_
  change Tendsto (fun n : ℕ => ∫⁻ w in s, genMartingale α x (ξ w) (ζ w) m (n + k) ∂μ) atTop _
  simp_rw [hf]
  exact (hD.comp ((tendsto_add_atTop_nat 1).comp (tendsto_add_atTop_nat k))).add
    (hL.comp ((tendsto_add_atTop_nat 1).comp (tendsto_add_atTop_nat k)))

/-- The area decomposition tested on arbitrary events in the enriched past. -/
theorem setLIntegral_genLimit_eq_bornArea_add_popSum (h : IsCellDriving c ξ ζ μ)
    {α x m p : ℝ} (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hx : 0 < x) (t : ℝ≥0)
    {A : Ω → Measure (ℕ → ℕ)} (hA : ∀ᵐ w ∂μ, IsAreaMeasure α x (ξ w) (ζ w) m (A w))
    {s : Set Ω} (hs : MeasurableSet[enrichedFiltration α x ξ ζ t] s) :
    (∫⁻ w in s, genLimit α x (ξ w) (ζ w) m ∂μ) =
      (∫⁻ w in s, bornArea α x m (ξ w) (ζ w) t ∂μ) + ∫⁻ w in s, popSum α x (ξ w) (ζ w) m t ∂μ := by
  rw [enrichedFiltration_eq_comap_past] at hs
  obtain ⟨S, hS, rfl⟩ := hs
  let H := enrichedPast α x ξ ζ t
  let Z (w : Ω) := genLimit α x (ξ w) (ζ w) m
  let B (w : Ω) := bornArea α x m (ξ w) (ζ w) t
  let M (w : Ω) := popSum α x (ξ w) (ζ w) m t
  let P := (μ.withDensity Z).map H
  let Q := (μ.withDensity (fun w => B w + M w)).map H
  have hH : Measurable H := Measurable.of_eval fun s => (measurable_enrichedPop h α x).eval (a := s.val)
  have hP (S : Set (EnrichedHistory t)) (hS : MeasurableSet S) : P S = ∫⁻ w in H ⁻¹' S, Z w ∂μ := by
    rw [Measure.map_apply hH hS, withDensity_apply _ (hH hS)]
  have hQ (S : Set (EnrichedHistory t)) (hS : MeasurableSet S) : Q S =
      (∫⁻ w in H ⁻¹' S, B w ∂μ) + ∫⁻ w in H ⁻¹' S, M w ∂μ := by
    rw [Measure.map_apply hH hS, withDensity_apply _ (hH hS), lintegral_add_left (measurable_bornArea h α x m t)]
  have hp : P univ ≠ ⊤ := by
    rw [hP _ MeasurableSet.univ, preimage_univ, Measure.restrict_univ, lintegral_genLimit_lower h ha hm hx]
    exact ENNReal.ofReal_ne_top
  have he : P = Q := eq_measure_of_truncateHistory hp fun k S hS => by
    have hS' := measurable_truncateHistory t k hS
    rw [hP _ hS', hQ _ hS']
    exact setLIntegral_genLimit_eq_bornArea_add_popSum_truncated h ha hm hx t k hS hA
  exact (hP S hS).symm.trans (he ▸ hQ S hS)

/-- The lower-root terminal mass projects onto the living mass plus the conditional born area. -/
theorem condExp_genLimit_eq_condExp_bornArea_add_popSum (h : IsCellDriving c ξ ζ μ)
    {α x m p : ℝ} (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hx : 0 < x) (t : ℝ≥0)
    {A : Ω → Measure (ℕ → ℕ)} (hA : ∀ᵐ w ∂μ, IsAreaMeasure α x (ξ w) (ζ w) m (A w)) :
    μ[fun w => (genLimit α x (ξ w) (ζ w) m).toReal | enrichedFiltration α x ξ ζ t] =ᵐ[μ]
      fun w => μ[fun v => (bornArea α x m (ξ v) (ζ v) t).toReal | enrichedFiltration α x ξ ζ t] w +
        (popSum α x (ξ w) (ζ w) m t).toReal := by
  have := (h.isDriver []).isProbabilityMeasure
  have hq : c.IsRoot m := ⟨hm.1.le, hm.2.2.1⟩
  let Z (w : Ω) := genLimit α x (ξ w) (ζ w) m
  let B (w : Ω) := bornArea α x m (ξ w) (ζ w) t
  let M (w : Ω) := popSum α x (ξ w) (ζ w) m t
  have hC : enrichedFiltration α x ξ ζ t ≤ mΩ := enrichedFiltration_le h α x t
  have hZ : Measurable[mΩ, _] Z := measurable_genLimit h α x m
  have hB : Measurable[mΩ, _] B := measurable_bornArea h α x m t
  have hM : Measurable[enrichedFiltration α x ξ ζ t, _] M := (measurable_popSum_popFiltration α x m t).mono
    (popFiltration_le_enrichedAt le_rfl) le_rfl
  have hfinZ : (∫⁻ w, Z w ∂μ) ≠ ⊤ := (lintegral_genLimit_lower h ha hm hx).trans_ne ENNReal.ofReal_ne_top
  have hfinB : (∫⁻ w, B w ∂μ) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hfinZ
    apply lintegral_mono_ae
    filter_upwards [hA, ae_bornArea_eq_measure h hq ha.1 hx hA] with w hw he
    rw [show B w = _ from he t, show Z w = A w univ from (areaMeasure_univ_eq_genLimit hw).symm]
    exact measure_mono (subset_univ _)
  have hfinM : (∫⁻ w, M w ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_popSum_le h hq ha.1 hx t)
  have hiZ := integrable_toReal_of_lintegral_ne_top hZ.aemeasurable hfinZ
  have hiB := integrable_toReal_of_lintegral_ne_top hB.aemeasurable hfinB
  have hM' := hM.mono hC le_rfl
  have hiM := integrable_toReal_of_lintegral_ne_top hM'.aemeasurable hfinM
  let V := μ[fun w => (B w).toReal | enrichedFiltration α x ξ ζ t]
  have hiV : Integrable V μ := integrable_condExp
  have hmV : StronglyMeasurable[enrichedFiltration α x ξ ζ t] V := stronglyMeasurable_condExp
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hC hiZ
    (fun s _ _ => (hiV.add hiM).integrableOn) ?_
    (hmV.add hM.ennreal_toReal.stronglyMeasurable).aestronglyMeasurable
  intro s hs _
  rw [integral_add hiV.restrict hiM.restrict, setIntegral_condExp hC hiB hs,
    integral_toReal hB.aemeasurable (ae_restrict_of_ae (ae_lt_top hB hfinB)),
    integral_toReal hM'.aemeasurable (ae_restrict_of_ae (ae_lt_top hM' hfinM)),
    integral_toReal hZ.aemeasurable (ae_restrict_of_ae (ae_lt_top hZ hfinZ))]
  have he := setLIntegral_genLimit_eq_bornArea_add_popSum h ha hm hx t hA hs
  change (∫⁻ w in s, Z w ∂μ) = (∫⁻ w in s, B w ∂μ) + ∫⁻ w in s, M w ∂μ at he
  rw [he, ENNReal.toReal_add (ne_top_of_le_ne_top hfinB (setLIntegral_le_lintegral _ _))
    (ne_top_of_le_ne_top hfinM (setLIntegral_le_lintegral _ _))]

/-- The full conditional expectation identity in Theorem 3.7 (`T3`) for nonnegative index. -/
theorem condExp_genLimit_eq_area_add_popSum_of_nonneg (h : IsCellDriving c ξ ζ μ)
    {α x m p : ℝ} (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hx : 0 < x) (hα : 0 ≤ α)
    {A : Ω → Measure (ℕ → ℕ)} (hA : ∀ᵐ w ∂μ, IsAreaMeasure α x (ξ w) (ζ w) m (A w)) (t : ℝ≥0) :
    μ[fun w => (genLimit α x (ξ w) (ζ w) m).toReal | enrichedFiltration α x ξ ζ t] =ᵐ[μ]
      fun w => (A w {l | leafBirthTime α x (ξ w) (ζ w) l ≤ t}).toReal +
        (popSum α x (ξ w) (ζ w) m t).toReal := by
  have he := ae_bornArea_eq_zero_of_nonneg h ha hm hx hα hA t
  have he' : (fun w => (bornArea α x m (ξ w) (ζ w) t).toReal) =ᵐ[μ] (0 : Ω → ℝ) :=
    he.mono fun w hw => by simp [hw]
  have hz : μ[fun w => (bornArea α x m (ξ w) (ζ w) t).toReal | enrichedFiltration α x ξ ζ t] =ᵐ[μ]
      (0 : Ω → ℝ) := (condExp_congr_ae he').trans (by rw [condExp_zero])
  have hArea := ae_bornArea_eq_measure h ⟨hm.1.le, hm.2.2.1⟩ ha.1 hx hA
  filter_upwards [condExp_genLimit_eq_condExp_bornArea_add_popSum h ha hm hx t hA, hz, he, hArea] with w h₁ h₂ h₃ h₄
  rw [h₁, h₂, ← h₄ t, h₃, ENNReal.toReal_zero]
  rfl

end GrowthFragmentationMartingales.N26
