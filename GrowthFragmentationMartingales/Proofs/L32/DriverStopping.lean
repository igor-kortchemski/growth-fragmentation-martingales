/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.DriverGrid
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)
open PlanarMapsGrowthFragmentations.TailAtomless (futurePath)

namespace GrowthFragmentationMartingales.N6

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Path} {ζ τ : Ω → ℝ≥0∞}

private def project (I : Finset ℝ≥0) (p : Path × ℝ≥0∞) : (I → ℝ) × ℝ≥0∞ :=
  (fun t => p.1 t, p.2)

private theorem measurable_project (I : Finset ℝ≥0) : Measurable (project I) := by
  unfold project
  exact (measurable_pi_iff.mpr fun t : I =>
    (measurable_pi_apply (t : ℝ≥0)).comp (measurable_fst : Measurable (Prod.fst : Path × ℝ≥0∞ → Path))).prodMk
      measurable_snd

private theorem eq_of_project_eq {P Q : Measure (Path × ℝ≥0∞)} [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (h : ∀ I, P.map (project I) = Q.map (project I)) : P = Q := by
  apply Measure.ext_prod
  intro U V hU hV
  let R (M : Measure (Path × ℝ≥0∞)) :=
    (M.restrict (Prod.snd ⁻¹' V)).map Prod.fst
  have hr {M : Measure (Path × ℝ≥0∞)} {W : Set Path} (hW : MeasurableSet W) :
      R M W = M (W ×ˢ V) := by
    rw [Measure.map_apply measurable_fst hW,
      Measure.restrict_apply (measurable_fst hW)]
    rfl
  suffices hh : R P = R Q by rw [← hr hU, ← hr hU, hh]
  refine ext_of_generate_finite (measurableCylinders (fun _ : ℝ≥0 => ℝ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ ?_
  · intro W hW
    obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders _).mp hW
    change R P (I.restrict ⁻¹' S) = R Q (I.restrict ⁻¹' S)
    rw [hr ((Finset.measurable_restrict I) hS), hr ((Finset.measurable_restrict I) hS)]
    have he := congrArg (fun M : Measure ((I → ℝ) × ℝ≥0∞) => M (S ×ˢ V)) (h I)
    rw [Measure.map_apply (measurable_project I) (hS.prod hV),
      Measure.map_apply (measurable_project I) (hS.prod hV)] at he
    exact he
  · rw [hr MeasurableSet.univ, hr MeasurableSet.univ]
    have he := congrArg (fun M : Measure (((∅ : Finset ℝ≥0) → ℝ) × ℝ≥0∞) =>
      M (univ ×ˢ V)) (h ∅)
    rw [Measure.map_apply (measurable_project _) (MeasurableSet.univ.prod hV),
      Measure.map_apply (measurable_project _) (MeasurableSet.univ.prod hV)] at he
    exact he

private theorem measurable_restart (hξ : IsDriver c ξ ζ μ) {r : Ω → ℝ≥0}
    (hr : Measurable r) :
    Measurable (fun w => (futurePath (ξ w) (r w), ζ w - (r w : ℝ≥0∞))) := by
  have he (s : ℝ≥0) : Measurable fun w => ξ w (r w + s) :=
    DLoc.measurable_eval₂.comp ((N4.measurable_driverPath hξ).prodMk (hr.add_const s))
  have he₀ : Measurable fun w => ξ w (r w) :=
    DLoc.measurable_eval₂.comp ((N4.measurable_driverPath hξ).prodMk hr)
  exact (measurable_pi_iff.mpr fun s => (he s).sub he₀).prodMk
    (hξ.measurable_lifetime.sub (measurable_coe_nnreal_ennreal.comp hr))

private theorem tendsto_restart_project (hξ : IsDriver c ξ ζ μ) (I : Finset ℝ≥0)
    (w : Ω) (r : ℝ≥0∞) :
    Tendsto (fun n => project I (futurePath (ξ w) (roundCut n r), ζ w - (roundCut n r : ℝ≥0∞)))
      atTop (𝓝 (project I (futurePath (ξ w) r.toNNReal, ζ w - (r.toNNReal : ℝ≥0∞)))) := by
  have ht := tendsto_roundCut r
  have hright (s : ℝ≥0) : Tendsto (fun n => ξ w (roundCut n r + s)) atTop
      (𝓝 (ξ w (r.toNNReal + s))) := by
    apply (continuousWithinAt_Ioi_iff_Ici.mp ((hξ.cadlag w).isRightContinuous _)).tendsto.comp
    exact tendsto_nhdsWithin_iff.mpr
      ⟨ht.add_const s, Eventually.of_forall fun n => add_le_add_left (toNNReal_le_roundCut n r) s⟩
  apply Tendsto.prodMk_nhds
  · apply tendsto_pi_nhds.mpr
    intro s
    exact (hright s).sub (by simpa only [add_zero] using hright 0)
  · have hc := (ENNReal.continuousOn_sub_left (ζ w)).continuousWithinAt
        (show (r.toNNReal : ℝ≥0∞) ∈ {x | x ≠ ⊤} from ENNReal.coe_ne_top)
    apply hc.tendsto.comp
    exact tendsto_nhdsWithin_iff.mpr
      ⟨ENNReal.continuous_coe.continuousAt.tendsto.comp ht,
        Eventually.of_forall fun _ => ENNReal.coe_ne_top⟩

/-- Strong Markov restart on the stopped event where the cut is finite and precedes
killing. The map is on centered paths and residual lifetimes. -/
theorem map_driverRestart_stopped (hξ : IsDriver c ξ ζ μ) (hτ : Measurable τ)
    {A : Set Ω} (hAm : MeasurableSet A) (hA : BeforeCut ξ τ A) :
    let E := A ∩ {w | τ w < ζ w}
    (μ.restrict E).map
        (fun w => (futurePath (ξ w) (τ w).toNNReal, ζ w - ((τ w).toNNReal : ℝ≥0∞))) =
      μ E • μ.map (fun w => (ξ w, ζ w)) := by
  let := hξ.isProbabilityMeasure
  let E := A ∩ {w | τ w < ζ w}
  let En (n : ℕ) := A ∩ {w | τ w ≠ ⊤ ∧ (roundCut n (τ w) : ℝ≥0∞) < ζ w}
  let H (w : Ω) := (futurePath (ξ w) (τ w).toNNReal, ζ w - ((τ w).toNNReal : ℝ≥0∞))
  let Hn (n : ℕ) (w : Ω) :=
    (futurePath (ξ w) (roundCut n (τ w)), ζ w - (roundCut n (τ w) : ℝ≥0∞))
  let L := μ.map (fun w => (ξ w, ζ w))
  change (μ.restrict E).map H = μ E • L
  have hEn (n : ℕ) : MeasurableSet (En n) :=
    hAm.inter (((measurableSet_singleton ⊤).preimage hτ).compl.inter
      (measurableSet_lt
        (measurable_coe_nnreal_ennreal.comp ((measurable_roundCut n).comp hτ))
        hξ.measurable_lifetime))
  have hE : MeasurableSet E := hAm.inter (measurableSet_lt hτ hξ.measurable_lifetime)
  have hevent (w : Ω) : ∀ᶠ n in atTop, w ∈ En n ↔ w ∈ E := by
    by_cases hw : w ∈ E
    · have hfin : τ w ≠ ⊤ := ne_top_of_lt hw.2
      have ht := ENNReal.continuous_coe.continuousAt.tendsto.comp (tendsto_roundCut (τ w))
      rw [ENNReal.coe_toNNReal hfin] at ht
      filter_upwards [ht.eventually (gt_mem_nhds hw.2)] with n hn
      exact iff_of_true ⟨hw.1, hfin, hn⟩ hw
    · refine Eventually.of_forall fun n => iff_of_false (fun hn => hw ?_) hw
      refine ⟨hn.1, ?_⟩
      have hh := ENNReal.coe_le_coe.mpr (toNNReal_le_roundCut n (τ w))
      rw [ENNReal.coe_toNNReal hn.2.1] at hh
      exact hh.trans_lt hn.2.2
  have hHm : Measurable H := measurable_restart hξ (ENNReal.measurable_toNNReal.comp hτ)
  have hHnm (n : ℕ) : Measurable (Hn n) := measurable_restart hξ ((measurable_roundCut n).comp hτ)
  have hL : IsProbabilityMeasure L :=
    (Measure.isProbabilityMeasure_map_iff
      ((measurable_pi_iff.mpr hξ.measurable).prodMk hξ.measurable_lifetime).aemeasurable).2 inferInstance
  have : IsFiniteMeasure (μ E • L) := L.smul_finite (measure_ne_top μ E)
  apply eq_of_project_eq
  intro I
  rw [Measure.map_map (measurable_project I) hHm,
    Measure.map_smul _ (measurable_project I).aemeasurable]
  have : IsFiniteMeasure (μ E • L.map (project I)) :=
    (L.map (project I)).smul_finite (measure_ne_top μ E)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  have hF : Measurable (fun p => F p) := F.continuous.measurable
  let C := ∫ p, F p ∂(L.map (project I))
  let f (w : Ω) := F (project I (H w)) - C
  let fn (n : ℕ) (w : Ω) := F (project I (Hn n w)) - C
  have hfm : Measurable f :=
    (hF.comp ((measurable_project I).comp hHm)).sub_const C
  have hfnm (n : ℕ) : Measurable (fn n) :=
    (hF.comp ((measurable_project I).comp (hHnm n))).sub_const C
  have hbound (p : (I → ℝ) × ℝ≥0∞) : ‖F p - C‖ ≤ ‖F‖ + ‖C‖ :=
    (norm_sub_le _ _).trans (add_le_add_left (F.norm_coe_le_norm _) _)
  have hint (n : ℕ) : ∫ w, (En n).indicator (fn n) w ∂μ = 0 := by
    rw [integral_indicator (hEn n)]
    have hh := congrArg (fun M : Measure (Path × ℝ≥0∞) =>
      ∫ p, F (project I p) ∂M) (map_driverRestart_roundCut hξ hA n)
    change (∫ p, F (project I p) ∂((μ.restrict (En n)).map (Hn n))) =
      ∫ p, F (project I p) ∂(μ (En n) • L) at hh
    rw [integral_map (f := fun p => F (project I p)) (hHnm n).aemeasurable
      (hF.comp (measurable_project I)).aestronglyMeasurable,
      integral_smul_measure, smul_eq_mul,
      ← integral_map (measurable_project I).aemeasurable hF.aestronglyMeasurable] at hh
    have hg : Integrable (fun w => F (project I (Hn n w))) (μ.restrict (En n)) :=
      Integrable.of_bound (hF.comp ((measurable_project I).comp
        (hHnm n))).aestronglyMeasurable ‖F‖ (ae_of_all _ fun _ => F.norm_coe_le_norm _)
    change (∫ w in En n, F (project I (Hn n w)) - C ∂μ) = 0
    rw [integral_sub hg (integrable_const C), hh, setIntegral_const, measureReal_def]
    simp only [C, smul_eq_mul, sub_self]
  have hlim : Tendsto (fun n => ∫ w, (En n).indicator (fn n) w ∂μ) atTop
      (𝓝 (∫ w, E.indicator f w ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖F‖ + ‖C‖)
    · exact fun n => ((hfnm n).indicator (hEn n)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      refine ae_of_all _ fun w => ?_
      by_cases hw : w ∈ En n
      · rw [indicator_of_mem hw]
        exact hbound _
      · rw [indicator_of_notMem hw, norm_zero]
        positivity
    · refine ae_of_all _ fun w => ?_
      by_cases hw : w ∈ E
      · rw [indicator_of_mem hw]
        refine ((F.continuous.continuousAt.tendsto.comp
          (tendsto_restart_project hξ I w (τ w))).sub_const C).congr' ?_
        filter_upwards [hevent w] with n hn
        rw [indicator_of_mem (hn.mpr hw)]
        rfl
      · rw [indicator_of_notMem hw]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hevent w] with n hn
        rw [indicator_of_notMem (mt hn.mp hw)]
  simp only [hint] at hlim
  have hz : (∫ w, E.indicator f w ∂μ) = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
  have hg : Integrable (fun w => F (project I (H w))) (μ.restrict E) :=
    Integrable.of_bound (hF.comp ((measurable_project I).comp
      hHm)).aestronglyMeasurable ‖F‖ (ae_of_all _ fun _ => F.norm_coe_le_norm _)
  rw [integral_indicator hE] at hz
  change (∫ w in E, F (project I (H w)) - C ∂μ) = 0 at hz
  rw [integral_sub hg (integrable_const C), setIntegral_const, measureReal_def, sub_eq_zero] at hz
  rw [integral_map ((measurable_project I).comp hHm).aemeasurable hF.aestronglyMeasurable,
    integral_smul_measure, smul_eq_mul]
  simpa only [smul_eq_mul, Function.comp_apply, C] using hz

end GrowthFragmentationMartingales.N6
