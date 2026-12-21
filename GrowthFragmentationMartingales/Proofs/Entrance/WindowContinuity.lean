/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.WindowOscillation
public import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N17

@[expose] noncomputable def windowRadius (n : ℕ) : ℝ≥0 := 1 / (n + 1 : ℝ≥0)

theorem windowRadius_tendsto : Tendsto windowRadius atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Continuity of a càdlàg path at a time can be checked using a sequence
of measurable oscillation tests. -/
theorem continuousAt_iff_windowOscillation {f : Path} (hf : IsCadlag f) (t : ℝ≥0) :
    ContinuousAt f t ↔ Tendsto (fun n =>
      windowOscillation f (t - windowRadius n) (t + windowRadius n)) atTop (𝓝 0) := by
  refine ⟨fun h => (tendsto_windowOscillation_at_continuous hf h).comp windowRadius_tendsto, ?_⟩
  intro h
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := (h.eventually (Iio_mem_nhds (lt_min zero_lt_one hε))).exists
  have hpos : 0 < windowRadius n := by unfold windowRadius; positivity
  refine ⟨windowRadius n, hpos, fun s hs => ?_⟩
  have hi : s ∈ Icc (t - windowRadius n) (t + windowRadius n) := by
    rw [NNReal.dist_eq, abs_lt] at hs
    refine ⟨tsub_le_iff_right.mpr ?_, ?_⟩
    · apply NNReal.coe_le_coe.mp
      rw [NNReal.coe_add]
      linarith [hs.1]
    · apply NNReal.coe_le_coe.mp
      rw [NNReal.coe_add]
      linarith [hs.2]
  have ht : t ∈ Icc (t - windowRadius n) (t + windowRadius n) :=
    ⟨tsub_le_self, le_add_of_nonneg_right zero_le⟩
  have he := (min_abs_sub_le_windowOscillation hf hi ht).trans_lt hn
  rw [Real.dist_eq]
  have hh : |f s - f t| < 1 := by
    by_contra! h
    rw [min_eq_left h] at he
    exact he.not_ge (min_le_left _ _)
  rw [min_eq_right hh.le] at he
  exact he.trans_le (min_le_right _ _)

private theorem measurable_absoluteBackwardWindow_sample {c : Characteristics} {Ω : Type}
    [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) (β : ℝ) (n : ℕ) (t : ℝ≥0) :
    Measurable (fun w : EquilibriumAssemblySample Ω =>
      absoluteBackwardWindow β hy.cadlag w.1 (N4.driverPath hy w.2.1.1) w.2.2 n t) := by
  let A := EquilibriumAssemblySample Ω
  have hw (i : ℕ) : Measurable (fun w : A => w.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hr : Measurable (fun w : A => w.2.2) := measurable_snd.comp measurable_snd
  have hx (i : ℕ) : Measurable (fun w : A => backwardInitialMass y w.1 w.2.2 i) :=
    (hr.neg.sub (Finset.measurable_fun_sum _ fun j _ =>
      (measurable_cycleHeight hy).comp (hw j))).exp
  have hY (i : ℕ) : Measurable (fun w : A => N4.driverPath hy (w.1 i).1) :=
    (N4.measurable_driverPath hy).comp (measurable_fst.comp (hw i))
  have ha (i : ℕ) : Measurable (fun w : A => (w.1 i).2) := measurable_snd.comp (hw i)
  have hcut : Measurable (fun w : A => backwardWindowCut β hy.cadlag w.1 w.2.2 n) :=
    measurable_pastClockCut (measurable_physicalCycleDuration hx hY ha (-β)) n
  have hmarks : Measurable (fun w : A => backwardWindowMarks y w.1 n) :=
    (measurePreserving_backwardWindowMarks hy n).measurable.comp measurable_fst
  have hf : Measurable (fun w : A => N4.driverPath hy w.2.1.1) :=
    (N4.measurable_driverPath hy).comp (measurable_fst.comp (measurable_fst.comp measurable_snd))
  exact (measurable_agedFiniteWindow_eval β n).comp (hmarks.prodMk
    (hf.prodMk (hr.prodMk (measurable_const.sub hcut))))

/-- Under equilibrium sampling, every absolute finite tail is almost surely
continuous at a fixed positive time. -/
theorem ae_continuousAt_absoluteBackwardWindow_equilibrium {c c' : Characteristics} {ωp β : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) (hβ : 0 < β) (n : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ w ∂equilibriumAssemblyLaw μ y,
      ContinuousAt (absoluteBackwardWindow β hy.cadlag w.1
        (N4.driverPath hy w.2.1.1) w.2.2 n) t := by
  let _ := hy.isProbabilityMeasure
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let _ : IsProbabilityMeasure (equilibriumCycleLaw μ y) :=
    (equilibriumCycleLaw_isProbability hc hs hy hlat).1
  let ρ := μ.prod (expMeasure 1)
  let P := Measure.infinitePi (fun _ : ℕ => ρ)
  let Y (w : EquilibriumAssemblySample Ω) :=
    absoluteBackwardWindow β hy.cadlag w.1 (N4.driverPath hy w.2.1.1) w.2.2 n
  let G (w : EquilibriumAssemblySample Ω) : Prop :=
    Tendsto (fun j => windowOscillation (Y w) (t - windowRadius j) (t + windowRadius j)) atTop (𝓝 0)
  have hm : MeasurableSet {w | G w} :=
    measurableSet_tendsto (𝓝 (0 : ℝ)) fun j =>
      measurable_windowOscillation (measurable_absoluteBackwardWindow_sample hy β n)
        (t - windowRadius j) (t + windowRadius j)
  have hd := (shifted_driver_tendsto_atTop hc hs hy).mono fun _ h => h.2
  have hρ : ∀ᵐ p ∂ρ, Tendsto (y p.1) atTop atTop := Measure.quasiMeasurePreserving_fst.ae hd
  have hE : ∀ᵐ p ∂equilibriumCycleLaw μ y, Tendsto (y p.1.1) atTop atTop := by
    apply Measure.ae_smul_measure
    apply ae_restrict_of_ae
    exact (Measure.quasiMeasurePreserving_fst (μ := ρ) (ν := volume)).ae hρ
  have hG : ∀ᵐ w ∂equilibriumAssemblyLaw μ y, G w := by
    change ∀ᵐ w ∂P.prod (equilibriumCycleLaw μ y), G w
    rw [Measure.ae_prod_iff_ae_ae hm]
    apply ae_of_all
    intro w
    apply Measure.ae_smul_measure
    apply ae_restrict_of_ae
    apply (Measure.ae_prod_iff_ae_ae (p := fun p : (Ω × ℝ) × ℝ => G (w, p))
      (measurable_prodMk_left hm)).2
    filter_upwards [hρ] with p hp
    have hf := lampertiTotal_eq_top_of_tendsto hβ.le hp
    filter_upwards [ae_continuousAt_absoluteBackwardWindow hβ hy.cadlag w
      (N4.driverPath hy p.1) hf n ht] with r hr
    have hc : IsCadlag (Y (w, (p, r))) :=
      PlanarMapsGrowthFragmentations.isCadlag_comp_monotone
        (isCadlag_canonicalFiniteWindow n _ _ hf _)
        (continuous_id.sub continuous_const) (fun _ _ h => tsub_le_tsub_right h _)
    exact (continuousAt_iff_windowOscillation hc t).1 hr
  filter_upwards [hG, (Measure.quasiMeasurePreserving_snd (μ := P)).ae hE] with w hw hdw
  have hf := lampertiTotal_eq_top_of_tendsto hβ.le hdw
  have hc : IsCadlag (Y w) :=
    PlanarMapsGrowthFragmentations.isCadlag_comp_monotone
      (isCadlag_canonicalFiniteWindow n _ _ hf _)
      (continuous_id.sub continuous_const) (fun _ _ h => tsub_le_tsub_right h _)
  exact (continuousAt_iff_windowOscillation hc t).2 hw


/-- The equilibrium backward clock is summable on its assembly probability space. -/
theorem ae_equilibrium_summableClock {c c' : Characteristics} {ωp β : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) (hβ : 0 < β) :
    ∀ᵐ w ∂equilibriumAssemblyLaw μ y,
      (∑' n, (physicalCycleDuration (-β) (backwardInitialMass y w.1 w.2.2)
        (fun i => N4.driverPath hy (w.1 i).1) (fun i => (w.1 i).2) n : ℝ≥0∞)) < ⊤ := by
  let _ := hy.isProbabilityMeasure
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let P := Measure.infinitePi (fun _ : ℕ => μ.prod (expMeasure 1))
  let E := equilibriumCycleLaw μ y
  let _ : IsProbabilityMeasure E := (equilibriumCycleLaw_isProbability hc hs hy hlat).1
  change ∀ᵐ w ∂P.prod E, _
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := E)).ae
    (ae_backwardCycleClock_sum_lt_top hc hs hy hlat hβ)] with w hw
  simp_rw [physicalCycleDuration_backward_eq hy, ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw

theorem cycleTupleHeight_backwardWindowMarks {Ω : Type*} (y : Ω → Path) (w : ℕ → Ω × ℝ)
    (n : ℕ) :
    cycleTupleHeight markTerminalValue n (backwardWindowMarks y w n) =
      ∑ i ∈ Finset.range n, cycleHeight y (w i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change markTerminalValue (passageMark (w n).2 (y (w n).1)) +
        cycleTupleHeight markTerminalValue n (backwardWindowMarks y w n) = _
      rw [ih, Finset.sum_range_succ, markTerminalValue_passageMark, add_comm]
      rfl

/-- The finite window in absolute time equals the tail used to realize the
candidate, on the whole interval at and after its first cut. -/
theorem absoluteBackwardWindow_eq_cycleTails {c : Characteristics} {β : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) (w : EquilibriumAssemblySample Ω) (n : ℕ)
    (hs : (∑' i, (physicalCycleDuration (-β) (backwardInitialMass y w.1 w.2.2)
      (fun j => N4.driverPath hy (w.1 j).1) (fun j => (w.1 j).2) i : ℝ≥0∞)) < ⊤)
    {t : ℝ≥0} (ht : backwardWindowCut β hy.cadlag w.1 w.2.2 n ≤ t) :
    let x := backwardInitialMass y w.1 w.2.2
    let Y (i : ℕ) := N4.driverPath hy (w.1 i).1
    let a (i : ℕ) := (w.1 i).2
    let τ := pastClockCut (physicalCycleDuration (-β) x Y a)
    let S := physicalCycleSegments (-β) x Y a (Real.exp (-w.2.2)) (N4.driverPath hy w.2.1.1)
    absoluteBackwardWindow β hy.cadlag w.1 (N4.driverPath hy w.2.1.1) w.2.2 n t =
      cycleTails τ S n t := by
  dsimp only
  unfold absoluteBackwardWindow agedFiniteWindow
  let τ (i : ℕ) := backwardWindowCut β hy.cadlag w.1 w.2.2 i
  have he := finiteWindow_backwardTruncation (canonicalWindowEvaluations (-β)) hy.cadlag
    w.1 w.2.2 (N4.driverPath hy w.2.1.1) hs n (t - τ n)
  dsimp only at he
  rw [show pastClockCut (physicalCycleDuration (-β) (backwardInitialMass y w.1 w.2.2)
    (fun i => (⟨y (w.1 i).1, hy.cadlag (w.1 i).1⟩ : DLoc)) (fun i => (w.1 i).2)) n = τ n from rfl,
    add_tsub_cancel_of_le ht] at he
  change finiteWindow (canonicalWindowEvaluations (-β)) n
    (backwardWindowMarks y w.1 n, (N4.driverPath hy w.2.1.1,
      (⟨Real.exp (-w.2.2 - cycleTupleHeight markTerminalValue n (backwardWindowMarks y w.1 n)),
        Real.exp_pos _⟩, t - τ n))) = _
  rw [cycleTupleHeight_backwardWindowMarks]
  exact he

/-- Any realization from the equilibrium tail construction has no fixed
jump at a positive physical observation time. -/
theorem ae_continuousAt_equilibrium_concatenation {c c' : Characteristics} {ωp β : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) (hβ : 0 < β)
    {B : Set (EquilibriumAssemblySample Ω)} (hB : MeasurableSet B) {Z : B → Path}
    (hZ : ∀ (w : B) n t,
      let x := backwardInitialMass y w.1.1 w.1.2.2
      let Y (i : ℕ) := N4.driverPath hy (w.1.1 i).1
      let a (i : ℕ) := (w.1.1 i).2
      let τ := pastClockCut (physicalCycleDuration (-β) x Y a)
      let S := physicalCycleSegments (-β) x Y a (Real.exp (-w.1.2.2))
        (N4.driverPath hy w.1.2.1.1)
      τ n < t → Z w t = cycleTails τ S n t)
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ w ∂(equilibriumAssemblyLaw μ y).comap (Subtype.val : B → _), ContinuousAt (Z w) t := by
  have hsum := (ae_restrict_iff_subtype hB).1
    (ae_restrict_of_ae (ae_equilibrium_summableClock hc hs hy hlat hβ))
  have hcont (n : ℕ) := (ae_restrict_iff_subtype hB).1 (ae_restrict_of_ae
    (ae_continuousAt_absoluteBackwardWindow_equilibrium hc hs hy hlat hβ n ht))
  filter_upwards [hsum, ae_all_iff.mpr hcont] with w hw hc
  let τ (n : ℕ) := backwardWindowCut β hy.cadlag w.1.1 w.1.2.2 n
  have hτ : Tendsto τ atTop (𝓝 0) := pastClockCut_tendsto hw
  obtain ⟨n, hn⟩ := (hτ.eventually (Iio_mem_nhds ht)).exists
  have he : absoluteBackwardWindow β hy.cadlag w.1.1 (N4.driverPath hy w.1.2.1.1)
      w.1.2.2 n =ᶠ[𝓝 t] Z w := by
    filter_upwards [Ioi_mem_nhds (show τ n < t from hn)] with s h
    exact (absoluteBackwardWindow_eq_cycleTails hy w.1 n hw h.le).trans (hZ w n s h).symm
  exact (hc n).congr he

end GrowthFragmentationMartingales.N17
