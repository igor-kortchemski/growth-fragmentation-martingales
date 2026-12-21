/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.WindowContinuity

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N17

/-- Enlarging the set of observed values can only increase the truncated
span. This also applies when two time intervals lie on different clocks. -/
theorem windowOscillation_le_of_image_subset {f g : Path}
    (hf : IsCadlag f) (hg : IsCadlag g) {a b c d : ℝ≥0} (hab : a ≤ b) (hcd : c ≤ d)
    (h : f '' Icc a b ⊆ g '' Icc c d) :
    windowOscillation f a b ≤ windowOscillation g c d := by
  have hn {f : Path} (hf : IsCadlag f) : IsCadlag (fun t => -f t) := by
    have he : (fun t => -f t) = (fun _ => (0 : ℝ)) - f := funext fun _ => (zero_sub _).symm
    rw [he]
    exact IsCadlag.const.sub hf
  have hu : intervalUpper f a b ≤ intervalUpper g c d := by
    unfold intervalUpper
    exact csSup_le_csSup (isBounded_image_of_isCadlag_of_isCompact hg isCompact_Icc).bddAbove
      ⟨f a, mem_image_of_mem f (show a ∈ Icc a b from ⟨le_rfl, hab⟩)⟩ h
  have hl : intervalUpper (fun t => -f t) a b ≤ intervalUpper (fun t => -g t) c d := by
    have hi : (fun t => -f t) '' Icc a b ⊆ (fun t => -g t) '' Icc c d := by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨t, ht, he⟩ := h (mem_image_of_mem f hs)
      exact ⟨t, ht, congrArg Neg.neg he⟩
    unfold intervalUpper
    exact csSup_le_csSup (isBounded_image_of_isCadlag_of_isCompact (hn hg) isCompact_Icc).bddAbove
      ⟨-f a, mem_image_of_mem (fun t => -f t) (show a ∈ Icc a b from ⟨le_rfl, hab⟩)⟩ hi
  unfold windowOscillation
  rw [observableUpper_eq_intervalUpper hf hab, observableUpper_eq_intervalUpper (hn hf) hab,
    observableUpper_eq_intervalUpper hg hcd, observableUpper_eq_intervalUpper (hn hg) hcd]
  exact min_le_min le_rfl (max_le_max le_rfl (add_le_add hu hl))

/-- Once a retained cut is at most `δ` units of physical time after zero,
its time error at `t` is bounded by the local oscillation of the same
retained window over `[t - δ, t]`. -/
theorem min_abs_sub_original_agedFiniteWindow_le {β : ℝ} (b : ℝ) (j n : ℕ)
    (p : DriverStreamState) (h₀ : p.1.1 0 = 0) {δ t : ℝ≥0} (hδ : δ ≤ t)
    (hcut : N5.eventTime (-β) (Real.exp (-b)) p.1.1 (driverCycleCut p.1 p.2 j) ≤ δ)
    (hf : lampertiTotal (-β) (driverStreamResidual (j + n) p).1.1 ⊤ = ⊤) :
    let v := splitDriverStreamPrefix n (driverStreamResidual j p)
    let W := agedFiniteWindow β n v.1 v.2.1 (b - driverStreamHeight (j + n) p)
    min 1 |cellProcess (-β) (Real.exp (-b)) p.1.1 ⊤ t - W t| ≤
      windowOscillation W (t - δ) t := by
  dsimp only
  let v := splitDriverStreamPrefix n (driverStreamResidual j p)
  let W := agedFiniteWindow β n v.1 v.2.1 (b - driverStreamHeight (j + n) p)
  let τ := N5.eventTime (-β) (Real.exp (-b)) p.1.1 (driverCycleCut p.1 p.2 j)
  have hv : lampertiTotal (-β) v.2.1.1 ⊤ = ⊤ := by
    change lampertiTotal (-β) (driverStreamResidual n (driverStreamResidual j p)).1.1 ⊤ = ⊤
    rw [← driverStreamResidual_add]
    exact hf
  have hc : IsCadlag W := isCadlag_canonicalFiniteWindow n v.1 v.2.1 hv _
  have he := agedFiniteWindow_eq_postCut β b j n p h₀ (t - τ)
  change W (t - τ) = cellProcess (-β) (Real.exp (-b)) p.1.1 ⊤ (τ + (t - τ)) at he
  rw [add_tsub_cancel_of_le (hcut.trans hδ)] at he
  change min 1 |cellProcess (-β) (Real.exp (-b)) p.1.1 ⊤ t - W t| ≤ _
  rw [← he]
  exact min_abs_sub_le_windowOscillation hc
    ⟨tsub_le_tsub_left hcut t, tsub_le_self⟩ ⟨tsub_le_self, le_rfl⟩


/-- The equilibrium truncations' oscillations on a positive observation
interval are eventually bounded in expectation by the full candidate's
oscillation on a slightly enlarged interval, up to a vanishing error. -/
theorem eventually_integral_equilibriumWindow_oscillation_le {c c' : Characteristics} {ωp β : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) (hβ : 0 < β)
    {B : Set (EquilibriumAssemblySample Ω)} (hB : MeasurableSet B)
    (hB₁ : equilibriumAssemblyLaw μ y B = 1) {Z : B → Path}
    (hmZ : ∀ t, Measurable fun w => Z w t) (hcad : ∀ w, IsCadlag (Z w))
    (hZ : ∀ (w : B) n t,
      let x := backwardInitialMass y w.1.1 w.1.2.2
      let Y (i : ℕ) := N4.driverPath hy (w.1.1 i).1
      let a (i : ℕ) := (w.1.1 i).2
      let τ := pastClockCut (physicalCycleDuration (-β) x Y a)
      let S := physicalCycleSegments (-β) x Y a (Real.exp (-w.1.2.2))
        (N4.driverPath hy w.1.2.1.1)
      τ n < t → Z w t = cycleTails τ S n t)
    {a b η : ℝ≥0} (ha : 0 < a) (hab : a ≤ b) (hη : 0 < η) {ε : ℝ} (hε : 0 < ε) :
    let _ := hy.isProbabilityMeasure
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let A := equilibriumAssemblyLaw μ y
    let W (n : ℕ) (w : EquilibriumAssemblySample Ω) :=
      agedFiniteWindow β n (backwardWindowMarks y w.1 n) (N4.driverPath hy w.2.1.1) w.2.2
    ∀ᶠ n in atTop, (∫ w, windowOscillation (W n w) a b ∂A) ≤
      (∫ w, windowOscillation (Z w) a (b + η) ∂A.comap (Subtype.val : B → _)) + ε := by
  dsimp only
  let _ := hy.isProbabilityMeasure
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let A := equilibriumAssemblyLaw μ y
  let ρ := A.comap (Subtype.val : B → EquilibriumAssemblySample Ω)
  let W (n : ℕ) (w : EquilibriumAssemblySample Ω) :=
    agedFiniteWindow β n (backwardWindowMarks y w.1 n) (N4.driverPath hy w.2.1.1) w.2.2
  let K (w : B) := windowOscillation (Z w) a (b + η)
  let E (n : ℕ) (w : B) := max 0 (windowOscillation (W n w.1) a b - K w)
  let _ : IsProbabilityMeasure (equilibriumCycleLaw μ y) :=
    (equilibriumCycleLaw_isProbability hc hs hy hlat).1
  let _ : IsProbabilityMeasure A := inferInstanceAs (IsProbabilityMeasure
    ((Measure.infinitePi (fun _ : ℕ => μ.prod (expMeasure 1))).prod (equilibriumCycleLaw μ y)))
  have hmap : ρ.map (Subtype.val : B → EquilibriumAssemblySample Ω) = A := by
    rw [map_comap_subtype_coe hB]
    exact Measure.restrict_eq_self_of_ae_mem (prob_compl_eq_zero_iff hB |>.2 hB₁)
  let _ : IsProbabilityMeasure ρ := by
    constructor
    calc
      ρ univ = (ρ.map (Subtype.val : B → EquilibriumAssemblySample Ω)) univ := by
        rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ]
      _ = 1 := hmap ▸ measure_univ
  have hmW (n : ℕ) (t : ℝ≥0) : Measurable fun w => W n w t :=
    (measurable_agedFiniteWindow β n t).comp
      (((measurePreserving_backwardWindowMarks hy n).measurable.comp measurable_fst).prodMk
        (((N4.measurable_driverPath hy).comp (measurable_fst.comp
          (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd)))
  have hmK : Measurable K := measurable_windowOscillation hmZ a (b + η)
  have hmE (n : ℕ) : Measurable (E n) :=
    measurable_const.max (((measurable_windowOscillation (hmW n) a b).comp
      measurable_subtype_coe).sub hmK)
  have hsum := (ae_restrict_iff_subtype hB).1
    (ae_restrict_of_ae (ae_equilibrium_summableClock hc hs hy hlat hβ))
  have hd := (shifted_driver_tendsto_atTop hc hs hy).mono fun _ h => h.2
  have hr : ∀ᵐ p ∂μ.prod (expMeasure 1), Tendsto (y p.1) atTop atTop := by
    let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
    exact Measure.quasiMeasurePreserving_fst.ae hd
  have hcentr : ∀ᵐ p ∂equilibriumCycleLaw μ y, Tendsto (y p.1.1) atTop atTop := by
    apply Measure.ae_smul_measure
    apply ae_restrict_of_ae
    exact (Measure.quasiMeasurePreserving_fst (ν := volume)).ae hr
  have hcd := (ae_restrict_iff_subtype hB).1 (ae_restrict_of_ae
    ((Measure.quasiMeasurePreserving_snd (μ := Measure.infinitePi
      (fun _ : ℕ => μ.prod (expMeasure 1)))).ae hcentr))
  have hzero : ∀ᵐ w ∂ρ, Tendsto (fun n => E n w) atTop (𝓝 0) := by
    filter_upwards [hsum, hcd] with w hw hdw
    let τ (n : ℕ) := backwardWindowCut β hy.cadlag w.1.1 w.1.2.2 n
    have hτ : Tendsto τ atTop (𝓝 0) := pastClockCut_tendsto hw
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hτ.eventually (Iio_mem_nhds hη)] with n hn
    have he (t : ℝ≥0) (ht : 0 < t) : W n w.1 t = Z w (τ n + t) := by
      have hh := finiteWindow_backwardTruncation (canonicalWindowEvaluations (-β)) hy.cadlag
        w.1.1 w.1.2.2 (N4.driverPath hy w.1.2.1.1) hw n t
      have hz := hZ w n (τ n + t) (lt_add_of_pos_right _ ht)
      change agedFiniteWindow β n (backwardWindowMarks y w.1.1 n)
        (N4.driverPath hy w.1.2.1.1) w.1.2.2 t = _
      have hmass : (⟨Real.exp (-w.1.2.2 - cycleTupleHeight markTerminalValue n
          (backwardWindowMarks y w.1.1 n)), Real.exp_pos _⟩ : PositiveMass) =
          backwardWindowMass y w.1.1 w.1.2.2 n := by
        apply Subtype.ext
        change Real.exp (-w.1.2.2 - cycleTupleHeight markTerminalValue n
          (backwardWindowMarks y w.1.1 n)) =
          Real.exp (-w.1.2.2 - ∑ i ∈ Finset.range n, cycleHeight y (w.1.1 i))
        rw [cycleTupleHeight_backwardWindowMarks]
      rw [agedFiniteWindow, hmass]
      exact hh.trans hz.symm
    have hgood : lampertiTotal (-β) (N4.driverPath hy w.1.2.1.1).1 ⊤ = ⊤ := lampertiTotal_eq_top_of_tendsto hβ.le hdw
    have hcadW : IsCadlag (W n w.1) := isCadlag_canonicalFiniteWindow n _ _ hgood _
    have hi : W n w.1 '' Icc a b ⊆ Z w '' Icc a (b + η) := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨τ n + t, ⟨ht.1.trans (le_add_of_nonneg_left zero_le),
        (add_le_add hn.le ht.2).trans_eq (add_comm _ _)⟩, (he t (ha.trans_le ht.1)).symm⟩
    have hle := windowOscillation_le_of_image_subset hcadW (hcad w) hab
      (hab.trans (le_add_of_nonneg_right zero_le)) hi
    exact (max_eq_left (sub_nonpos.mpr hle)).symm
  have hb (n : ℕ) (w : B) : ‖E n w‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one ((sub_le_self _ (windowOscillation_bounds _ _ _).1).trans
      (windowOscillation_bounds _ _ _).2)
  have hE := tendsto_integral_of_dominated_convergence (μ := ρ) (fun _ => (1 : ℝ))
    (fun n => (hmE n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (hb n)) hzero
  simp only [integral_zero] at hE
  filter_upwards [hE.eventually (Iio_mem_nhds hε)] with n hn
  change (∫ w, windowOscillation (W n w) a b ∂A) ≤ _
  rw [← hmap, integral_map measurable_subtype_coe.aemeasurable
    (measurable_windowOscillation (hmW n) a b).aestronglyMeasurable]
  have hiK : Integrable K ρ := (integrable_const (1 : ℝ)).mono' hmK.aestronglyMeasurable
    (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (windowOscillation_bounds _ _ _).1]
      exact (windowOscillation_bounds _ _ _).2)
  have hiE : Integrable (E n) ρ := (integrable_const (1 : ℝ)).mono'
    (hmE n).aestronglyMeasurable (ae_of_all _ (hb n))
  calc
    _ ≤ ∫ w, K w + E n w ∂ρ :=
      integral_mono_of_nonneg (ae_of_all _ fun w => (windowOscillation_bounds _ _ _).1)
        (hiK.add hiE) (ae_of_all _ fun w => by
          have h := le_max_right (0 : ℝ) (windowOscillation (W n w.1) a b - K w)
          change _ ≤ K w + E n w
          change _ ≤ E n w at h
          linarith)
    _ ≤ _ := by rw [integral_add hiK hiE]; exact add_le_add_right hn.le _


/-- For every positive observation time, sufficiently narrow left intervals
give uniformly small equilibrium-window oscillation for all sufficiently
long truncations. -/
theorem exists_equilibriumWindow_small_oscillation {c c' : Characteristics} {ωp β : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) (hβ : 0 < β)
    {B : Set (EquilibriumAssemblySample Ω)} (hB : MeasurableSet B)
    (hB₁ : equilibriumAssemblyLaw μ y B = 1) {Z : B → Path}
    (hmZ : ∀ t, Measurable fun w => Z w t) (hcad : ∀ w, IsCadlag (Z w))
    (hZ : ∀ (w : B) n t,
      let x := backwardInitialMass y w.1.1 w.1.2.2
      let Y (i : ℕ) := N4.driverPath hy (w.1.1 i).1
      let a (i : ℕ) := (w.1.1 i).2
      let τ := pastClockCut (physicalCycleDuration (-β) x Y a)
      let S := physicalCycleSegments (-β) x Y a (Real.exp (-w.1.2.2))
        (N4.driverPath hy w.1.2.1.1)
      τ n < t → Z w t = cycleTails τ S n t)
    {t : ℝ≥0} (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    let A := equilibriumAssemblyLaw μ y
    let W (n : ℕ) (w : EquilibriumAssemblySample Ω) :=
      agedFiniteWindow β n (backwardWindowMarks y w.1 n) (N4.driverPath hy w.2.1.1) w.2.2
    ∃ δ : ℝ≥0, 0 < δ ∧ δ < t ∧
      ∀ᶠ n in atTop, (∫ w, windowOscillation (W n w) (t - δ) t ∂A) ≤ ε := by
  dsimp only
  let _ := hy.isProbabilityMeasure
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let _ : IsProbabilityMeasure (equilibriumCycleLaw μ y) :=
    (equilibriumCycleLaw_isProbability hc hs hy hlat).1
  let A := equilibriumAssemblyLaw μ y
  let _ : IsProbabilityMeasure A := inferInstanceAs (IsProbabilityMeasure
    ((Measure.infinitePi (fun _ : ℕ => μ.prod (expMeasure 1))).prod (equilibriumCycleLaw μ y)))
  let ρ := A.comap (Subtype.val : B → EquilibriumAssemblySample Ω)
  have hmap : ρ.map (Subtype.val : B → EquilibriumAssemblySample Ω) = A := by
    rw [map_comap_subtype_coe hB]
    exact Measure.restrict_eq_self_of_ae_mem (prob_compl_eq_zero_iff hB |>.2 hB₁)
  let _ : IsProbabilityMeasure ρ := by
    constructor
    calc
      ρ univ = (ρ.map (Subtype.val : B → EquilibriumAssemblySample Ω)) univ := by
        rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ]
      _ = 1 := hmap ▸ measure_univ
  let U (j : ℕ) (w : B) :=
    windowOscillation (Z w) (t - windowRadius j) (t + windowRadius j)
  have hcont := ae_continuousAt_equilibrium_concatenation hc hs hy hlat hβ hB hZ ht
  have hU : ∀ᵐ w ∂ρ, Tendsto (fun j => U j w) atTop (𝓝 0) := by
    filter_upwards [hcont] with w hw
    exact (continuousAt_iff_windowOscillation (hcad w) t).mp hw
  have hb (j : ℕ) (w : B) : ‖U j w‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (windowOscillation_bounds _ _ _).1]
    exact (windowOscillation_bounds _ _ _).2
  have hUi := tendsto_integral_of_dominated_convergence (μ := ρ) (fun _ => (1 : ℝ))
    (fun j => (measurable_windowOscillation hmZ (t - windowRadius j)
      (t + windowRadius j)).aestronglyMeasurable) (integrable_const _)
    (fun j => ae_of_all _ (hb j)) hU
  simp only [integral_zero] at hUi
  obtain ⟨j, hj, hj'⟩ := ((windowRadius_tendsto.eventually (Iio_mem_nhds ht)).and
    (hUi.eventually (Iio_mem_nhds (half_pos hε)))).exists
  let δ := windowRadius j
  have hδ : 0 < δ := by dsimp [δ, windowRadius]; positivity
  refine ⟨δ, hδ, hj, ?_⟩
  have ha : 0 < t - δ := tsub_pos_of_lt hj
  filter_upwards [eventually_integral_equilibriumWindow_oscillation_le hc hs hy hlat hβ
    hB hB₁ hmZ hcad hZ ha (tsub_le_self : t - δ ≤ t) hδ (half_pos hε)] with n hn
  exact hn.trans (by
    change (∫ w, U j w ∂ρ) + ε / 2 ≤ ε
    have hh : (∫ w, U j w ∂ρ) < ε / 2 := hj'
    linarith)


/-- For positive observation times the equilibrium finite windows recover
the candidate's observations as the first retained cut tends to zero. -/
theorem tendsto_integral_equilibriumWindow_observations {c c' : Characteristics} {ωp β : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) (hβ : 0 < β)
    {B : Set (EquilibriumAssemblySample Ω)} (hB : MeasurableSet B)
    (hB₁ : equilibriumAssemblyLaw μ y B = 1) {Z : B → Path}
    (hcad : ∀ w, IsCadlag (Z w))
    (hZ : ∀ (w : B) n t,
      let x := backwardInitialMass y w.1.1 w.1.2.2
      let Y (i : ℕ) := N4.driverPath hy (w.1.1 i).1
      let a (i : ℕ) := (w.1.1 i).2
      let τ := pastClockCut (physicalCycleDuration (-β) x Y a)
      let S := physicalCycleSegments (-β) x Y a (Real.exp (-w.1.2.2))
        (N4.driverPath hy w.1.2.1.1)
      τ n < t → Z w t = cycleTails τ S n t)
    {j : ℕ} (s : Fin j → ℝ≥0) (hpos : ∀ i, 0 < s i)
    {g : (Fin j → ℝ) → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ v, |g v| ≤ C) :
    let A := equilibriumAssemblyLaw μ y
    let W (n : ℕ) (w : EquilibriumAssemblySample Ω) :=
      agedFiniteWindow β n (backwardWindowMarks y w.1 n) (N4.driverPath hy w.2.1.1) w.2.2
    Tendsto (fun n => ∫ w, g (fun i => W n w (s i)) ∂A) atTop
      (𝓝 (∫ w, g (fun i => Z w (s i)) ∂A.comap (Subtype.val : B → _))) := by
  dsimp only
  let _ := hy.isProbabilityMeasure
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let _ : IsProbabilityMeasure (equilibriumCycleLaw μ y) :=
    (equilibriumCycleLaw_isProbability hc hs hy hlat).1
  let A := equilibriumAssemblyLaw μ y
  let _ : IsProbabilityMeasure A := inferInstanceAs (IsProbabilityMeasure
    ((Measure.infinitePi (fun _ : ℕ => μ.prod (expMeasure 1))).prod (equilibriumCycleLaw μ y)))
  let ρ := A.comap (Subtype.val : B → EquilibriumAssemblySample Ω)
  have hmap : ρ.map (Subtype.val : B → EquilibriumAssemblySample Ω) = A := by
    rw [map_comap_subtype_coe hB]
    exact Measure.restrict_eq_self_of_ae_mem (prob_compl_eq_zero_iff hB |>.2 hB₁)
  let _ : IsProbabilityMeasure ρ := by
    constructor
    calc
      ρ univ = (ρ.map (Subtype.val : B → EquilibriumAssemblySample Ω)) univ := by
        rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ]
      _ = 1 := hmap ▸ measure_univ
  let W (n : ℕ) (w : EquilibriumAssemblySample Ω) :=
    agedFiniteWindow β n (backwardWindowMarks y w.1 n) (N4.driverPath hy w.2.1.1) w.2.2
  have hmW (n : ℕ) (t : ℝ≥0) : Measurable fun w => W n w t :=
    (measurable_agedFiniteWindow β n t).comp
      (((measurePreserving_backwardWindowMarks hy n).measurable.comp measurable_fst).prodMk
        (((N4.measurable_driverPath hy).comp (measurable_fst.comp
          (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd)))
  let F (n : ℕ) (w : EquilibriumAssemblySample Ω) := g (fun i => W n w (s i))
  have hmF (n : ℕ) : Measurable (F n) :=
    hg.measurable.comp (measurable_pi_iff.mpr fun i => hmW n (s i))
  have hsum := (ae_restrict_iff_subtype hB).1
    (ae_restrict_of_ae (ae_equilibrium_summableClock hc hs hy hlat hβ))
  have h := tendsto_integral_of_dominated_convergence (μ := ρ) (fun _ => C)
    (fun n => ((hmF n).comp measurable_subtype_coe).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hC _)
    (f := fun w => g (fun i => Z w (s i))) ?_
  · refine h.congr fun n => ?_
    change (∫ w : B, F n w.1 ∂ρ) = ∫ w, F n w ∂A
    rw [← hmap, integral_map measurable_subtype_coe.aemeasurable (hmF n).aestronglyMeasurable]
  · filter_upwards [hsum] with w hw
    let τ (n : ℕ) := backwardWindowCut β hy.cadlag w.1.1 w.1.2.2 n
    have hτ : Tendsto τ atTop (𝓝 0) := pastClockCut_tendsto hw
    apply hg.continuousAt.tendsto.comp
    apply tendsto_pi_nhds.mpr
    intro i
    have he (n : ℕ) : W n w.1 (s i) = Z w (τ n + s i) := by
      have hh := finiteWindow_backwardTruncation (canonicalWindowEvaluations (-β)) hy.cadlag
        w.1.1 w.1.2.2 (N4.driverPath hy w.1.2.1.1) hw n (s i)
      have hz := hZ w n (τ n + s i) (lt_add_of_pos_right _ (hpos i))
      change agedFiniteWindow β n (backwardWindowMarks y w.1.1 n)
        (N4.driverPath hy w.1.2.1.1) w.1.2.2 (s i) = _
      have hmass : (⟨Real.exp (-w.1.2.2 - cycleTupleHeight markTerminalValue n
          (backwardWindowMarks y w.1.1 n)), Real.exp_pos _⟩ : PositiveMass) =
          backwardWindowMass y w.1.1 w.1.2.2 n := by
        apply Subtype.ext
        change Real.exp (-w.1.2.2 - cycleTupleHeight markTerminalValue n
          (backwardWindowMarks y w.1.1 n)) =
          Real.exp (-w.1.2.2 - ∑ i ∈ Finset.range n, cycleHeight y (w.1.1 i))
        rw [cycleTupleHeight_backwardWindowMarks]
      rw [agedFiniteWindow, hmass]
      exact hh.trans hz.symm
    simp_rw [he]
    have htime : Tendsto (fun n => τ n + s i) atTop (𝓝[Ici (s i)] (s i)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun _ => ?_⟩
      · simpa only [zero_add] using hτ.add_const (s i)
      · exact le_add_of_nonneg_left (zero_le : (0 : ℝ≥0) ≤ _)
    exact (continuousWithinAt_Ioi_iff_Ici.mp ((hcad w).isRightContinuous (s i))).tendsto.comp htime

end GrowthFragmentationMartingales.N17
