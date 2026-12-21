/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Area.CompensatorMoments
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal symmDiff

namespace GrowthFragmentationMartingales.N26

open N6 N20 N21

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- Convergence of the compensator measures on every event involving finitely many driver rows. -/
theorem tendsto_setLIntegral_compensator_previous (h : IsCellDriving c ξ ζ μ) {α x m p : ℝ}
    (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hx : 0 < x)
    {A : Ω → Measure (ℕ → ℕ)} (hA : ∀ᵐ w ∂μ, IsAreaMeasure α x (ξ w) (ζ w) m (A w))
    (t : ℝ≥0) {k : ℕ} {S : Set Ω} (hS : MeasurableSet[previousFiltration h k] S) :
    Tendsto (fun n : ℕ => ∫⁻ w in S, N2Shift.negativeMoment c m *
      generationOccupation α x (ξ w) (ζ w) n (m + α) t ∂μ) atTop
      (𝓝 (∫⁻ w in S, bornArea α x m (ξ w) (ζ w) t ∂μ)) := by
  let Z (w : Ω) := genLimit α x (ξ w) (ζ w) m
  have hroot : c.IsRoot m := ⟨hm.1.le, hm.2.2.1⟩
  have hfin : (∫⁻ w, Z w ∂μ) ≠ ⊤ := (lintegral_genLimit_lower h ha hm hx).trans_ne ENNReal.ofReal_ne_top
  have hlim : Tendsto (fun n => ∫⁻ w in S, bornAreaAtDepth α x m (ξ w) (ζ w) t n ∂μ) atTop
      (𝓝 (∫⁻ w in S, bornArea α x m (ξ w) (ζ w) t ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence Z (measurable_bornAreaAtDepth h α x m t) ?_
      (ne_top_of_le_ne_top hfin (setLIntegral_le_lintegral _ _)) ?_
    · intro n
      apply ae_restrict_of_ae
      filter_upwards [hA] with w hw
      change _ ≤ genLimit α x (ξ w) (ζ w) m
      rw [bornAreaAtDepth_eq_measure hw, ← areaMeasure_univ_eq_genLimit hw]
      exact measure_mono (subset_univ _)
    · apply ae_restrict_of_ae
      filter_upwards [hA, ae_bornArea_eq_measure h hroot ha.1 hx hA,
        ae_genMartingale_tendsto_genLimit h (α := α) hroot ha.1 hx] with w hw he hf
      have : IsFiniteMeasure (A w) := ⟨(areaMeasure_univ_eq_genLimit hw).trans_lt hf.1.lt_top⟩
      simpa only [bornAreaAtDepth_eq_measure hw, he t] using
        tendsto_measure_bornCylinderEvent (A w) α x (ξ w) (ζ w) t
  refine (hlim.comp (tendsto_add_atTop_nat 1)).congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  change (∫⁻ w in S, bornAreaAtDepth α x m (ξ w) (ζ w) t (n + 1) ∂μ) = _
  rw [setLIntegral_bornAreaAtDepth_eq_birthMass h ha hm hx t (n + 1)
      ((previousFiltration h).mono (hn.trans (Nat.le_succ n)) _ hS)]
  exact setLIntegral_bornBirthMass_eq_compensator h hroot ha.1 n t
    ((previousFiltration h).mono hn _ hS)

private theorem exists_small_setLIntegral_of_rpow {s : ℝ} (hs : 1 < s)
    {F : ℕ → Ω → ℝ≥0∞} (hF : ∀ n, AEMeasurable (F n) μ)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hbound : ∀ n, (∫⁻ w, F n w ^ s ∂μ) ≤ C)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ > 0, ∀ n (S : Set Ω), μ S < δ → (∫⁻ w in S, F n w ∂μ) < ε := by
  have hs₀ := zero_lt_one.trans hs
  have hθ : 0 < 1 - s⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hs)
  have hc : (C ^ s⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hs₀.le) hC
  have hlim : Tendsto (fun z : ℝ≥0∞ => C ^ s⁻¹ * z ^ (1 - s⁻¹)) (𝓝 0) (𝓝 0) := by
    have := ((ENNReal.continuous_const_mul hc).comp (ENNReal.continuous_rpow_const (y := 1 - s⁻¹))).tendsto 0
    simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hθ] using this
  have ht : ∀ᶠ z : ℝ≥0∞ in 𝓝 0, C ^ s⁻¹ * z ^ (1 - s⁻¹) < ε :=
    hlim.eventually (eventually_lt_nhds hε)
  rw [ENNReal.nhds_zero_basis.eventually_iff] at ht
  obtain ⟨δ, hδ, hlt⟩ := ht
  refine ⟨δ, hδ, fun n S hS => ?_⟩
  have hholder := ENNReal.lintegral_mul_norm_pow_le (μ := μ.restrict S)
    (f := fun w => F n w ^ s) (g := fun _ => 1)
    ((hF n).restrict.pow_const _) aemeasurable_const (inv_nonneg.mpr hs₀.le) hθ.le
    (add_sub_cancel _ _)
  simp_rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hs₀.ne', ENNReal.rpow_one, ENNReal.one_rpow, mul_one,
    lintegral_const, Measure.restrict_apply_univ, one_mul] at hholder
  refine hholder.trans_lt ((mul_le_mul_left (ENNReal.rpow_le_rpow
    ((setLIntegral_le_lintegral _ _).trans (hbound n)) (inv_nonneg.mpr hs₀.le)) _).trans_lt ?_)
  exact hlt hS

private theorem lintegral_diff_set_le {f : Ω → ℝ≥0∞} {S T : Set Ω}
    (_hS : MeasurableSet S) (hT : MeasurableSet T) :
    (∫⁻ w in S, f w ∂μ) ≤ (∫⁻ w in T, f w ∂μ) + ∫⁻ w in T ∆ S, f w ∂μ := by
  have hsub : S \ T ⊆ T ∆ S := by
    intro w hw
    exact Or.inr hw
  calc
    _ = (∫⁻ w in S ∩ T, f w ∂μ) + ∫⁻ w in S \ T, f w ∂μ :=
      (lintegral_inter_add_sdiff f S hT).symm
    _ ≤ _ := add_le_add (lintegral_mono' (Measure.restrict_mono inter_subset_right le_rfl) le_rfl)
      (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl)

private theorem dist_toReal_setLIntegral_le {f : Ω → ℝ≥0∞} (hf : (∫⁻ w, f w ∂μ) ≠ ⊤)
    {S T : Set Ω} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    dist (∫⁻ w in S, f w ∂μ).toReal (∫⁻ w in T, f w ∂μ).toReal ≤
      (∫⁻ w in T ∆ S, f w ∂μ).toReal := by
  have hfin (B : Set Ω) : (∫⁻ w in B, f w ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top hf (setLIntegral_le_lintegral _ _)
  have he (A B : Set Ω) (hA : MeasurableSet A) (hB : MeasurableSet B) :
      (∫⁻ w in A, f w ∂μ).toReal ≤
        (∫⁻ w in B, f w ∂μ).toReal + (∫⁻ w in B ∆ A, f w ∂μ).toReal := by
    rw [← ENNReal.toReal_add (hfin B) (hfin _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin B, hfin _⟩)
      (lintegral_diff_set_le hA hB)
  rw [Real.dist_eq, abs_le]
  have hh := he T S hT hS
  rw [symmDiff_comm S T] at hh
  exact ⟨by linarith, by linarith [he S T hS hT]⟩

private theorem tendsto_setLIntegral_iSup {f : Ω → ℝ≥0∞} {F : ℕ → Ω → ℝ≥0∞}
    [IsFiniteMeasure μ] (D : Filtration ℕ mΩ)
    (hf : (∫⁻ w, f w ∂μ) ≠ ⊤) (hF : ∀ n, (∫⁻ w, F n w ∂μ) ≠ ⊤)
    (hsmall : ∀ ε > 0, ∃ δ > 0, ∀ n (S : Set Ω), μ S < δ → (∫⁻ w in S, F n w ∂μ) < ε)
    (hlim : ∀ k S, MeasurableSet[D k] S →
      Tendsto (fun n => ∫⁻ w in S, F n w ∂μ) atTop (𝓝 (∫⁻ w in S, f w ∂μ)))
    {S : Set Ω} (hS : MeasurableSet[⨆ k, D k] S) :
    Tendsto (fun n => ∫⁻ w in S, F n w ∂μ) atTop (𝓝 (∫⁻ w in S, f w ∂μ)) := by
  let Dall := fun (_ : Unit) => ⨆ k, D k
  have hle : Dall () ≤ mΩ := iSup_le D.le
  let C : Set (Set Ω) := {S | ∃ k, MeasurableSet[D k] S}
  have hC : IsSetRing C := by
    refine ⟨⟨0, @MeasurableSet.empty Ω (D 0)⟩, ?_, ?_⟩
    · rintro A B ⟨i, hi⟩ ⟨j, hj⟩
      exact ⟨max i j, (D.mono (le_max_left _ _) A hi).union
        (D.mono (le_max_right _ _) B hj)⟩
    · rintro A B ⟨i, hi⟩ ⟨j, hj⟩
      exact ⟨max i j, (D.mono (le_max_left _ _) A hi).diff
        (D.mono (le_max_right _ _) B hj)⟩
  have heq : Dall () = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · refine iSup_le fun k => ?_
      rw [← @MeasurableSpace.generateFrom_measurableSet Ω (D k)]
      exact MeasurableSpace.generateFrom_mono fun A hA => ⟨k, hA⟩
    · exact MeasurableSpace.generateFrom_le fun A ⟨k, hA⟩ => le_iSup D k _ hA
  have hcover : ∃ E : Set (Set Ω), E.Countable ∧ E ⊆ C ∧ (μ.trim hle) (⋃₀ E)ᶜ = 0 :=
    ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr ⟨0, @MeasurableSet.univ Ω (D 0)⟩, by simp⟩
  have htarget : (∫⁻ w in S, f w ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top hf (setLIntegral_le_lintegral _ _)
  have hreal : Tendsto (fun n => (∫⁻ w in S, F n w ∂μ).toReal) atTop
      (𝓝 (∫⁻ w in S, f w ∂μ).toReal) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let η := ENNReal.ofReal (ε / 3)
    have hη : 0 < η := ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨δ, hd, hδ⟩ := hsmall η hη
    obtain ⟨γ, hg, hγ⟩ := exists_pos_setLIntegral_lt_of_measure_lt hf hη.ne'
    obtain ⟨T, ⟨k, hT⟩, hTS⟩ :=
      @exists_measure_symmDiff_lt_of_generateFrom_isSetRing Ω (Dall ()) (μ.trim hle) inferInstance C hC hcover heq S hS _
        (lt_min hd hg)
    have hT' : MeasurableSet[Dall ()] T := le_iSup D k _ hT
    rw [trim_measurableSet_eq hle (hT'.symmDiff hS)] at hTS
    have hn (n : ℕ) : dist (∫⁻ w in S, F n w ∂μ).toReal (∫⁻ w in T, F n w ∂μ).toReal < ε / 3 := by
      refine (dist_toReal_setLIntegral_le (hF n) (hle _ hS) (hle _ hT')).trans_lt ?_
      have ht := hδ n (T ∆ S) (hTS.trans_le (min_le_left _ _))
      simpa only [η, ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / 3)] using
        ENNReal.toReal_lt_toReal ht.ne_top ENNReal.ofReal_ne_top |>.mpr ht
    have hf' : dist (∫⁻ w in T, f w ∂μ).toReal (∫⁻ w in S, f w ∂μ).toReal < ε / 3 := by
      rw [dist_comm]
      refine (dist_toReal_setLIntegral_le hf (hle _ hS) (hle _ hT')).trans_lt ?_
      have ht := hγ (T ∆ S) (hTS.trans_le (min_le_right _ _))
      simpa only [η, ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / 3)] using
        ENNReal.toReal_lt_toReal ht.ne_top ENNReal.ofReal_ne_top |>.mpr ht
    have hfinT : (∫⁻ w in T, f w ∂μ) ≠ ⊤ :=
      ne_top_of_le_ne_top hf (setLIntegral_le_lintegral _ _)
    have ht := ((ENNReal.continuousAt_toReal hfinT).tendsto.comp (hlim k T hT))
    filter_upwards [(Metric.tendsto_nhds.mp ht) (ε / 3) (by positivity)] with n hnt
    simp only [Function.comp_def] at hnt
    have hh := add_lt_add (add_lt_add (hn n) hnt) hf'
    exact (dist_triangle4 _ _ _ _).trans_lt (hh.trans_le (by linarith))
  rw [← ENNReal.ofReal_toReal htarget]
  refine ((ENNReal.continuous_ofReal.tendsto _).comp hreal).congr' ?_
  exact Eventually.of_forall fun n => ENNReal.ofReal_toReal
    (ne_top_of_le_ne_top (hF n) (setLIntegral_le_lintegral _ _))

private theorem measurable_bornArea_driver (h : IsCellDriving c ξ ζ μ) (α x m : ℝ) (t : ℝ≥0) :
    Measurable[⨆ k, previousFiltration h k, _] (fun w => bornArea α x m (ξ w) (ζ w) t) := by
  let D (_ : Unit) : MeasurableSpace Ω := ⨆ k, previousFiltration h k
  have hc (v : Ulam) : Measurable[D (), _] (fun w => cell α x (ξ w) (ζ w) v 0) :=
    (measurable_cell_eval_generation (ξ := ξ) (ζ := ζ) (α := α) (x := x) (u := v) le_rfl 0).mono
      ((genFiltration_le_previousFiltration h α x (Nat.lt_succ_self v.length)).trans
        (le_iSup (fun k => previousFiltration h k) _)) le_rfl
  have hb (v : Ulam) : Measurable[D (), _] (fun w => birthTime α x (ξ w) (ζ w) v) :=
    (measurable_birthTime_generation h (n := v.length) v (Nat.le_succ v.length)).mono
      ((genFiltration_le_previousFiltration h α x (Nat.lt_succ_self v.length)).trans
        (le_iSup (fun k => previousFiltration h k) _)) le_rfl
  let := D ()
  have hm (u : Ulam) : Measurable[D (), _] (fun w => descendantMass α x m (ξ w) (ζ w) u) := by
    apply Measurable.liminf
    intro n
    simp_rw [← tsum_descendant_eq_genSum]
    exact Measurable.tsum fun v => (measurable_birthWeight m).comp (hc v)
  apply Measurable.liminf
  intro n
  exact Measurable.tsum fun u => (hm u).ite
    (measurableSet_le (hb u) measurable_const) measurable_const

private theorem enrichedFiltration_le_driver (h : IsCellDriving c ξ ζ μ) (α x : ℝ) (t : ℝ≥0) :
    enrichedFiltration α x ξ ζ t ≤ ⨆ k, previousFiltration h k := by
  let row (i : ℕ) := (previousFiltration h i : MeasurableSpace Ω)
  let past (i : ℕ) := previous h i
  have hp (i : ℕ) : Measurable[row i, _] (past i) := Measurable.of_comap_le le_rfl
  have hD : Measurable[⨆ k, row k, _] (drivingArray h) := by
    let hArray := drivingArray h
    let := ⨆ k, row k
    change Measurable hArray
    apply Measurable.of_eval
    intro u
    let i := u.length + 1
    let v : {v : Ulam // v.length < i} := ⟨u, Nat.lt_succ_self _⟩
    exact ((measurable_pi_apply v).comp (hp i)).mono
      (le_iSup row i) le_rfl
  rw [enrichedFiltration_eq_comap_past]
  have he : enrichedPast α x ξ ζ t = arrayPast α x t ∘ drivingArray h := rfl
  rw [he]
  exact ((measurable_arrayPast α x t).comp hD).comap_le

private theorem tendsto_lintegral_mul_of_tendsto_setLIntegral {D : MeasurableSpace Ω}
    (hle : D ≤ mΩ) {f : Ω → ℝ≥0∞} {F : ℕ → Ω → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hF : ∀ n, AEMeasurable (F n) μ)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hbound : ∀ n, (∫⁻ w, F n w ∂μ) ≤ C)
    (hlim : ∀ S, MeasurableSet[D] S →
      Tendsto (fun n => ∫⁻ w in S, F n w ∂μ) atTop (𝓝 (∫⁻ w in S, f w ∂μ)))
    {g : Ω → ℝ} (hg : Measurable[D, _] g) (hg₀ : ∀ w, 0 ≤ g w) (hg₁ : ∀ w, g w ≤ 1) :
    Tendsto (fun n => ∫⁻ w, F n w * ENNReal.ofReal (g w) ∂μ) atTop
      (𝓝 (∫⁻ w, f w * ENNReal.ofReal (g w) ∂μ)) := by
  have hgm := hg.mono hle le_rfl
  have he (k : Ω → ℝ≥0∞) (hk : AEMeasurable k μ) :
      (∫⁻ w, k w * ENNReal.ofReal (g w) ∂μ) =
        ∫⁻ s in Ioc (0 : ℝ) 1, (μ.withDensity k) {w | s < g w} := by
    change (∫⁻ w, (k * fun a => ENNReal.ofReal (g a)) w ∂μ) = _
    rw [← lintegral_withDensity_eq_lintegral_mul₀ hk hgm.ennreal_ofReal.aemeasurable,
      @lintegral_eq_lintegral_meas_lt Ω mΩ g (μ.withDensity k)
        (Eventually.of_forall hg₀) hgm.aemeasurable,
      ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hs]
      by_cases hw : s ≤ 1
      · rw [indicator_of_mem (show s ∈ Ioc (0 : ℝ) 1 from ⟨hs, hw⟩)]
      · rw [indicator_of_notMem (show s ∉ Ioc (0 : ℝ) 1 from fun he => hw he.2)]
        have hh : {w | s < g w} = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun w hw' => hw (hw'.le.trans (hg₁ w))
        rw [hh, measure_empty]
    · rw [indicator_of_notMem hs, indicator_of_notMem (fun he => hs he.1)]
  simp_rw [show ∀ n, (∫⁻ w, F n w * ENNReal.ofReal (g w) ∂μ) = _ from fun n => he (F n) (hF n),
    he f hf]
  have hm (k : Ω → ℝ≥0∞) : Measurable (fun s : ℝ => (μ.withDensity k) {w | s < g w}) :=
    (show Antitone (fun s : ℝ => (μ.withDensity k) {w | s < g w}) from
      fun a b hab => measure_mono fun w hw => hab.trans_lt hw).measurable
  refine tendsto_lintegral_of_dominated_convergence (fun _ => C) (fun n => hm (F n))
    (fun n => ae_of_all _ fun s => ?_) ?_ ?_
  · refine (measure_mono (subset_univ _)).trans ?_
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hbound n
  · rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
  · apply ae_of_all
    intro s
    have hs : MeasurableSet[D] {w | s < g w} := measurableSet_lt measurable_const hg
    simp_rw [withDensity_apply _ (hle _ hs)]
    exact hlim _ hs

private theorem exists_condExp_indicator_test [IsProbabilityMeasure μ] {F : MeasurableSpace Ω}
    (hF : F ≤ mΩ) {S : Set Ω} (hS : @MeasurableSet Ω mΩ S) :
    ∃ g : Ω → ℝ, Measurable[F, _] g ∧ (∀ w, 0 ≤ g w) ∧ (∀ w, g w ≤ 1) ∧
      ∀ Y : Ω → ℝ, Integrable Y μ → (∫ w, Y w * g w ∂μ) = ∫ w in S, μ[Y | F] w ∂μ := by
  let I : Ω → ℝ := S.indicator 1
  let G := μ[I | F]
  let g (w : Ω) : ℝ := min 1 (max 0 (G w))
  have hg : Measurable[F, _] g :=
    measurable_const.min (measurable_const.max stronglyMeasurable_condExp.measurable)
  have hg₀ (w : Ω) : 0 ≤ g w := le_min zero_le_one (le_max_left _ _)
  have hg₁ (w : Ω) : g w ≤ 1 := min_le_left _ _
  have iI : Integrable I μ := (integrable_const 1).indicator hS
  have hI₀ (w : Ω) : 0 ≤ I w := by by_cases hw : w ∈ S <;> simp [I, hw]
  have hI₁ (w : Ω) : I w ≤ 1 := by by_cases hw : w ∈ S <;> simp [I, hw]
  have hgG : g =ᵐ[μ] G := by
    have h₀ : 0 ≤ᵐ[μ] G := condExp_nonneg (ae_of_all _ hI₀)
    have h₁ : G ≤ᵐ[μ] μ[(fun _ => 1 : Ω → ℝ) | F] :=
      condExp_mono iI (integrable_const 1) (ae_of_all _ hI₁)
    rw [condExp_const hF] at h₁
    filter_upwards [h₀, h₁] with w hw₀ hw₁
    change 0 ≤ G w at hw₀
    exact (congrArg (min 1) (max_eq_right hw₀)).trans (min_eq_right hw₁)
  refine ⟨g, hg, hg₀, hg₁, fun Y hY => ?_⟩
  let V := μ[Y | F]
  have hV : AEStronglyMeasurable[F] V μ := stronglyMeasurable_condExp.aestronglyMeasurable
  have hbg : ∀ᵐ w ∂μ, ‖g w‖ ≤ 1 := ae_of_all _ fun w => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg₀ w)]
    exact hg₁ w
  have hbI : ∀ᵐ w ∂μ, ‖I w‖ ≤ 1 := ae_of_all _ fun w => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hI₀ w)]
    exact hI₁ w
  have hYg : Integrable (Y * g) μ := hY.mul_bdd (hg.mono hF le_rfl).aestronglyMeasurable hbg
  have hVI : Integrable (V * I) μ := integrable_condExp.mul_bdd iI.aestronglyMeasurable hbI
  calc
    _ = ∫ w, μ[Y * g | F] w ∂μ := (integral_condExp hF).symm
    _ = ∫ w, V w * g w ∂μ := integral_congr_ae
      (condExp_mul_of_aestronglyMeasurable_right hg.stronglyMeasurable.aestronglyMeasurable hYg hY)
    _ = ∫ w, V w * G w ∂μ := integral_congr_ae (EventuallyEq.rfl.mul hgG)
    _ = ∫ w, μ[V * I | F] w ∂μ := integral_congr_ae
      (condExp_mul_of_aestronglyMeasurable_left hV hVI iI).symm
    _ = ∫ w, V w * I w ∂μ := integral_condExp hF
    _ = _ := by
      rw [← integral_indicator hS]
      exact integral_congr_ae (ae_of_all _ fun w => by by_cases hw : w ∈ S <;> simp [I, V, hw])

/-- At every observation time, the born area is measurable in the enriched past up to a null set. -/
theorem condExp_bornArea_eq_of_compensator (h : IsCellDriving c ξ ζ μ) {α x m p : ℝ}
    (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hx : 0 < x)
    {A : Ω → Measure (ℕ → ℕ)} (hA : ∀ᵐ w ∂μ, IsAreaMeasure α x (ξ w) (ζ w) m (A w)) (t : ℝ≥0) :
    μ[fun w => (bornArea α x m (ξ w) (ζ w) t).toReal | enrichedFiltration α x ξ ζ t] =ᵐ[μ]
      fun w => (bornArea α x m (ξ w) (ζ w) t).toReal := by
  have := (h.isDriver []).isProbabilityMeasure
  let F (_ : Unit) := enrichedFiltration α x ξ ζ t
  let D (_ : Unit) : MeasurableSpace Ω := ⨆ k, previousFiltration h k
  have hFD : F () ≤ D () := enrichedFiltration_le_driver h α x t
  have hD : D () ≤ mΩ := iSup_le (previousFiltration h).le
  have hF := hFD.trans hD
  let Z (w : Ω) := bornArea α x m (ξ w) (ζ w) t
  let K (n : ℕ) (w : Ω) := N2Shift.negativeMoment c m *
    generationOccupation α x (ξ w) (ζ w) n (m + α) t
  let V := μ[fun w => (Z w).toReal | F ()]
  have hroot : c.IsRoot m := ⟨hm.1.le, hm.2.2.1⟩
  have hmZ : Measurable[D (), _] Z := measurable_bornArea_driver h α x m t
  have hmZ' := hmZ.mono hD le_rfl
  have hfZ : (∫⁻ w, Z w ∂μ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ((lintegral_genLimit_lower h (α := α) ha hm hx).trans_ne
      ENNReal.ofReal_ne_top) (lintegral_mono_ae ?_)
    filter_upwards [hA, ae_bornArea_eq_measure h hroot ha.1 hx hA] with w hw he
    change bornArea α x m (ξ w) (ζ w) t ≤ _
    rw [he t, ← areaMeasure_univ_eq_genLimit hw]
    exact measure_mono (subset_univ _)
  have hmK (n : ℕ) : ∃ f : Ω → ℝ≥0∞, Measurable[F (), _] f ∧ f =ᵐ[μ] K n := by
    obtain ⟨f, hf, he⟩ := exists_measurable_generationOccupation h ha hm hx n (m + α) t
    exact ⟨fun w => N2Shift.negativeMoment c m * f w, hf.const_mul _,
      EventuallyEq.rfl.mul he⟩
  have hmK' (n : ℕ) : AEMeasurable (K n) μ := by
    obtain ⟨f, hf, he⟩ := hmK n
    exact (hf.mono hF le_rfl).aemeasurable.congr he
  have hbK (n : ℕ) : (∫⁻ w, K n w ∂μ) ≤ ENNReal.ofReal (x ^ m) := by
    have he := setLIntegral_bornBirthMass_eq_compensator h (α := α) (x := x) hroot ha.1 n t
      (S := univ) MeasurableSet.univ
    rw [Measure.restrict_univ] at he
    change (∫⁻ w, K n w ∂μ) ≤ _
    rw [← he, ← N19.lintegral_genSum h hroot ha.1 hx α (n + 1)]
    exact lintegral_mono fun w => le_add_self.trans_eq
      (unborn_add_born_eq_genSum α x m (ξ w) (ζ w) t (n + 1))
  have hfK (n : ℕ) : (∫⁻ w, K n w ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbK n)
  obtain ⟨r, hr, C, hC, hbound⟩ := exists_lintegral_generationOccupation_rpow_bdd h ha hm hx t
  have hsmall (ε : ℝ≥0∞) (hε : 0 < ε) :=
    exists_small_setLIntegral_of_rpow hr hmK' hC.ne hbound hε
  have hset (S : Set Ω) (hS : MeasurableSet[D ()] S) :
      Tendsto (fun n => ∫⁻ w in S, K n w ∂μ) atTop (𝓝 (∫⁻ w in S, Z w ∂μ)) :=
    tendsto_setLIntegral_iSup (previousFiltration h) hfZ hfK hsmall
      (fun _ _ hT => tendsto_setLIntegral_compensator_previous h ha hm hx hA t hT) hS
  have iZ : Integrable (fun w => (Z w).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hmZ'.aemeasurable hfZ
  have iK (n : ℕ) : Integrable (fun w => (K n w).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top (hmK' n) (hfK n)
  have hprojK (n : ℕ) : μ[fun w => (K n w).toReal | F ()] =ᵐ[μ] fun w => (K n w).toReal := by
    obtain ⟨v, hv, he⟩ := hmK n
    exact condExp_of_aestronglyMeasurable' hF
      (hv.ennreal_toReal.stronglyMeasurable.aestronglyMeasurable.congr
        (he.fun_comp ENNReal.toReal)) (iK n)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hD
    (fun S _ _ => integrable_condExp.integrableOn) (fun S _ _ => iZ.integrableOn) ?_
    ((stronglyMeasurable_condExp.mono hFD).aestronglyMeasurable) hmZ.ennreal_toReal.stronglyMeasurable.aestronglyMeasurable
  intro S hS _
  obtain ⟨g, hg, hg₀, hg₁, htest⟩ := exists_condExp_indicator_test (μ := μ) hF (hD _ hS)
  have hlim := tendsto_lintegral_mul_of_tendsto_setLIntegral hD hmZ'.aemeasurable hmK'
    ENNReal.ofReal_ne_top hbK hset (hg.mono hFD le_rfl) hg₀ hg₁
  have hi {k : Ω → ℝ≥0∞} (hk : AEMeasurable k μ) (hfin : (∫⁻ w, k w ∂μ) ≠ ⊤) :
      (∫⁻ w, k w * ENNReal.ofReal (g w) ∂μ).toReal = ∫ w, (k w).toReal * g w ∂μ := by
    have hkg : AEMeasurable (fun w => k w * ENNReal.ofReal (g w)) μ :=
      hk.mul (hg.mono hF le_rfl).ennreal_ofReal.aemeasurable
    have hkgfin : (∫⁻ w, k w * ENNReal.ofReal (g w) ∂μ) ≠ ⊤ := by
      refine ne_top_of_le_ne_top hfin (lintegral_mono fun w => ?_)
      exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr (hg₁ w))
    rw [← integral_toReal hkg (ae_lt_top' hkg hkgfin)]
    exact integral_congr_ae (ae_of_all _ fun w => by
      simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg₀ w)])
  have hflim : (∫⁻ w, Z w * ENNReal.ofReal (g w) ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top hfZ (lintegral_mono fun w =>
      mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr (hg₁ w)))
  have ht := (ENNReal.continuousAt_toReal hflim).tendsto.comp hlim
  simp only [Function.comp_def, hi (hmK' _) (hfK _), hi hmZ'.aemeasurable hfZ] at ht
  have he (n : ℕ) : (∫ w, (K n w).toReal * g w ∂μ) = ∫ w in S, (K n w).toReal ∂μ :=
    (htest _ (iK n)).trans (integral_congr_ae (ae_restrict_of_ae (hprojK n)))
  simp_rw [he, htest _ iZ] at ht
  have hfinS : (∫⁻ w in S, Z w ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top hfZ (setLIntegral_le_lintegral _ _)
  have ht' := (ENNReal.continuousAt_toReal hfinS).tendsto.comp (hset S hS)
  have hkS (n : ℕ) := integral_toReal (hmK' n).restrict
    (ae_restrict_of_ae (ae_lt_top' (hmK' n) (hfK n)) (s := S))
  have hzS := integral_toReal hmZ'.aemeasurable.restrict
    (ae_restrict_of_ae (ae_lt_top hmZ' hfZ) (s := S))
  simp only [Function.comp_def, ← hkS, ← hzS] at ht'
  exact tendsto_nhds_unique ht ht'

end GrowthFragmentationMartingales.N26
