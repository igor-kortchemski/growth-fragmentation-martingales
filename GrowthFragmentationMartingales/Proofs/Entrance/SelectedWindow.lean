/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.TriggerStream

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)
open BGW.Probability (convPow renewalMeasure)

namespace GrowthFragmentationMartingales.N17

abbrev DriverStreamState := DLoc × (ℕ → ℝ)

@[expose] noncomputable def windowWeight {Q : Type*} (F : Q × (DriverStreamState × ℝ) → ℝ≥0∞)
    (q : Q) (p : DriverStreamState) (r : ℝ) : ℝ≥0∞ :=
  if 0 ≤ r ∧ r < driverStreamHeight 1 p then F (q, (p, r)) else 0

/-- The window after discarding `n` cycles and retaining `k` complete cycles
earns a reward if the next cycle crosses the observation level. -/
noncomputable def streamWindowReward (k n : ℕ)
    (F : CycleTuple CycleMark k × (DriverStreamState × ℝ) → ℝ≥0∞)
    (b : ℝ) (p : DriverStreamState) : ℝ≥0∞ :=
  let v := splitDriverStreamPrefix k (driverStreamResidual n p)
  let r := b - driverStreamHeight n p - cycleTupleHeight markTerminalValue k v.1
  windowWeight F v.1 v.2 r

/-- The half-open gate in the reward uses the two absolute heights
bounding the crossing cycle. -/
theorem streamWindowReward_eq (k n : ℕ)
    (F : CycleTuple CycleMark k × (DriverStreamState × ℝ) → ℝ≥0∞)
    (b : ℝ) (p : DriverStreamState) :
    streamWindowReward k n F b p =
      if driverStreamHeight (n + k) p ≤ b ∧ b < driverStreamHeight (n + k + 1) p then
        F ((splitDriverStreamPrefix k (driverStreamResidual n p)).1,
          (driverStreamResidual (n + k) p, b - driverStreamHeight (n + k) p))
      else 0 := by
  have he : b - driverStreamHeight n p -
      cycleTupleHeight markTerminalValue k (splitDriverStreamPrefix k (driverStreamResidual n p)).1 =
      b - driverStreamHeight (n + k) p := by
    rw [driverStreamHeight_add, sub_add_eq_sub_sub]
    rfl
  unfold streamWindowReward
  dsimp only
  have hR : (splitDriverStreamPrefix k (driverStreamResidual n p)).2 =
      driverStreamResidual (n + k) p := (driverStreamResidual_add n k p).symm
  rw [he, hR]
  unfold windowWeight
  simp only [driverStreamHeight_add (n + k) 1 p, sub_nonneg, sub_lt_iff_lt_add']

open Classical in
/-- The sum of window rewards equals the reward at the unique crossing index
whenever the absolute cut heights are nondecreasing. If no eligible window
crosses, both sides vanish. -/
theorem tsum_streamWindowReward_eq_selected (k : ℕ)
    (F : CycleTuple CycleMark k × (DriverStreamState × ℝ) → ℝ≥0∞)
    (b : ℝ) (p : DriverStreamState) (hp : Monotone fun n => driverStreamHeight n p) :
    (∑' n, streamWindowReward k n F b p) =
      if h : ∃ n, driverStreamHeight (n + k) p ≤ b ∧ b < driverStreamHeight (n + k + 1) p then
        streamWindowReward k (Nat.find h) F b p else 0 := by
  classical
  split_ifs with h
  · rw [tsum_eq_single (Nat.find h)]
    intro n hn
    rw [streamWindowReward_eq, ite_eq_right]
    intro hcross
    have hc := Nat.find_spec h
    rcases lt_or_gt_of_ne hn with hn' | hn'
    · exact hcross.2.not_ge ((hp (by omega)).trans hc.1)
    · exact hc.2.not_ge ((hp (by omega)).trans hcross.1)
  · apply ENNReal.tsum_eq_zero.mpr
    intro n
    rw [streamWindowReward_eq, ite_eq_right]
    exact fun hn => h ⟨n, hn⟩

/-- The integrated sum on one trigger stream equals the renewal occupation
of the retained marks, crossing-cycle state, and age. -/
theorem lintegral_tsum_streamWindowReward {Ω : Type*} [MeasurableSpace Ω]
    {c : Characteristics} {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) (hdrift : ∀ᵐ w ∂μ, ζ w = ⊤ ∧ Tendsto (y w) atTop atTop)
    (k : ℕ) {F : CycleTuple CycleMark k × (DriverStreamState × ℝ) → ℝ≥0∞}
    (hF : Measurable F) (b : ℝ) :
    let ν := expMeasure 1
    let P := (μ.map (N4.driverPath hy)).prod (triggerStreamLaw ν)
    let M := (μ.prod ν).map (fun p : Ω × ℝ => passageMark p.2 (y p.1))
    let σ := cycleTupleLaw M k
    let d := cycleTupleHeight markTerminalValue k
    (∫⁻ p, ∑' n, streamWindowReward k n F b p ∂P) =
      ∫⁻ q, ∫⁻ u, ∫⁻ p, windowWeight F q p (b - u - d q) ∂P
        ∂renewalMeasure (renewalStepLaw μ y) ∂σ := by
  dsimp only
  let _ := hy.isProbabilityMeasure
  let ν := expMeasure 1
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let D := μ.map (N4.driverPath hy)
  let M := (μ.prod ν).map (fun p : Ω × ℝ => passageMark p.2 (y p.1))
  let P := D.prod (triggerStreamLaw ν)
  let σ := cycleTupleLaw M k
  let d := cycleTupleHeight markTerminalValue k
  let V := renewalStepLaw μ y
  let _ : IsProbabilityMeasure D :=
    (Measure.isProbabilityMeasure_map_iff (N4.measurable_driverPath hy).aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_passageMark_dloc measurable_snd
        ((N4.measurable_driverPath hy).comp measurable_fst)).aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure V := by
    change IsProbabilityMeasure (renewalStepLaw μ y)
    rw [← map_markTerminalValue_cycleLaw hy]
    exact (Measure.isProbabilityMeasure_map_iff measurable_markTerminalValue.aemeasurable).2 inferInstance
  have (n : ℕ) : IsProbabilityMeasure (convPow V n) := by
    induction n with
    | zero => rw [BGW.Probability.convPow_zero]; infer_instance
    | succ n ih => rw [BGW.Probability.convPow_succ]; infer_instance
  have hk := measurePreserving_splitDriverStreamPrefix hy hdrift ν k
  have hh := (measurePreserving_driverStreamHeight_residual hy hdrift 1).measurable.fst
  have hd := measurable_cycleTupleHeight measurable_markTerminalValue k
  let G (v : ℝ × (CycleTuple CycleMark k × DriverStreamState)) :=
    windowWeight F v.2.1 v.2.2 (b - v.1 - d v.2.1)
  have hG : Measurable G := by
    have hq : Measurable (fun v : ℝ × (CycleTuple CycleMark k × DriverStreamState) => v.2.1) :=
      measurable_fst.comp measurable_snd
    have hp : Measurable (fun v : ℝ × (CycleTuple CycleMark k × DriverStreamState) => v.2.2) :=
      measurable_snd.comp measurable_snd
    have hr : Measurable (fun v : ℝ × (CycleTuple CycleMark k × DriverStreamState) =>
        b - v.1 - d v.2.1) :=
      (measurable_const.sub measurable_fst).sub (hd.comp hq)
    exact (hF.comp (hq.prodMk (hp.prodMk hr))).ite
      ((measurableSet_le measurable_const hr).inter (measurableSet_lt hr (hh.comp hp))) measurable_const
  have hmap (n : ℕ) : MeasurePreserving
      (fun p => (driverStreamHeight n p, splitDriverStreamPrefix k (driverStreamResidual n p)))
      P ((convPow V n).prod (σ.prod P)) := by
    exact (preserving_prod_map (MeasurePreserving.id (convPow V n)) hk).comp
      (measurePreserving_driverStreamHeight_residual hy hdrift n)
  have hw (n : ℕ) : Measurable (streamWindowReward k n F b) := hG.comp (hmap n).measurable
  have hterm (n : ℕ) :
      (∫⁻ p, streamWindowReward k n F b p ∂P) =
        ∫⁻ q, ∫⁻ u, ∫⁻ p, windowWeight F q p (b - u - d q) ∂P ∂convPow V n ∂σ := by
    calc
      _ = ∫⁻ v, G v ∂(convPow V n).prod (σ.prod P) := by
        change (∫⁻ p, G (driverStreamHeight n p,
          splitDriverStreamPrefix k (driverStreamResidual n p)) ∂P) = _
        rw [← (hmap n).map_eq]
        exact (lintegral_map hG (hmap n).measurable).symm
      _ = ∫⁻ u, ∫⁻ q, ∫⁻ p, G (u, q, p) ∂P ∂σ ∂convPow V n := by
        rw [lintegral_prod _ hG.aemeasurable]
        apply lintegral_congr
        intro u
        exact lintegral_prod _ (hG.comp measurable_prodMk_left).aemeasurable
      _ = _ := by
        have h : Measurable (fun v : (ℝ × CycleTuple CycleMark k) × DriverStreamState =>
            G (v.1.1, v.1.2, v.2)) := hG.comp (by fun_prop)
        exact lintegral_lintegral_swap (h.lintegral_prod_right' (ν := P)).aemeasurable
  change (∫⁻ p, ∑' n, streamWindowReward k n F b p ∂P) = _
  rw [lintegral_tsum (fun n => (hw n).aemeasurable)]
  simp_rw [hterm]
  have hqr : Measurable (fun v : (CycleTuple CycleMark k × ℝ) × DriverStreamState =>
      G (v.1.2, v.1.1, v.2)) := hG.comp (by fun_prop)
  rw [← lintegral_tsum (fun n => ((hqr.lintegral_prod_right' (ν := P)).lintegral_prod_right'
    (ν := convPow V n)).aemeasurable)]
  apply lintegral_congr
  intro q
  rw [renewalMeasure, lintegral_sum_measure]


/-- If the retained window starts too high, its complete retained cycles
must have total height below the gap to the observation level. The
height-tail occupation identity bounds this error uniformly in that level. -/
theorem lintegral_tsum_streamWindowReward_high_start_le {c c' : Characteristics} {ωp : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) (k : ℕ) (b L : ℝ) :
    let P := (μ.map (N4.driverPath hy)).prod (triggerStreamLaw (expMeasure 1))
    let F (v : CycleTuple CycleMark k × (DriverStreamState × ℝ)) : ℝ≥0∞ :=
      if cycleTupleHeight markTerminalValue k v.1 + v.2.2 < L then 1 else 0
    (∫⁻ p, ∑' n, streamWindowReward k n F b p ∂P) ≤
      convPow (renewalStepLaw μ y) k (Iio L) := by
  dsimp only
  let _ := hy.isProbabilityMeasure
  let ν := expMeasure 1
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let D := μ.map (N4.driverPath hy)
  let M := (μ.prod ν).map (fun p : Ω × ℝ => passageMark p.2 (y p.1))
  let P := D.prod (triggerStreamLaw ν)
  let σ := cycleTupleLaw M k
  let d := cycleTupleHeight markTerminalValue k
  let V := renewalStepLaw μ y
  let _ : IsProbabilityMeasure D :=
    (Measure.isProbabilityMeasure_map_iff (N4.measurable_driverPath hy).aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_passageMark_dloc measurable_snd
        ((N4.measurable_driverPath hy).comp measurable_fst)).aemeasurable).2 inferInstance
  obtain ⟨hν, hpos, _⟩ := renewalStepLaw_properties hc hs hy hlat
  let _ : IsProbabilityMeasure V := hν
  let F (v : CycleTuple CycleMark k × (DriverStreamState × ℝ)) : ℝ≥0∞ :=
    if d v.1 + v.2.2 < L then 1 else 0
  have hd := measurable_cycleTupleHeight measurable_markTerminalValue k
  have hF : Measurable F := measurable_const.ite
    (measurableSet_lt ((hd.comp measurable_fst).add (measurable_snd.comp measurable_snd))
      measurable_const) measurable_const
  have hdrift := shifted_driver_tendsto_atTop hc hs hy
  have hh : Measurable (driverStreamHeight 1) :=
    (measurePreserving_driverStreamHeight_residual hy hdrift 1).measurable.fst
  have hmap : P.map (driverStreamHeight 1) = V := by
    rw [map_driverStreamHeight hy hdrift, BGW.Probability.convPow_succ,
      BGW.Probability.convPow_zero, Measure.dirac_zero_conv]
  have htag (r : ℝ) : (∫⁻ p, if 0 ≤ r ∧ r < driverStreamHeight 1 p then 1 else 0 ∂P) =
      ageTail V r := by
    by_cases hr : 0 ≤ r
    · simp only [hr, true_and, ageTail, ite_true]
      rw [← hmap, Measure.map_apply hh measurableSet_Ioi, ← setLIntegral_one,
        ← lintegral_indicator (hh measurableSet_Ioi)]
      rfl
    · simp [hr, ageTail]
  change (∫⁻ p, ∑' n, streamWindowReward k n F b p ∂P) ≤ convPow V k (Iio L)
  rw [lintegral_tsum_streamWindowReward hy hdrift k hF b]
  have hq (q : CycleTuple CycleMark k) :
      (∫⁻ u, ∫⁻ p, windowWeight F q p (b - u - d q) ∂P ∂renewalMeasure V) ≤
        (d ⁻¹' Iio L).indicator (fun _ => (1 : ℝ≥0∞)) q := by
    by_cases h : d q < L
    · rw [indicator_of_mem (show q ∈ d ⁻¹' Iio L from h)]
      calc
        _ ≤ ∫⁻ u, ageTail V (b - u - d q) ∂renewalMeasure V := by
          apply lintegral_mono
          intro u
          change (∫⁻ p, windowWeight F q p (b - u - d q) ∂P) ≤ ageTail V (b - u - d q)
          rw [← htag (b - u - d q)]
          apply lintegral_mono
          intro p
          change windowWeight F q p (b - u - d q) ≤
            (if 0 ≤ b - u - d q ∧ b - u - d q < driverStreamHeight 1 p then 1 else 0)
          unfold windowWeight F
          split_ifs <;> simp
        _ ≤ 1 := by
          simp_rw [show ∀ u : ℝ, b - u - d q = (b - d q) - u from fun u => by ring,
            lintegral_ageTail_renewalMeasure V hpos]
          split_ifs <;> simp
    · rw [indicator_of_notMem (show q ∉ d ⁻¹' Iio L from h)]
      have hz (u : ℝ) (p : DriverStreamState) : windowWeight F q p (b - u - d q) = 0 := by
        unfold windowWeight F
        split_ifs with h₁ h₂
        · exact False.elim (h ((le_add_of_nonneg_right h₁.1).trans_lt h₂))
        · rfl
        · rfl
      simp only [hz, lintegral_zero, le_refl]
  refine (lintegral_mono hq).trans_eq ?_
  rw [lintegral_indicator (hd measurableSet_Iio), setLIntegral_one,
    ← Measure.map_apply hd measurableSet_Iio, map_cycleTupleHeight M measurable_markTerminalValue,
    map_markTerminalValue_cycleLaw hy]


open Classical in
/-- The window after crossing is defined by the eligible crossing index.
The default value is zero for a level below the first retained window or
when there is no crossing. -/
@[expose] noncomputable def selectedStreamWindowReward (k : ℕ)
    (F : CycleTuple CycleMark k × (DriverStreamState × ℝ) → ℝ≥0∞)
    (b : ℝ) (p : DriverStreamState) : ℝ≥0∞ :=
  if h : ∃ n, driverStreamHeight (n + k) p ≤ b ∧ b < driverStreamHeight (n + k + 1) p then
    streamWindowReward k (Nat.find h) F b p else 0

/-- On one coupled driver and trigger stream, the expectation at its selected
crossing index is the marked renewal occupation. -/
theorem lintegral_selectedStreamWindowReward {c c' : Characteristics} {ωp : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) (k : ℕ)
    {F : CycleTuple CycleMark k × (DriverStreamState × ℝ) → ℝ≥0∞} (hF : Measurable F) (b : ℝ) :
    let ν := expMeasure 1
    let P := (μ.map (N4.driverPath hy)).prod (triggerStreamLaw ν)
    let M := (μ.prod ν).map (fun p : Ω × ℝ => passageMark p.2 (y p.1))
    let σ := cycleTupleLaw M k
    let d := cycleTupleHeight markTerminalValue k
    (∫⁻ p, selectedStreamWindowReward k F b p ∂P) =
      ∫⁻ q, ∫⁻ u, ∫⁻ p, windowWeight F q p (b - u - d q) ∂P
        ∂renewalMeasure (renewalStepLaw μ y) ∂σ := by
  dsimp only
  refine (lintegral_congr_ae ?_).trans
    (lintegral_tsum_streamWindowReward hy (shifted_driver_tendsto_atTop hc hs hy) k hF b)
  filter_upwards [ae_monotone_driverStreamHeight hc hs hy hlat] with p hp
  exact (tsum_streamWindowReward_eq_selected k F b p hp).symm


/-- Bounded marked-window tests with one-sided age limits converge on the
actual selected stream window to the normalized age occupation. -/
theorem tendsto_selectedStreamWindowReward {c c' : Characteristics} {ωp : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) (k : ℕ)
    {F : CycleTuple CycleMark k × (DriverStreamState × ℝ) → ℝ} (hF : Measurable F)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ p, F p ∈ Icc 0 C)
    (hreg :
      let ν := expMeasure 1
      let P := (μ.map (N4.driverPath hy)).prod (triggerStreamLaw ν)
      let M := (μ.prod ν).map (fun p : Ω × ℝ => passageMark p.2 (y p.1))
      ∀ᵐ q ∂cycleTupleLaw M k, ∀ b : ℝ, ∀ᵐ a ∂P,
        (∃ L, Tendsto (fun r => F (q, (a, r))) (𝓝[<] b) (𝓝 L)) ∧
          ∃ R, Tendsto (fun r => F (q, (a, r))) (𝓝[>] b) (𝓝 R)) :
    let ν := expMeasure 1
    let P := (μ.map (N4.driverPath hy)).prod (triggerStreamLaw ν)
    let M := (μ.prod ν).map (fun p : Ω × ℝ => passageMark p.2 (y p.1))
    let σ := cycleTupleLaw M k
    let K (q : CycleTuple CycleMark k) := cycleAgeKernel P (driverStreamHeight 1) (fun p => F (q, p))
    Tendsto (fun b => (∫⁻ p, selectedStreamWindowReward k (ENNReal.ofReal ∘ F) b p ∂P).toReal)
      atTop (𝓝 (∫ q, (∫ u, u ∂renewalStepLaw μ y)⁻¹ * (∫ r in Ioi 0, K q r) ∂σ)) := by
  dsimp only at hreg ⊢
  let _ := hy.isProbabilityMeasure
  let ν := expMeasure 1
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let D := μ.map (N4.driverPath hy)
  let M := (μ.prod ν).map (fun p : Ω × ℝ => passageMark p.2 (y p.1))
  let P := D.prod (triggerStreamLaw ν)
  let σ := cycleTupleLaw M k
  let d := cycleTupleHeight markTerminalValue k
  let H := driverStreamHeight 1
  let V := renewalStepLaw μ y
  let U := renewalMeasure V
  let _ : IsProbabilityMeasure D :=
    (Measure.isProbabilityMeasure_map_iff (N4.measurable_driverPath hy).aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_passageMark_dloc measurable_snd
        ((N4.measurable_driverPath hy).comp measurable_fst)).aemeasurable).2 inferInstance
  obtain ⟨hν, hpos, hnlat⟩ := renewalStepLaw_properties hc hs hy hlat
  let _ : IsProbabilityMeasure V := hν
  let _ : SFinite U := by
    change SFinite (Measure.sum (convPow V))
    have (n : ℕ) : IsProbabilityMeasure (convPow V n) := by
      induction n with
      | zero => rw [BGW.Probability.convPow_zero]; infer_instance
      | succ n ih => rw [BGW.Probability.convPow_succ]; infer_instance
    infer_instance
  have hdrift := shifted_driver_tendsto_atTop hc hs hy
  have hH : Measurable H := (measurePreserving_driverStreamHeight_residual hy hdrift 1).measurable.fst
  have hmap : P.map H = V := by
    change P.map (driverStreamHeight 1) = V
    rw [map_driverStreamHeight hy hdrift, BGW.Probability.convPow_succ,
      BGW.Probability.convPow_zero, Measure.dirac_zero_conv]
  have hpos' : ∀ᵐ h ∂V, 0 < h := hpos
  have hint := integrable_renewalStepLaw hc hs hy
  have hm : 0 < ∫ h, h ∂V := by
    refine (integral_pos_iff_support_of_nonneg_ae (hpos'.mono fun _ hh => hh.le) hint).mpr ?_
    have he := (prob_compl_eq_zero_iff measurableSet_Ioi).mp hpos
    have hsub : Ioi (0 : ℝ) ⊆ Function.support id := fun _ hh => ne_of_gt hh
    exact (show 0 < (1 : ℝ≥0∞) by norm_num).trans_le (he ▸ measure_mono hsub)
  have ht := tendsto_cycleWindow_renewalMeasure P σ hH
    (measurable_cycleTupleHeight measurable_markTerminalValue k) hF hC hbound hreg
    (hmap.symm ▸ hpos) (hmap.symm ▸ hnlat) (hmap.symm ▸ hint) (hmap.symm ▸ hm)
  rw [hmap] at ht
  apply ht.congr
  intro b
  rw [lintegral_selectedStreamWindowReward hc hs hy hlat k (ENNReal.measurable_ofReal.comp hF)]
  let W (v : (CycleTuple CycleMark k × ℝ) × DriverStreamState) :=
    windowWeight (ENNReal.ofReal ∘ F) v.1.1 v.2 (b - v.1.2 - d v.1.1)
  have hW : Measurable W := by
    have hq : Measurable (fun v : (CycleTuple CycleMark k × ℝ) × DriverStreamState => v.1.1) :=
      measurable_fst.comp measurable_fst
    have hr : Measurable (fun v : (CycleTuple CycleMark k × ℝ) × DriverStreamState =>
        b - v.1.2 - d v.1.1) :=
      (measurable_const.sub (measurable_snd.comp measurable_fst)).sub
        ((measurable_cycleTupleHeight measurable_markTerminalValue k).comp hq)
    exact (ENNReal.measurable_ofReal.comp (hF.comp (hq.prodMk (measurable_snd.prodMk hr)))).ite
      ((measurableSet_le measurable_const hr).inter
        (measurableSet_lt hr (hH.comp measurable_snd))) measurable_const
  have hK := hW.lintegral_prod_right' (ν := P)
  have hL := hK.lintegral_prod_right' (ν := U)
  have htag (r : ℝ) : (∫⁻ p, if 0 ≤ r ∧ r < H p then 1 else 0 ∂P) = ageTail V r := by
    by_cases hr : 0 ≤ r
    · simp only [hr, true_and, ageTail, ite_true]
      rw [← hmap, Measure.map_apply hH measurableSet_Ioi, ← setLIntegral_one,
        ← lintegral_indicator (hH measurableSet_Ioi)]
      rfl
    · simp [hr, ageTail]
  have hb (q : CycleTuple CycleMark k) (u : ℝ) :
      (∫⁻ p, W ((q, u), p) ∂P) ≤ ENNReal.ofReal C * ageTail V (b - u - d q) := by
    let B (p : DriverStreamState) : ℝ≥0∞ :=
      if 0 ≤ b - u - d q ∧ b - u - d q < H p then 1 else 0
    have h₀ : Measurable (fun _ : DriverStreamState => (0 : ℝ)) := measurable_const
    have hr : Measurable (fun _ : DriverStreamState => b - u - d q) := measurable_const
    have hB : Measurable B := measurable_const.ite
      ((measurableSet_le h₀ hr).inter (measurableSet_lt hr hH)) measurable_const
    rw [← htag (b - u - d q)]
    change _ ≤ ENNReal.ofReal C * ∫⁻ p, B p ∂P
    rw [← lintegral_const_mul _ hB]
    apply lintegral_mono
    intro p
    change windowWeight (ENNReal.ofReal ∘ F) q p (b - u - d q) ≤
      ENNReal.ofReal C * (if 0 ≤ b - u - d q ∧ b - u - d q < H p then 1 else 0)
    unfold windowWeight
    split_ifs
    · rw [mul_one]
      exact ENNReal.ofReal_le_ofReal (hbound _).2
    · simp
  have hb₁ (q : CycleTuple CycleMark k) : (∫⁻ u, ∫⁻ p, W ((q, u), p) ∂P ∂U) ≤
      ENNReal.ofReal C := by
    refine (lintegral_mono (hb q)).trans ?_
    have ha : Measurable (fun u : ℝ => ageTail V (b - u - d q)) :=
      (measurable_ageTail V).comp ((measurable_const.sub measurable_id).sub measurable_const)
    rw [lintegral_const_mul _ ha]
    simp_rw [show ∀ u : ℝ, b - u - d q = (b - d q) - u from fun u => by ring]
    change ENNReal.ofReal C * (∫⁻ u, ageTail V ((b - d q) - u) ∂renewalMeasure V) ≤ _
    rw [lintegral_ageTail_renewalMeasure V hpos]
    split_ifs <;> simp
  change _ = (∫⁻ q, ∫⁻ u, ∫⁻ p, W ((q, u), p) ∂P ∂U ∂σ).toReal
  rw [← integral_toReal hL.aemeasurable
    (ae_of_all _ fun q => (hb₁ q).trans_lt ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  apply ae_of_all
  intro q
  have hKq : Measurable (fun u => ∫⁻ p, W ((q, u), p) ∂P) :=
    hK.comp measurable_prodMk_left
  have hKfin : ∀ᵐ u ∂U, (∫⁻ p, W ((q, u), p) ∂P) < ⊤ :=
    ae_of_all _ fun u => (hb q u).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by
        unfold ageTail
        split_ifs <;> simp))
  change (∫ u, cycleAgeKernel P H (fun p => F (q, p)) (b - d q - u) ∂U) =
    (∫⁻ u, ∫⁻ p, W ((q, u), p) ∂P ∂U).toReal
  rw [← integral_toReal hKq.aemeasurable hKfin]
  apply integral_congr_ae
  apply ae_of_all
  intro u
  have hWqu : Measurable (fun p => W ((q, u), p)) := hW.comp measurable_prodMk_left
  have hWfin : ∀ᵐ p ∂P, W ((q, u), p) < ⊤ := ae_of_all _ fun p => by
    unfold W windowWeight
    split_ifs <;> simp
  change cycleAgeKernel P H (fun p => F (q, p)) (b - d q - u) =
    (∫⁻ p, W ((q, u), p) ∂P).toReal
  rw [← integral_toReal hWqu.aemeasurable hWfin]
  have he : b - d q - u = b - u - d q := by ring
  rw [he, cycleAgeKernel]
  apply integral_congr_ae
  apply ae_of_all
  intro p
  change (if 0 ≤ b - u - d q ∧ b - u - d q < H p then F (q, (p, b - u - d q)) else 0) =
    (windowWeight (ENNReal.ofReal ∘ F) q p (b - u - d q)).toReal
  change _ = (if 0 ≤ b - u - d q ∧ b - u - d q < H p then
    ENNReal.ofReal (F (q, (p, b - u - d q))) else 0).toReal
  split_ifs
  · exact (ENNReal.toReal_ofReal (hbound _).1).symm
  · simp


open Classical in
/-- The selected window starts at this absolute cycle index. If the level
was reached before enough cycles were available, the window starts at zero. -/
@[expose] noncomputable def selectedStreamWindowStart (k : ℕ) (b : ℝ)
    (p : DriverStreamState) : ℕ :=
  if h : ∃ n, driverStreamHeight (n + k) p ≤ b ∧ b < driverStreamHeight (n + k + 1) p then
    Nat.find h else 0

/-- After a fixed number of initial cycles, an eligible crossing exists
whenever the level is at least their total height and the heights diverge. -/
theorem exists_streamWindow_crossing (k : ℕ) {b : ℝ} {p : DriverStreamState}
    (hb : driverStreamHeight k p ≤ b)
    (hp : Tendsto (fun n => driverStreamHeight n p) atTop atTop) :
    ∃ n, driverStreamHeight (n + k) p ≤ b ∧ b < driverStreamHeight (n + k + 1) p := by
  classical
  have he : ∃ n, b < driverStreamHeight (n + k + 1) p := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hp.eventually_gt_atTop b)
    exact ⟨N, hN _ (by omega)⟩
  refine ⟨Nat.find he, ?_, Nat.find_spec he⟩
  by_contra! h
  have hn : 0 < Nat.find he := by
    by_contra! hz
    have hz' : Nat.find he = 0 := by omega
    exact hb.not_gt (by simpa only [hz', Nat.zero_add] using h)
  have hh : Nat.find he - 1 + k + 1 = Nat.find he + k := by omega
  exact Nat.find_min he (show Nat.find he - 1 < Nat.find he by omega) (hh ▸ h)

private theorem selectedStreamWindowReward_high_start (k : ℕ) (b L : ℝ) (hb : L ≤ b)
    (p : DriverStreamState) :
    let F (v : CycleTuple CycleMark k × (DriverStreamState × ℝ)) : ℝ≥0∞ :=
      if cycleTupleHeight markTerminalValue k v.1 + v.2.2 < L then 1 else 0
    selectedStreamWindowReward k F b p =
      if b - L < driverStreamHeight (selectedStreamWindowStart k b p) p then 1 else 0 := by
  classical
  dsimp only
  unfold selectedStreamWindowReward selectedStreamWindowStart
  by_cases h : ∃ n, driverStreamHeight (n + k) p ≤ b ∧ b < driverStreamHeight (n + k + 1) p
  · rw [dite_eq_left h, dite_eq_left h, streamWindowReward_eq, ite_eq_left (Nat.find_spec h)]
    have he : cycleTupleHeight markTerminalValue k
        (splitDriverStreamPrefix k (driverStreamResidual (Nat.find h) p)).1 +
          (b - driverStreamHeight (Nat.find h + k) p) =
        b - driverStreamHeight (Nat.find h) p := by
      rw [driverStreamHeight_add (Nat.find h) k p]
      change _ + (b - (driverStreamHeight (Nat.find h) p +
        cycleTupleHeight markTerminalValue k (splitDriverStreamPrefix k
          (driverStreamResidual (Nat.find h) p)).1)) = _
      ring
    have hh : b - driverStreamHeight (Nat.find h) p < L ↔
        b - L < driverStreamHeight (Nat.find h) p := by
      constructor <;> intro h' <;> linarith
    simp only [he, hh]
  · rw [dite_eq_right h, dite_eq_right h]
    change 0 = (if b - L < 0 then 1 else 0)
    simp [not_lt_of_ge (sub_nonneg.mpr hb)]

/-- The chance that the selected retained window starts too high is bounded
by the lower tail of the sum of its `k` retained heights. The bound is
uniform over observation levels beyond the fixed gap. -/
theorem measure_selectedStreamWindow_high_start_le {c c' : Characteristics} {ωp : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) (k : ℕ) {b L : ℝ} (hb : L ≤ b) :
    let P := (μ.map (N4.driverPath hy)).prod (triggerStreamLaw (expMeasure 1))
    P {p | b - L < driverStreamHeight (selectedStreamWindowStart k b p) p} ≤
      convPow (renewalStepLaw μ y) k (Iio L) := by
  classical
  dsimp only
  let P := (μ.map (N4.driverPath hy)).prod (triggerStreamLaw (expMeasure 1))
  let S : Set DriverStreamState := {p | b - L < driverStreamHeight (selectedStreamWindowStart k b p) p}
  -- The event is measurable as a countable union of its crossing-index events.
  let E (n : ℕ) : Set DriverStreamState :=
    {p | (driverStreamHeight (n + k) p ≤ b ∧ b < driverStreamHeight (n + k + 1) p) ∧
      b - L < driverStreamHeight n p}
  have hdrift := shifted_driver_tendsto_atTop hc hs hy
  have hm (n : ℕ) : Measurable (driverStreamHeight n) :=
    (measurePreserving_driverStreamHeight_residual hy hdrift n).measurable.fst
  have hE (n : ℕ) : MeasurableSet (E n) :=
    ((measurableSet_le (hm _) measurable_const).inter
      (measurableSet_lt measurable_const (hm _))).inter (measurableSet_lt measurable_const (hm _))
  have hS : S =ᵐ[P] ⋃ n, E n := by
    filter_upwards [ae_monotone_driverStreamHeight hc hs hy hlat] with p hp
    apply propext
    change p ∈ S ↔ p ∈ ⋃ n, E n
    constructor
    · intro h
      by_cases he : ∃ n, driverStreamHeight (n + k) p ≤ b ∧ b < driverStreamHeight (n + k + 1) p
      · have hb' : b - L < driverStreamHeight (Nat.find he) p := by
          simpa only [S, Set.mem_ofPred_eq, selectedStreamWindowStart, dite_eq_left he] using h
        exact mem_iUnion.mpr ⟨Nat.find he, Nat.find_spec he, hb'⟩
      · have hb' : b - L < 0 := by
          have h' : b - L < driverStreamHeight 0 p := by
            simpa only [S, Set.mem_ofPred_eq, selectedStreamWindowStart, dite_eq_right he] using h
          exact h' 
        exact (hb'.not_ge (sub_nonneg.mpr hb)).elim
    · intro h
      obtain ⟨n, hn, hh⟩ := mem_iUnion.mp h
      have he : ∃ m, driverStreamHeight (m + k) p ≤ b ∧ b < driverStreamHeight (m + k + 1) p := ⟨n, hn⟩
      have hfind : n = Nat.find he := by
        have hmin := Nat.find_min' he hn
        refine le_antisymm ?_ hmin
        by_contra! hlt
        exact (Nat.find_spec he).2.not_ge ((hp (by omega)).trans hn.1)
      change b - L < driverStreamHeight (selectedStreamWindowStart k b p) p
      rw [selectedStreamWindowStart, dite_eq_left he, ← hfind]
      exact hh
  let F (v : CycleTuple CycleMark k × (DriverStreamState × ℝ)) : ℝ≥0∞ :=
    if cycleTupleHeight markTerminalValue k v.1 + v.2.2 < L then 1 else 0
  have hh : P S = ∫⁻ p, selectedStreamWindowReward k F b p ∂P := by
    rw [measure_congr hS, ← setLIntegral_one, ← lintegral_indicator (MeasurableSet.iUnion hE)]
    apply lintegral_congr_ae
    filter_upwards [hS] with p hp
    rw [selectedStreamWindowReward_high_start k b L hb]
    have hI : p ∈ (⋃ n, E n) ↔ b - L < driverStreamHeight (selectedStreamWindowStart k b p) p := Iff.of_eq hp.symm
    rw [Set.indicator]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact (h₂ (hI.mp h₁)).elim
    · exact (h₁ (hI.mpr h₂)).elim
    · rfl
  change P S ≤ _
  rw [hh]
  refine (le_of_eq (lintegral_congr_ae ?_)).trans
    (lintegral_tsum_streamWindowReward_high_start_le hc hs hy hlat k b L)
  filter_upwards [ae_monotone_driverStreamHeight hc hs hy hlat] with p hp
  exact (tsum_streamWindowReward_eq_selected k F b p hp).symm

end GrowthFragmentationMartingales.N17
