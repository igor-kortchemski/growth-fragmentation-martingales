/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.WindowEligibility
public import GrowthFragmentationMartingales.Proofs.Entrance.SelectedClock
public import Mathlib.MeasureTheory.Measure.Portmanteau

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N17

private def windowEligible (k : ℕ) (b : ℝ) (p : DriverStreamState) : Prop :=
  ∃ n, driverStreamHeight (n + k) p ≤ b ∧ b < driverStreamHeight (n + k + 1) p

private noncomputable def selectedData (k : ℕ) (b : ℝ) (p : DriverStreamState) :
    CycleTuple CycleMark k × (DLoc × ℝ) :=
  let n := selectedStreamWindowStart k b p
  let v := splitDriverStreamPrefix k (driverStreamResidual n p)
  (v.1, v.2.1, b - driverStreamHeight (n + k) p)

private noncomputable def selectedClock (β x : ℝ) (k : ℕ) (p : DriverStreamState) : ℝ≥0 :=
  N5.eventTime (-β) x p.1.1
    (driverCycleCut p.1 p.2 (selectedStreamWindowStart k (-Real.log x) p))

private theorem measurable_by_index {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {j : A → ℕ} (hj : Measurable j) {F : ℕ → A → B} (hF : ∀ i, Measurable (F i)) :
    Measurable (fun p => F (j p) p) := by
  intro s hs
  have he : (fun p => F (j p) p) ⁻¹' s =
      ⋃ i, j ⁻¹' {i} ∩ (F i) ⁻¹' s := by ext p; simp [eq_comm]
  rw [he]
  exact MeasurableSet.iUnion fun i => (hj (measurableSet_singleton i)).inter (hF i hs)

private theorem measurable_driverCycleCut_fixed (n : ℕ) :
    Measurable (fun p : DriverStreamState => driverCycleCut p.1 p.2 n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
      let f (p : DriverStreamState) := DLoc.shift (driverCycleCut p.1 p.2 n) p.1
      have hf : Measurable f := DLoc.measurable_shift.comp (ih.prodMk measurable_fst)
      exact ih.add (ENNReal.measurable_toNNReal.comp (measurable_upperPassage
        ((measurable_pi_apply n).comp measurable_snd)
        (fun t => (DLoc.measurable_eval t).comp hf) (fun p => (f p).2)))

local instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one

section Driver

variable {c c' : Characteristics} {ωp β : ℝ}
  (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
  (hy : IsDriver c' y ζ μ)

include hc hs hy in
private theorem measurableSet_windowEligible (k : ℕ) (b : ℝ) :
    MeasurableSet {p | windowEligible k b p} := by
  simp only [windowEligible, Set.ofPred_exists]
  have hm (n : ℕ) : Measurable (driverStreamHeight n) :=
    (measurePreserving_driverStreamHeight_residual hy (shifted_driver_tendsto_atTop hc hs hy) n).measurable.fst
  exact MeasurableSet.iUnion fun n =>
    (measurableSet_le (hm _) measurable_const).inter (measurableSet_lt measurable_const (hm _))

include hc hs hy in
private theorem measurable_selectedData (k : ℕ) (b : ℝ) :
    Measurable (selectedData k b) := by
  have hd := shifted_driver_tendsto_atTop hc hs hy
  have hi : Measurable (fun p : DriverStreamState => selectedStreamWindowStart k b p) :=
    (measurable_selectedStreamWindowStart hc hs hy k).comp (measurable_const.prodMk measurable_id)
  refine measurable_by_index (F := fun n p =>
    let v := splitDriverStreamPrefix k (driverStreamResidual n p)
    (v.1, v.2.1, b - driverStreamHeight (n + k) p)) hi fun n => ?_
  have h := (measurePreserving_driverStreamHeight_residual hy hd n).measurable.snd
  have hv := (measurePreserving_splitDriverStreamPrefix hy hd (expMeasure 1) k).measurable.comp h
  exact hv.fst.prodMk ((hv.snd.fst).prodMk (measurable_const.sub
    (measurePreserving_driverStreamHeight_residual hy hd (n + k)).measurable.fst))

include hc hs hy in
private theorem measurable_selectedClock (β x : ℝ) (k : ℕ) :
    Measurable (selectedClock β x k) := by
  have hi : Measurable (fun p : DriverStreamState => selectedStreamWindowStart k (-Real.log x) p) :=
    (measurable_selectedStreamWindowStart hc hs hy k).comp (measurable_const.prodMk measurable_id)
  have ht := measurable_by_index hi measurable_driverCycleCut_fixed
  let f (p : DriverStreamState) := p.1
  have hm := PlanarMapsGrowthFragmentations.CellMeasurable.measurable_clock
    (fun p : DLoc => p.2) DLoc.measurable_eval β
  have he := hm.comp ((measurable_fst : Measurable f).prodMk ht)
  unfold selectedClock N5.eventTime
  rw [neg_neg]
  exact he.ennreal_toNNReal.div measurable_const

private theorem reward_eq_indicator (k : ℕ) (b : ℝ)
    (F : CycleTuple CycleMark k × (DLoc × ℝ) → ℝ) (p : DriverStreamState) :
    selectedStreamWindowReward k (fun q => ENNReal.ofReal (F (q.1, q.2.1.1, q.2.2))) b p =
      ({p | windowEligible k b p} : Set DriverStreamState).indicator
        (fun p => ENNReal.ofReal (F (selectedData k b p))) p := by
  classical
  let S : Set DriverStreamState := {p | windowEligible k b p}
  by_cases h : p ∈ S
  · have h' := h
    change ∃ n, driverStreamHeight (n + k) p ≤ b ∧ b < driverStreamHeight (n + k + 1) p at h'
    change _ = S.indicator _ p
    rw [indicator_of_mem h, selectedStreamWindowReward, dite_eq_left h',
      streamWindowReward_eq, ite_eq_left (Nat.find_spec h'), selectedData,
      selectedStreamWindowStart, dite_eq_left h']
    dsimp only
    have he := driverStreamResidual_add (Nat.find h') k p
    exact congrArg (fun r : DriverStreamState => ENNReal.ofReal (F
      ((splitDriverStreamPrefix k (driverStreamResidual (Nat.find h') p)).1, r.1,
        b - driverStreamHeight (Nat.find h' + k) p))) he
  · change _ = S.indicator _ p
    rw [indicator_of_notMem h, selectedStreamWindowReward, dite_eq_right (show ¬ ∃ n,
      driverStreamHeight (n + k) p ≤ b ∧ b < driverStreamHeight (n + k + 1) p from h)]


include hc hs hy in
private theorem reward_integral {k : ℕ} {F : CycleTuple CycleMark k × (DLoc × ℝ) → ℝ}
    (hF : Measurable F) (hn : ∀ q, 0 ≤ F q) (b : ℝ) (P : Measure DriverStreamState) :
    (∫⁻ p, selectedStreamWindowReward k
      (fun q => ENNReal.ofReal (F (q.1, q.2.1.1, q.2.2))) b p ∂P).toReal =
      ∫ p, ({p | windowEligible k b p} : Set DriverStreamState).indicator
        (fun p => F (selectedData k b p)) p ∂P := by
  let S : Set DriverStreamState := {p | windowEligible k b p}
  have hm := measurableSet_windowEligible hc hs hy k b
  simp_rw [reward_eq_indicator]
  let G := S.indicator (fun p => ENNReal.ofReal (F (selectedData k b p)))
  have hG : Measurable G :=
    ((hF.comp (measurable_selectedData hc hs hy k b)).ennreal_ofReal.indicator hm)
  have hfin : ∀ᵐ p ∂P, G p < ⊤ := ae_of_all _ fun p => by
    by_cases hp : p ∈ S
    · simp [G, indicator_of_mem hp]
    · simp [G, indicator_of_notMem hp]
  change (∫⁻ p, G p ∂P).toReal = _
  rw [← integral_toReal hG.aemeasurable hfin]
  apply integral_congr_ae
  apply ae_of_all
  intro p
  change (G p).toReal = S.indicator (fun p => F (selectedData k b p)) p
  by_cases hp : p ∈ S <;> simp only [G, hp, indicator, ite_true, ite_false, ENNReal.toReal_zero,
    ENNReal.toReal_ofReal (hn _)]

private theorem clip_lipschitz {j : ℕ} {g : (Fin j → ℝ) → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) {C : ℝ} (hC : ∀ v, g v ∈ Icc 0 C) (u v : Fin j → ℝ) :
    |g u - g v| ≤ max C (L : ℝ) * ∑ i, min 1 |u i - v i| := by
  let a (i : Fin j) := min 1 |u i - v i|
  have hn (i : Fin j) : 0 ≤ a i := le_min zero_le_one (abs_nonneg _)
  have hsum : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => hn i
  have hi (i : Fin j) : a i ≤ ∑ i, a i :=
    Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
  by_cases h : ∀ i, |u i - v i| ≤ 1
  · have hd : dist u v ≤ ∑ i, a i := (dist_pi_le_iff hsum).2 fun i => by
      rw [Real.dist_eq, ← min_eq_right (h i)]
      exact hi i
    exact (by simpa only [Real.dist_eq] using hg.dist_le_mul u v : _ ≤ (L : ℝ) * dist u v)
      |>.trans ((mul_le_mul_of_nonneg_left hd L.2).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hsum))
  · push Not at h
    obtain ⟨i, hi'⟩ := h
    have h1 : 1 ≤ ∑ i, a i := (min_eq_left hi'.le) ▸ hi i
    have hC0 := (hC u).1.trans (hC u).2
    have hb : |g u - g v| ≤ C := abs_le.mpr ⟨by linarith [(hC u).1, (hC v).2],
      by linarith [(hC u).2, (hC v).1]⟩
    exact hb.trans (by
      calc
        C ≤ max C (L : ℝ) := le_max_left _ _
        _ = max C (L : ℝ) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (hC0.trans (le_max_left _ _)))

private theorem centered_stream :
    ∀ᵐ p ∂(μ.map (N4.driverPath hy)).prod (triggerStreamLaw (expMeasure 1)), p.1.1 0 = 0 := by
  have ht := (DLoc.measurable_eval 0)
  have he : ∀ᵐ f ∂μ.map (N4.driverPath hy), f.1 0 = 0 :=
    (ae_map_iff (N4.measurable_driverPath hy).aemeasurable
      (measurableSet_eq_fun ht measurable_const)).2 (ae_of_all _ hy.zero)
  exact Measure.quasiMeasurePreserving_fst.ae he

include hc hs in
private theorem residual_stream_infinite (hβ : 0 < β) :
    ∀ᵐ p ∂(μ.map (N4.driverPath hy)).prod (triggerStreamLaw (expMeasure 1)),
      ∀ n : ℕ, lampertiTotal (-β) (driverStreamResidual n p).1.1 ⊤ = ⊤ := by
  let P := (μ.map (N4.driverPath hy)).prod (triggerStreamLaw (expMeasure 1))
  have hg : ∀ᵐ p ∂P, lampertiTotal (-β) p.1.1 ⊤ = ⊤ :=
    Measure.quasiMeasurePreserving_fst.ae (ae_infiniteClock_driverPathLaw hc hs hy hβ.le)
  apply ae_all_iff.mpr
  intro n
  let _ := hy.isProbabilityMeasure
  let _ : IsProbabilityMeasure (μ.map (N4.driverPath hy)) :=
    (Measure.isProbabilityMeasure_map_iff (N4.measurable_driverPath hy).aemeasurable).2 inferInstance
  have h := measurePreserving_splitDriverStreamPrefix hy (shifted_driver_tendsto_atTop hc hs hy)
    (expMeasure 1) n
  exact h.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae hg)

private noncomputable def testReward {k : ℕ} (P : Measure DriverStreamState)
    (F : CycleTuple CycleMark k × (DLoc × ℝ) → ℝ) (b : ℝ) : ℝ :=
  ∫ p, ({p | windowEligible k b p} : Set DriverStreamState).indicator
    (fun p => F (selectedData k b p)) p ∂P

include hc hs in
private theorem assembly_test {k : ℕ} {F : CycleTuple CycleMark k × (DLoc × ℝ) → ℝ}
    (hlat : ¬ IsLatticeProcess y μ) (hF : Measurable F) {C : ℝ} (hb : ∀ q, |F q| ≤ C) :
    let M := (μ.prod (expMeasure 1)).map (fun p : Ω × ℝ => passageMark p.2 (y p.1))
    (∫ q, (∫ p, F (q, N4.driverPath hy p.1.1, p.2) ∂equilibriumCycleLaw μ y) ∂cycleTupleLaw M k) =
      ∫ w, F (backwardWindowMarks y w.1 k, N4.driverPath hy w.2.1.1, w.2.2)
        ∂equilibriumAssemblyLaw μ y := by
  dsimp only
  let _ := hy.isProbabilityMeasure
  let ν := expMeasure 1
  let E := equilibriumCycleLaw μ y
  let M := (μ.prod ν).map (fun p : Ω × ℝ => passageMark p.2 (y p.1))
  let σ := cycleTupleLaw M k
  let _ : IsProbabilityMeasure E := (equilibriumCycleLaw_isProbability hc hs hy hlat).1
  let _ : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_passageMark_dloc measurable_snd
        ((N4.measurable_driverPath hy).comp measurable_fst)).aemeasurable).2 inferInstance
  let G (p : CycleTuple CycleMark k × ((Ω × ℝ) × ℝ)) :=
    F (p.1, N4.driverPath hy p.2.1.1, p.2.2)
  have hG : Measurable G := hF.comp (measurable_fst.prodMk
    (((N4.measurable_driverPath hy).comp (measurable_fst.comp
      (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd)))
  have hi : Integrable G (σ.prod E) :=
    (integrable_const C).mono' hG.aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]; exact hb _)
  have he := preserving_prod_map (measurePreserving_backwardWindowMarks hy k) (MeasurePreserving.id E)
  change (∫ q, (∫ p, G (q, p) ∂E) ∂σ) = ∫ w, G (backwardWindowMarks y w.1 k, w.2)
    ∂(Measure.infinitePi (fun _ : ℕ => μ.prod ν)).prod E
  rw [← integral_prod _ hi, ← he.map_eq]
  exact integral_map he.measurable.aemeasurable hG.aestronglyMeasurable

include hc hs in
private theorem selectedClock_small (hlat : ¬ IsLatticeProcess y μ) (hβ : 0 < β)
    {δ : ℝ≥0} (hδ : 0 < δ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    let P := (μ.map (N4.driverPath hy)).prod (triggerStreamLaw (expMeasure 1))
    ∃ K : ℕ, ∀ k ≥ K, ∀ᶠ x in 𝓝[>] (0 : ℝ), P {p | δ ≤ selectedClock β x k p} ≤ ε := by
  dsimp only
  obtain ⟨K, hK⟩ := eventually_small_selectedStreamWindow_clock hc hs hy hlat
    (neg_lt_zero.mpr hβ) hδ hε
  refine ⟨K, fun k hk => ?_⟩
  let ν := triggerStreamLaw (expMeasure 1)
  have h := Measure.map_prod_map μ ν (N4.measurable_driverPath hy) (measurable_id (α := ℕ → ℝ))
  rw [Measure.map_id] at h
  filter_upwards [hK k hk] with x hx
  rw [h, Measure.map_apply ((N4.measurable_driverPath hy).prodMap measurable_id)
    (measurableSet_le measurable_const (measurable_selectedClock hc hs hy β x k))]
  exact hx

include hc hs in
private theorem expectation_error (hβ : 0 < β) {j : ℕ} (s δ : Fin j → ℝ≥0)
    {d : ℝ≥0} (hdδ : ∀ i, d ≤ δ i) (hδs : ∀ i, δ i ≤ s i)
    {g : (Fin j → ℝ) → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    {C : ℝ} (hC : ∀ u, g u ∈ Icc 0 C) {x : ℝ} (hx : 0 < x) (k : ℕ) :
    let P := (μ.map (N4.driverPath hy)).prod (triggerStreamLaw (expMeasure 1))
    let b := -Real.log x
    let W (q : CycleTuple CycleMark k × (DLoc × ℝ)) := agedFiniteWindow β k q.1 q.2.1 q.2.2
    let F (q : CycleTuple CycleMark k × (DLoc × ℝ)) := g (fun i => W q (s i))
    let O (i : Fin j) (q : CycleTuple CycleMark k × (DLoc × ℝ)) :=
      windowOscillation (W q) (s i - δ i) (s i)
    |(∫ p, g (fun i => cellProcess (-β) x p.1.1 ⊤ (s i)) ∂P) - testReward P F b| ≤
      C * (P.real {p | ¬windowEligible k b p} + P.real {p | d ≤ selectedClock β x k p}) +
        max C (L : ℝ) * ∑ i, testReward P (O i) b := by
  dsimp only
  let _ := hy.isProbabilityMeasure
  let D := μ.map (N4.driverPath hy)
  let _ : IsProbabilityMeasure D :=
    (Measure.isProbabilityMeasure_map_iff (N4.measurable_driverPath hy).aemeasurable).2 inferInstance
  let P := D.prod (triggerStreamLaw (expMeasure 1))
  let b := -Real.log x
  let S : Set DriverStreamState := {p | windowEligible k b p}
  let T : Set DriverStreamState := {p | d ≤ selectedClock β x k p}
  let W (p : DriverStreamState) := agedFiniteWindow β k (selectedData k b p).1
    (selectedData k b p).2.1 (selectedData k b p).2.2
  let U (p : DriverStreamState) := g (fun i => cellProcess (-β) x p.1.1 ⊤ (s i))
  let V := S.indicator (fun p => g (fun i => W p (s i)))
  let O (i : Fin j) := S.indicator (fun p => windowOscillation (W p) (s i - δ i) (s i))
  let M := max C (L : ℝ)
  have hC0 := (hC (fun _ => 0)).1.trans (hC (fun _ => 0)).2
  have hm := measurableSet_windowEligible hc hs hy k b
  have hmT : MeasurableSet T :=
    measurableSet_le measurable_const (measurable_selectedClock hc hs hy β x k)
  have hw (t : ℝ≥0) : Measurable (fun p => W p t) :=
    (measurable_agedFiniteWindow β k t).comp (measurable_selectedData hc hs hy k b)
  have hu : Measurable U := hg.continuous.measurable.comp (measurable_pi_iff.mpr fun i =>
    measurable_cellProcess_top measurable_fst measurable_const (fun _ => hx) measurable_const _)
  have hv : Measurable V := (hg.continuous.measurable.comp (measurable_pi_iff.mpr fun i => hw (s i))).indicator hm
  have ho (i : Fin j) : Measurable (O i) :=
    (measurable_windowOscillation hw _ _).indicator hm
  have hvb (p : DriverStreamState) : V p ∈ Icc 0 C := by
    by_cases h : p ∈ S
    · simpa only [V, indicator_of_mem h] using hC (fun i => W p (s i))
    · simpa only [V, indicator_of_notMem h] using (show (0 : ℝ) ∈ Icc 0 C from ⟨le_rfl, hC0⟩)
  have hob (i : Fin j) (p : DriverStreamState) : O i p ∈ Icc 0 1 := by
    by_cases h : p ∈ S
    · simpa only [O, indicator_of_mem h] using windowOscillation_bounds (W p) (s i - δ i) (s i)
    · simpa only [O, indicator_of_notMem h] using (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
  have hint {f : DriverStreamState → ℝ} {a : ℝ} (hmf : Measurable f)
      (hf : ∀ p, f p ∈ Icc 0 a) : Integrable f P :=
    (integrable_const a).mono' hmf.aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (hf p).1]; exact (hf p).2)
  have iu := hint hu (fun _ => hC _)
  have iv := hint hv hvb
  have io (i : Fin j) := hint (ho i) (hob i)
  have hi₁ : Integrable (Sᶜ.indicator (fun _ => C)) P := (integrable_const C).indicator hm.compl
  have hi₂ : Integrable (T.indicator (fun _ => C)) P := (integrable_const C).indicator hmT
  have hr : ∀ᵐ p ∂P, |U p - V p| ≤
      Sᶜ.indicator (fun _ => C) p + T.indicator (fun _ => C) p + M * ∑ i, O i p := by
    filter_upwards [centered_stream hy, residual_stream_infinite hc hs hy hβ] with p hp hf
    have hgcap : |U p - V p| ≤ C :=
      abs_le.mpr ⟨by linarith [(hC (fun i => cellProcess (-β) x p.1.1 ⊤ (s i))).1, (hvb p).2],
        by linarith [(hC (fun i => cellProcess (-β) x p.1.1 ⊤ (s i))).2, (hvb p).1]⟩
    have hnon : 0 ≤ M * ∑ i, O i p := mul_nonneg (hC0.trans (le_max_left _ _))
      (Finset.sum_nonneg fun i _ => (hob i p).1)
    by_cases hS : p ∈ S
    · by_cases hT : p ∈ T
      · rw [indicator_of_mem hT, indicator_of_notMem (show p ∉ Sᶜ from not_not_intro hS), zero_add]
        exact hgcap.trans (le_add_of_nonneg_right hnon)
      · rw [indicator_of_notMem hT, indicator_of_notMem (show p ∉ Sᶜ from not_not_intro hS),
          zero_add, zero_add]
        dsimp only [V]
        rw [indicator_of_mem hS]
        refine (clip_lipschitz hg hC _ _).trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => ?_) (hC0.trans (le_max_left _ _)))
        dsimp only [O]
        rw [indicator_of_mem hS]
        let n := selectedStreamWindowStart k b p
        have hcut : N5.eventTime (-β) x p.1.1 (driverCycleCut p.1 p.2 n) ≤ δ i :=
          (le_of_lt (lt_of_not_ge hT)).trans (hdδ i)
        have hex : Real.exp (-b) = x := by simp [b, Real.exp_log hx]
        have he := min_abs_sub_original_agedFiniteWindow_le b n k p hp (hδs i)
          (hex.symm ▸ hcut) (hf (n + k))
        dsimp only at he
        rw [hex] at he
        exact he
    · rw [indicator_of_mem hS]
      have ht : 0 ≤ T.indicator (fun _ => C) p := by
        by_cases h : p ∈ T <;> simp [h, hC0]
      exact hgcap.trans (le_add_of_nonneg_right ht |>.trans (le_add_of_nonneg_right hnon))
  change |(∫ p, U p ∂P) - ∫ p, V p ∂P| ≤ _
  rw [← integral_sub iu iv]
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae (iu.sub iv).abs
    ((hi₁.add hi₂).add ((integrable_finsetSum _ fun i _ => io i).const_mul M)) hr).trans_eq ?_)
  change (∫ p, (Sᶜ.indicator (fun _ => C) p + T.indicator (fun _ => C) p) +
    M * ∑ i, O i p ∂P) = _
  have hab : Integrable (fun p => Sᶜ.indicator (fun _ => C) p + T.indicator (fun _ => C) p) P :=
    hi₁.add hi₂
  have hv : Integrable (fun p => M * ∑ i, O i p) P :=
    (integrable_finsetSum Finset.univ fun i _ => io i).const_mul M
  rw [integral_add hab hv, integral_add hi₁ hi₂, integral_indicator hm.compl,
    integral_indicator hmT, integral_const_mul, integral_finsetSum Finset.univ fun i _ => io i]
  simp only [setIntegral_const, smul_eq_mul]
  have hO (i : Fin j) : (∫ p, O i p ∂P) =
      testReward P (fun q => windowOscillation (agedFiniteWindow β k q.1 q.2.1 q.2.2)
        (s i - δ i) (s i)) b := rfl
  simp_rw [hO]
  change P.real Sᶜ * C + P.real T * C + _ = C * (P.real Sᶜ + P.real T) + _
  ring


include hc hs in
/-- The window, clock and eligibility estimates give convergence of bounded
Lipschitz observations at strictly positive times. -/
theorem tendsto_positive_lipschitz_observations
    (hlat : ¬ IsLatticeProcess y μ) (hβ : 0 < β)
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
    {j : ℕ} (s : Fin j → ℝ≥0) (hpos : ∀ i, 0 < s i)
    {g : (Fin j → ℝ) → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    {C : ℝ} (hC : ∀ u, g u ∈ Icc 0 C) :
    Tendsto (fun x => ∫ w, g (fun i => cellProcess (-β) x (y w) ⊤ (s i)) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ w, g (fun i => Z w (s i)) ∂(equilibriumAssemblyLaw μ y).comap
        (Subtype.val : B → _))) := by
  let _ := hy.isProbabilityMeasure
  let ν := triggerStreamLaw (expMeasure 1)
  let D := μ.map (N4.driverPath hy)
  let P := D.prod ν
  let A := equilibriumAssemblyLaw μ y
  let ρ := A.comap (Subtype.val : B → EquilibriumAssemblySample Ω)
  let M := max C (L : ℝ)
  let W (k : ℕ) (q : CycleTuple CycleMark k × (DLoc × ℝ)) :=
    agedFiniteWindow β k q.1 q.2.1 q.2.2
  let F (k : ℕ) (q : CycleTuple CycleMark k × (DLoc × ℝ)) := g (fun i => W k q (s i))
  let I (k : ℕ) := ∫ w, g (fun i => W k (backwardWindowMarks y w.1 k,
    N4.driverPath hy w.2.1.1, w.2.2) (s i)) ∂A
  let J := ∫ w, g (fun i => Z w (s i)) ∂ρ
  have hC0 := (hC (fun _ => 0)).1.trans (hC (fun _ => 0)).2
  have hM : 0 ≤ M := hC0.trans (le_max_left _ _)
  have hCl (u : Fin j → ℝ) : |g u| ≤ C := by
    rw [abs_of_nonneg (hC u).1]
    exact (hC u).2
  have hI : Tendsto I atTop (𝓝 J) :=
    tendsto_integral_equilibriumWindow_observations hc hs hy hlat hβ hB hB₁ hcad hZ s hpos
      hg.continuous hCl
  have hlog : Tendsto (fun x : ℝ => -Real.log x) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hR (k : ℕ) : Tendsto (fun x => testReward P (F k) (-Real.log x)) (𝓝[>] 0) (𝓝 (I k)) := by
    have hm : Measurable (F k) := hg.continuous.measurable.comp
      (measurable_pi_iff.mpr fun i => measurable_agedFiniteWindow β k (s i))
    have ht := tendsto_agedFiniteWindow_observations hc hs hy hlat hβ k s hg.continuous hC0 hC
    dsimp only at ht
    rw [assembly_test hc hs hy hlat hm (fun q => hCl _)] at ht
    exact (ht.comp hlog).congr fun x => reward_integral hc hs hy hm (fun q => (hC _).1) _ P
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let e := ε / (4 * (C + M * j + 1))
  have hden : 0 < C + M * j + 1 := by positivity
  have he : 0 < e := by dsimp [e]; positivity
  have heq : e * (C + M * j + 1) = ε / 4 := by
    dsimp [e]
    field_simp
  have hb (i : Fin j) := exists_equilibriumWindow_small_oscillation hc hs hy hlat hβ
    hB hB₁ hmZ hcad hZ (hpos i) he
  choose δ hδ hδs hosc using hb
  let S : Finset ℝ≥0 := insert 1 (Finset.univ.image δ)
  have hnS : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let d := S.min' hnS
  have hd : 0 < d := by
    have hh := S.min'_mem hnS
    change d ∈ insert 1 (Finset.univ.image δ) at hh
    rcases Finset.mem_insert.mp hh with h | h
    · simpa only [h] using (zero_lt_one : (0 : ℝ≥0) < 1)
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      rw [← hi]
      exact hδ i
  have hdδ (i : Fin j) : d ≤ δ i :=
    Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem δ (Finset.mem_univ _)))
  obtain ⟨K, hK⟩ := selectedClock_small hc hs hy hlat hβ hd (ENNReal.ofReal_pos.mpr he)
  have hN : ∀ᶠ k in atTop, ∀ i, (∫ w, windowOscillation
      (W k (backwardWindowMarks y w.1 k, N4.driverPath hy w.2.1.1, w.2.2))
      (s i - δ i) (s i) ∂A) ≤ e :=
    eventually_all.mpr hosc
  obtain ⟨k, hk, hkO, hkI⟩ := ((eventually_ge_atTop K).and
    (hN.and (hI.eventually (Metric.ball_mem_nhds J (show 0 < ε / 4 by positivity))))).exists
  let O (i : Fin j) (q : CycleTuple CycleMark k × (DLoc × ℝ)) :=
    windowOscillation (W k q) (s i - δ i) (s i)
  have hO (i : Fin j) : ∀ᶠ x in 𝓝[>] (0 : ℝ), testReward P (O i) (-Real.log x) < 2 * e := by
    have hm : Measurable (O i) := measurable_windowOscillation (measurable_agedFiniteWindow β k) _ _
    have ht := tendsto_agedFiniteWindow_oscillation hc hs hy hlat hβ k
      (tsub_lt_self (hpos i) (hδ i))
    dsimp only at ht
    rw [assembly_test hc hs hy hlat hm (fun q => by
      rw [abs_of_nonneg (windowOscillation_bounds _ _ _).1]
      exact (windowOscillation_bounds _ _ _).2)] at ht
    have hs' := (ht.comp hlog).congr
      (fun x => reward_integral hc hs hy hm (fun q => (windowOscillation_bounds _ _ _).1) _ P)
    exact hs'.eventually (Iio_mem_nhds ((hkO i).trans_lt (by linarith)))
  have hmiss : ∀ᶠ x in 𝓝[>] (0 : ℝ), P {p | ¬windowEligible k (-Real.log x) p} <
      ENNReal.ofReal e :=
    ((tendsto_measure_no_eligible_window hc hs hy hlat k).comp hlog).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr he))
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hmiss, hK k hk,
    eventually_all.mpr hO, (hR k).eventually (Metric.ball_mem_nhds (I k) (show 0 < ε / 4 by positivity))]
    with x hx hmissx hclockx hOx hRx
  have hreal {S : Set DriverStreamState} (h : P S ≤ ENNReal.ofReal e) : P.real S ≤ e :=
    ENNReal.toReal_le_of_le_ofReal he.le h
  have herror := expectation_error hc hs hy hβ s δ hdδ (fun i => (hδs i).le) hg hC hx k
  dsimp only at herror
  have hsum : (∑ i, testReward P (O i) (-Real.log x)) ≤ (j : ℝ) * (2 * e) := by
    exact (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hOx i).le).trans_eq (by simp)
  have hmapping : (∫ p : DriverStreamState, g (fun i => cellProcess (-β) x p.1.1 ⊤ (s i)) ∂P) =
      ∫ w, g (fun i => cellProcess (-β) x (y w) ⊤ (s i)) ∂μ := by
    let G (f : DLoc) := g (fun i => cellProcess (-β) x f.1 ⊤ (s i))
    have hG : Measurable G := hg.continuous.measurable.comp (measurable_pi_iff.mpr fun i =>
      measurable_cellProcess_top measurable_id measurable_const (fun _ => hx) measurable_const _)
    change (∫ p, G p.1 ∂D.prod ν) = _
    rw [← integral_map measurable_fst.aemeasurable hG.aestronglyMeasurable,
      Measure.map_fst_prod, measure_univ, one_smul,
      integral_map (N4.measurable_driverPath hy).aemeasurable hG.aestronglyMeasurable]
    rfl
  change dist _ J < ε
  rw [← hmapping, Real.dist_eq]
  have hcomp : |(∫ p : DriverStreamState, g (fun i => cellProcess (-β) x p.1.1 ⊤ (s i)) ∂P) -
      testReward P (F k) (-Real.log x)| ≤ ε / 2 := by
    refine herror.trans ?_
    have hcl := hreal hclockx
    have hmi := hreal hmissx.le
    have hh := add_le_add (mul_le_mul_of_nonneg_left (add_le_add hmi hcl) hC0)
      (mul_le_mul_of_nonneg_left hsum hM)
    refine hh.trans ?_
    have hε' : 0 ≤ 2 * e := by positivity
    have heq' : (2 * e) * (C + M * (j : ℝ) + 1) = ε / 2 := by
      rw [mul_assoc, heq]
      ring
    change C * (e + e) + M * ((j : ℝ) * (2 * e)) ≤ ε / 2
    calc
      _ = (2 * e) * (C + M * (j : ℝ) + 1) - 2 * e := by ring
      _ = ε / 2 - 2 * e := by rw [heq']
      _ ≤ _ := sub_le_self _ hε'
  have hr' : |testReward P (F k) (-Real.log x) - I k| < ε / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using hRx
  have hi' : |I k - J| < ε / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using hkI
  let Q := ∫ p : DriverStreamState, g (fun i => cellProcess (-β) x p.1.1 ⊤ (s i)) ∂P
  let R := testReward P (F k) (-Real.log x)
  change |Q - J| < ε
  calc
    |Q - J| ≤ |Q - R| + |R - J| := abs_sub_le _ _ _
    _ ≤ |Q - R| + (|R - I k| + |I k - J|) :=
      add_le_add_right (abs_sub_le _ _ _) _
    _ < ε := by linarith

include hc hs in
/-- The window comparison gives all bounded continuous finite-dimensional
tests, including tests with observations at time zero. -/
theorem tendsto_entrance_observations
    (hlat : ¬ IsLatticeProcess y μ) (hβ : 0 < β)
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
    (hZ0 : ∀ w, Z w 0 = 0)
    (j : ℕ) (s : Fin j → ℝ≥0) (g : (Fin j → ℝ) → ℝ) (hg : Continuous g)
    (hgb : ∃ C, ∀ u, |g u| ≤ C) :
    Tendsto (fun x => ∫ w, g (fun i => cellProcess (-β) x (y w) (ζ w) (s i)) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ w, g (fun i => Z w (s i)) ∂(equilibriumAssemblyLaw μ y).comap
        (Subtype.val : B → _))) := by
  classical
  let _ := hy.isProbabilityMeasure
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
  -- Outside the positive-start domain use the fixed initial size one.
  let X (x : ℝ) (w : Ω) (i : Fin j) :=
    cellProcess (-β) (if 0 < x then x else 1) (y w) ⊤ (s i)
  let Y (w : B) (i : Fin j) := Z w (s i)
  have hmX (x : ℝ) : Measurable (X x) := measurable_pi_iff.mpr fun i =>
    measurable_cellProcess_top (N4.measurable_driverPath hy) measurable_const
      (fun _ => by split_ifs with h; exacts [h, zero_lt_one]) measurable_const (-β)
  have hmY : Measurable Y := measurable_pi_iff.mpr fun i => hmZ (s i)
  let U (x : ℝ) := ProbabilityMeasure.map (⟨μ, inferInstance⟩ : ProbabilityMeasure Ω) (X x)
  let V := ProbabilityMeasure.map (⟨ρ, inferInstance⟩ : ProbabilityMeasure B) Y
  have ht : Tendsto U (𝓝[>] 0) (𝓝 V) := by
    apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
    intro f hbounded hLip
    obtain ⟨C, hC⟩ := hbounded
    obtain ⟨L, hL⟩ := hLip
    let mask (v : Fin j → ℝ) (i : Fin j) := if s i = 0 then 0 else v i
    have hmask : LipschitzWith 1 mask := by
      apply LipschitzWith.of_dist_le_mul
      intro u v
      rw [NNReal.coe_one, one_mul]
      apply (dist_pi_le_iff dist_nonneg).2
      intro i
      by_cases h : s i = 0
      · simp [mask, h]
      · simpa only [mask, ite_eq_right h] using dist_le_pi_dist u v i
    let F (v : Fin j → ℝ) := f (mask v) - f 0 + C
    have hF : LipschitzWith L F := by
      apply LipschitzWith.of_dist_le_mul
      intro u v
      have hh := (hL.comp hmask).dist_le_mul u v
      rw [mul_one, Real.dist_eq] at hh
      rw [Real.dist_eq]
      convert hh using 2
      dsimp [F, Function.comp_def]
      ring
    have hFb (v : Fin j → ℝ) : F v ∈ Icc 0 (2 * C) := by
      have hh := abs_le.mp (by simpa only [Real.dist_eq] using hC (mask v) 0)
      exact ⟨by dsimp [F]; linarith [hh.1], by dsimp [F]; linarith [hh.2]⟩
    let s' (i : Fin j) := if s i = 0 then 1 else s i
    have hs' (i : Fin j) : 0 < s' i := by
      by_cases hi : s i = 0
      · simp [s', hi]
      · simpa only [s', ite_eq_right hi] using (pos_iff_ne_zero.mpr hi)
    have hpos := tendsto_positive_lipschitz_observations hc hs hy hlat hβ hB hB₁ hmZ hcad hZ s' hs' hF hFb
    have hme (x : ℝ) (hx : 0 < x) (w : Ω) :
        dist (X x w) (mask (fun i => cellProcess (-β) x (y w) ⊤ (s' i))) ≤ x := by
      apply (dist_pi_le_iff hx.le).2
      intro i
      by_cases hi : s i = 0
      · have hz := N5.cellProcess_eventTime (α := -β) (y := y w) (ζ := ⊤)
          (hy.cadlag w) hx (s := 0) ENNReal.coe_lt_top
        simp only [N5.eventTime_zero, hy.zero, Real.exp_zero, mul_one] at hz
        simp [X, mask, hi, hx, hz, abs_of_nonneg hx.le]
      · simp [X, mask, s', hi, hx, hx.le]
    have hZmask (w : B) : mask (fun i => Z w (s' i)) = Y w := by
      funext i
      by_cases hi : s i = 0 <;> simp [Y, mask, s', hi, hZ0]
    have hA (x : ℝ) : Integrable (fun w => f (X x w)) μ := by
      refine (integrable_const (C + |f 0|)).mono'
        (hL.continuous.measurable.comp (hmX x)).aestronglyMeasurable (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs]
      calc
        |f (X x w)| ≤ |f (X x w) - f 0| + |f 0| := by
          simpa only [sub_add_cancel] using abs_add_le (f (X x w) - f 0) (f 0)
        _ ≤ _ := add_le_add_left (by simpa only [Real.dist_eq] using hC (X x w) 0) _
    have hB (x : ℝ) (hx : 0 < x) : Integrable
        (fun w => F (fun i => cellProcess (-β) x (y w) ⊤ (s' i))) μ :=
      (integrable_const (2 * C)).mono'
        (hF.continuous.measurable.comp (measurable_pi_iff.mpr fun i =>
          measurable_cellProcess_top (N4.measurable_driverPath hy) measurable_const
            (fun _ => hx) measurable_const _)).aestronglyMeasurable
        (ae_of_all _ fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (hFb _).1]; exact (hFb _).2)
    let e := C - f 0
    have hdiff : Tendsto (fun x =>
        (∫ w, f (X x w) ∂μ) + e -
          ∫ w, F (fun i => cellProcess (-β) x (y w) ⊤ (s' i)) ∂μ)
        (𝓝[>] 0) (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      have hsmall : Tendsto (fun x : ℝ => (L : ℝ) * x) (𝓝[>] 0) (𝓝 0) := by
        have h_id : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
        simpa only [mul_zero] using h_id.const_mul (L : ℝ)
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
        hsmall.eventually (Iio_mem_nhds hε)] with x hx hεx
      have hsum : (∫ w, f (X x w) + e ∂μ) = (∫ w, f (X x w) ∂μ) + e := by
        rw [integral_add (hA x) (integrable_const e)]
        simp
      have hsub : (∫ w, (f (X x w) + e) -
          F (fun i => cellProcess (-β) x (y w) ⊤ (s' i)) ∂μ) =
          (∫ w, f (X x w) + e ∂μ) -
          ∫ w, F (fun i => cellProcess (-β) x (y w) ⊤ (s' i)) ∂μ :=
        integral_sub ((hA x).add (integrable_const e)) (hB x hx)
      rw [Real.dist_eq, sub_zero, ← hsum, ← hsub]
      refine abs_integral_le_integral_abs.trans_lt ?_
      calc
        _ ≤ ∫ _ : Ω, (L : ℝ) * x ∂μ := by
          apply integral_mono_of_nonneg
          · exact ae_of_all _ fun _ => abs_nonneg _
          · exact integrable_const _
          · apply ae_of_all
            intro w
            have hh := (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hme x hx w) L.2)
            rw [Real.dist_eq] at hh
            change |f (X x w) + e - (f (mask (fun i => cellProcess (-β) x (y w) ⊤ (s' i))) - f 0 + C)| ≤ _
            convert hh using 2
            dsimp [e]
            ring
        _ < _ := by simpa using hεx
    have hlim : Tendsto (fun x => ∫ w, f (X x w) ∂μ) (𝓝[>] 0) (𝓝 (∫ w, f (Y w) ∂ρ)) := by
      have hh := (hdiff.add hpos).sub_const e
      have hR : (∫ w, F (fun i => Z w (s' i)) ∂ρ) = (∫ w, f (Y w) ∂ρ) + e := by
        have hI : Integrable (fun w => f (Y w)) ρ := by
          refine (integrable_const (C + |f 0|)).mono'
            (hL.continuous.measurable.comp hmY).aestronglyMeasurable (ae_of_all _ fun w => ?_)
          rw [Real.norm_eq_abs]
          calc
            |f (Y w)| ≤ |f (Y w) - f 0| + |f 0| := by
              simpa only [sub_add_cancel] using abs_add_le (f (Y w) - f 0) (f 0)
            _ ≤ _ := add_le_add_left (by simpa only [Real.dist_eq] using hC (Y w) 0) _
        have heq : (fun w => F (fun i => Z w (s' i))) = fun w => f (Y w) + e := by
          funext w
          simp only [F, hZmask, e]
          ring
        rw [heq, integral_add hI (integrable_const e)]
        simp
      rw [hR, zero_add, add_sub_cancel_right] at hh
      exact hh.congr fun x => by ring
    have hmapX (x : ℝ) : (∫ z, f z ∂(U x).toMeasure) = ∫ w, f (X x w) ∂μ :=
      integral_map (hmX x).aemeasurable hL.continuous.measurable.aestronglyMeasurable
    have hmapY : (∫ z, f z ∂V.toMeasure) = ∫ w, f (Y w) ∂ρ :=
      integral_map hmY.aemeasurable hL.continuous.measurable.aestronglyMeasurable
    simp_rw [hmapX, hmapY]
    exact hlim
  obtain ⟨C, hC⟩ := hgb
  let G : BoundedContinuousFunction (Fin j → ℝ) ℝ := ⟨⟨g, hg⟩, ⟨2 * C, fun u v => by
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (by linarith [hC u, hC v])⟩⟩
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht) G
  have hmapX (x : ℝ) : (∫ z, G z ∂(U x).toMeasure) = ∫ w, g (X x w) ∂μ :=
    integral_map (hmX x).aemeasurable hg.measurable.aestronglyMeasurable
  have hmapY : (∫ z, G z ∂V.toMeasure) = ∫ w, g (Y w) ∂ρ :=
    integral_map hmY.aemeasurable hg.measurable.aestronglyMeasurable
  simp_rw [hmapX, hmapY] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
  apply integral_congr_ae
  filter_upwards [shifted_driver_tendsto_atTop hc hs hy] with w hw
  have hx' : 0 < x := hx
  simp only [X, ite_eq_left hx', hw.1]
end Driver

end GrowthFragmentationMartingales.N17
