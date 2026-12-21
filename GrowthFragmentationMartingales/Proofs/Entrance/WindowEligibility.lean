/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.WindowComparison

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N17

/-- The selected indices are jointly measurable in the level and the
driver stream. -/
theorem measurable_selectedStreamWindowStart {c c' : Characteristics} {ωp : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (k : ℕ) :
    Measurable (fun p : ℝ × DriverStreamState => selectedStreamWindowStart k p.1 p.2) := by
  classical
  let E (n : ℕ) : Set (ℝ × DriverStreamState) :=
    {p | driverStreamHeight (n + k) p.2 ≤ p.1 ∧ p.1 < driverStreamHeight (n + k + 1) p.2}
  have hh (n : ℕ) : Measurable (driverStreamHeight n) :=
    (measurePreserving_driverStreamHeight_residual hy (shifted_driver_tendsto_atTop hc hs hy) n).measurable.fst
  have hm (n : ℕ) : MeasurableSet (E n) :=
    (measurableSet_le ((hh _).comp measurable_snd) measurable_fst).inter
      (measurableSet_lt measurable_fst ((hh _).comp measurable_snd))
  let C (n : ℕ) := E n ∩ (⋃ i : {i : ℕ // i < n}, E i)ᶜ
  have hc' (n : ℕ) : MeasurableSet (C n) := (hm n).inter (MeasurableSet.iUnion fun i : {i : ℕ // i < n} => hm i).compl
  let S := (⋃ n, E n)ᶜ
  have hS : MeasurableSet S := (MeasurableSet.iUnion hm).compl
  apply measurable_to_countable'
  intro n
  have he : {p : ℝ × DriverStreamState | selectedStreamWindowStart k p.1 p.2 = n} =
      C n ∪ if n = 0 then S else ∅ := by
    ext p
    have hu : (∃ i, p ∈ E i) ↔ p ∉ S := by simp [S]
    by_cases h : ∃ i, p ∈ E i
    · have h' : ∃ i, driverStreamHeight (i + k) p.2 ≤ p.1 ∧
          p.1 < driverStreamHeight (i + k + 1) p.2 := h
      have hp := hu.mp h
      have hC : Nat.find h' = n ↔ p ∈ C n := by
        rw [Nat.find_eq_iff]
        change (p ∈ E n ∧ ∀ i < n, p ∉ E i) ↔ _
        simp only [C, mem_inter_iff, mem_compl_iff, mem_iUnion, not_exists]
        exact and_congr Iff.rfl ⟨fun h i => h i i.2, fun h i hi => h ⟨i, hi⟩⟩
      change selectedStreamWindowStart k p.1 p.2 = n ↔ _
      rw [selectedStreamWindowStart, dite_eq_left h', hC]
      by_cases hn : n = 0 <;> simp [hn, hp]
    · have hp : p ∈ S := by simpa [S] using h
      have hp' : p ∉ C n := fun hp' => h ⟨n, hp'.1⟩
      have h' : ¬ ∃ i, driverStreamHeight (i + k) p.2 ≤ p.1 ∧
          p.1 < driverStreamHeight (i + k + 1) p.2 := h
      change selectedStreamWindowStart k p.1 p.2 = n ↔ _
      rw [selectedStreamWindowStart, dite_eq_right h']
      by_cases hn : n = 0 <;> simp [hn, Ne.symm, hp, hp']
  change MeasurableSet {p : ℝ × DriverStreamState | selectedStreamWindowStart k p.1 p.2 = n}
  rw [he]
  refine (hc' n).union ?_
  split_ifs
  · exact hS
  · exact MeasurableSet.empty

/-- When the crossing level grows, failure to have enough earlier retained
cycles has vanishing probability for each fixed window length. -/
theorem tendsto_measure_no_eligible_window {c c' : Characteristics} {ωp : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) (k : ℕ) :
    let P := (μ.map (N4.driverPath hy)).prod (triggerStreamLaw (expMeasure 1))
    Tendsto (fun b => P {p | ¬ ∃ n, driverStreamHeight (n + k) p ≤ b ∧
      b < driverStreamHeight (n + k + 1) p}) atTop (𝓝 0) := by
  dsimp only
  let _ := hy.isProbabilityMeasure
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let D := μ.map (N4.driverPath hy)
  let _ : IsProbabilityMeasure D :=
    (Measure.isProbabilityMeasure_map_iff (N4.measurable_driverPath hy).aemeasurable).2 inferInstance
  let P := D.prod (triggerStreamLaw (expMeasure 1))
  let H := driverStreamHeight k
  have hm : Measurable H := (measurePreserving_driverStreamHeight_residual hy
    (shifted_driver_tendsto_atTop hc hs hy) k).measurable.fst
  let E (b : ℝ) := {p | b < H p}
  have he (b : ℝ) : MeasurableSet (E b) := measurableSet_lt measurable_const hm
  have ht : Tendsto (fun b => P (E b)) atTop (𝓝 0) := by
    have eq (b : ℝ) : P (E b) = ∫⁻ p, (E b).indicator (fun _ => (1 : ℝ≥0∞)) p ∂P := by
      rw [lintegral_indicator (he b), setLIntegral_one]
    have hlim : Tendsto (fun b => ∫⁻ p, (E b).indicator (fun _ => (1 : ℝ≥0∞)) p ∂P)
        atTop (𝓝 (∫⁻ _ : DriverStreamState, (0 : ℝ≥0∞) ∂P)) := by
      refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1)
        (Eventually.of_forall fun b => measurable_const.indicator (he b))
        (Eventually.of_forall fun b => ae_of_all _ fun p => ?_) (by simp) (ae_of_all _ fun p => ?_)
      · by_cases hp : p ∈ E b <;> simp [hp]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (H p)] with b hb
        exact (indicator_of_notMem (show p ∉ E b from not_lt_of_ge hb) (fun _ => (1 : ℝ≥0∞))).symm
    simpa only [lintegral_zero, ← eq] using hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) fun b => ?_
  apply measure_mono_ae
  filter_upwards [ae_tendsto_driverStreamHeight hc hs hy hlat] with p hp hn
  exact lt_of_not_ge (fun hb => hn (exists_streamWindow_crossing k hb hp))


open Classical in
/-- On eligibility, the selected observation test reads the original cell
at its deterministic observation times plus the selected cut clock. -/
theorem selectedWindow_observations_eq_postCut (β b : ℝ) (n : ℕ) (p : DriverStreamState)
    (h₀ : p.1.1 0 = 0) {j : ℕ} (s : Fin j → ℝ≥0) (g : (Fin j → ℝ) → ℝ)
    (h : ∃ k, driverStreamHeight (k + n) p ≤ b ∧ b < driverStreamHeight (k + n + 1) p) :
    let F (q : CycleTuple CycleMark n × (DriverStreamState × ℝ)) : ℝ≥0∞ :=
      ENNReal.ofReal (g (fun i => agedFiniteWindow β n q.1 q.2.1.1 q.2.2 (s i)))
    let T := driverCycleCut p.1 p.2 (selectedStreamWindowStart n b p)
    selectedStreamWindowReward n F b p =
      ENNReal.ofReal (g (fun i => cellProcess (-β) (Real.exp (-b)) p.1.1 ⊤
        (N5.eventTime (-β) (Real.exp (-b)) p.1.1 T + s i))) := by
  dsimp only
  rw [selectedStreamWindowReward, dite_eq_left h, selectedStreamWindowStart, dite_eq_left h,
    streamWindowReward_eq, ite_eq_left (Nat.find_spec h)]
  apply congrArg ENNReal.ofReal
  apply congrArg g
  funext i
  have he := agedFiniteWindow_eq_postCut β b (Nat.find h) n p h₀ (s i)
  dsimp only at he ⊢
  rw [driverStreamResidual_add]
  exact he

end GrowthFragmentationMartingales.N17
