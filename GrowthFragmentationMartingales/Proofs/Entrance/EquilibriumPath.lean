/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.BackwardData

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N17

/-- Independent backward cycles together with the equilibrium center. -/
abbrev EquilibriumAssemblySample (Ω : Type*) := (ℕ → Ω × ℝ) × ((Ω × ℝ) × ℝ)

/-- The backward cycles have the ordinary law and are independent of the center. -/
@[expose] noncomputable def equilibriumAssemblyLaw {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (y : Ω → Path) : Measure (EquilibriumAssemblySample Ω) :=
  (Measure.infinitePi (fun _ : ℕ => μ.prod (expMeasure 1))).prod (equilibriumCycleLaw μ y)

private theorem positive_upperPassage {a : ℝ} {y : Path} (hy : IsCadlag y)
    (h : y 0 < a) : 0 < upperPassage a y := by
  by_contra! hle
  have he : upperPassage a y = 0 := le_antisymm hle zero_le
  have hf : upperPassage a y < ⊤ := by rw [he]; exact ENNReal.zero_lt_top
  have hc := level_le_at_upperPassage hy hf
  rw [he, ENNReal.toNNReal_zero] at hc
  exact h.not_ge hc

/-- On a full-measure set under equilibrium sampling, the backward cycles give
a measurable càdlàg path from zero. On every positive-time tail, this path is
the concatenation of the sampled Lamperti segments. -/
theorem exists_equilibrium_concatenation {c c' : Characteristics} {ωp β : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) (hβ : 0 < β) :
    let A := equilibriumAssemblyLaw μ y
    let x (w : EquilibriumAssemblySample Ω) := backwardInitialMass y w.1 w.2.2
    let Y (w : EquilibriumAssemblySample Ω) (n : ℕ) := N4.driverPath hy (w.1 n).1
    let a (w : EquilibriumAssemblySample Ω) (n : ℕ) := (w.1 n).2
    let τ (w : EquilibriumAssemblySample Ω) := pastClockCut (physicalCycleDuration (-β) (x w) (Y w) (a w))
    let S (w : EquilibriumAssemblySample Ω) := physicalCycleSegments (-β) (x w) (Y w) (a w)
      (Real.exp (-w.2.2)) (N4.driverPath hy w.2.1.1)
    ∃ B : Set (EquilibriumAssemblySample Ω), MeasurableSet B ∧ A B = 1 ∧
      ∃ Z : B → Path, (∀ t, Measurable fun w => Z w t) ∧ (∀ w, IsCadlag (Z w) ∧ Z w 0 = 0) ∧
        ∀ w n t, τ w.1 n < t → Z w t = cycleTails (τ w.1) (S w.1) n t := by
  dsimp only
  let _ := hy.isProbabilityMeasure
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let ρ := μ.prod (expMeasure 1)
  let A := equilibriumAssemblyLaw μ y
  let E := equilibriumCycleLaw μ y
  let P := Measure.infinitePi (fun _ : ℕ => ρ)
  let _ : IsProbabilityMeasure E := (equilibriumCycleLaw_isProbability hc hs hy hlat).1
  let _ : IsProbabilityMeasure A := inferInstanceAs (IsProbabilityMeasure (P.prod E))
  let x (w : EquilibriumAssemblySample Ω) := backwardInitialMass y w.1 w.2.2
  let Y (w : EquilibriumAssemblySample Ω) (n : ℕ) := N4.driverPath hy (w.1 n).1
  let a (w : EquilibriumAssemblySample Ω) (n : ℕ) := (w.1 n).2
  let Y₀ (w : EquilibriumAssemblySample Ω) := N4.driverPath hy w.2.1.1
  let x₀ (w : EquilibriumAssemblySample Ω) := Real.exp (-w.2.2)
  let d (w : EquilibriumAssemblySample Ω) := physicalCycleDuration (-β) (x w) (Y w) (a w)
  let τ (w : EquilibriumAssemblySample Ω) := pastClockCut (d w)
  let S (w : EquilibriumAssemblySample Ω) := physicalCycleSegments (-β) (x w) (Y w) (a w) (x₀ w) (Y₀ w)
  have hdrift := (shifted_driver_tendsto_atTop hc hs hy).mono fun _ hw => hw.2
  have hρ : ∀ᵐ p ∂ρ, Tendsto (y p.1) atTop atTop :=
    Measure.quasiMeasurePreserving_fst.ae hdrift
  have htrigger : ∀ᵐ l ∂expMeasure 1, 0 < l := by
    have hz : expMeasure 1 (Iic 0) = 0 := by
      rw [← ofReal_cdf, cdf_expMeasure_eq zero_lt_one]
      simp
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with l hl
    exact lt_of_not_ge hl
  have hρtrigger : ∀ᵐ p ∂ρ, 0 < p.2 := Measure.quasiMeasurePreserving_snd.ae htrigger
  have hE : ∀ᵐ p ∂E, Tendsto (y p.1.1) atTop atTop := by
    apply Measure.ae_smul_measure
    apply ae_restrict_of_ae
    exact (Measure.quasiMeasurePreserving_fst (μ := ρ) (ν := volume)).ae hρ
  have hP (n : ℕ) : ∀ᵐ w ∂P, Tendsto (y (w n).1) atTop atTop ∧ 0 < (w n).2 := by
    have he : MeasurePreserving (fun w : ℕ → Ω × ℝ => w n) P ρ :=
      ⟨measurable_pi_apply n, Measure.infinitePi_map_eval _ _⟩
    exact he.quasiMeasurePreserving.ae (hρ.and hρtrigger)
  let G (w : EquilibriumAssemblySample Ω) : Prop :=
    Tendsto (Y₀ w).1 atTop atTop ∧ (∀ n, Tendsto (Y w n).1 atTop atTop) ∧
    (∀ n, 0 < d w n) ∧ (∑' n, (d w n : ℝ≥0∞)) < ⊤ ∧
    Tendsto (fun n => x w n * Real.exp (a w n)) atTop (𝓝 0)
  have hG : ∀ᵐ w ∂A, G w := by
    have hback := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := E)).ae
      ((ae_all_iff.mpr hP).and ((ae_backwardCycleClock_sum_lt_top hc hs hy hlat hβ).and
        (ae_cycleHeight_sum_tendsto hc hs hy hlat)))
    have hcenter := (Measure.quasiMeasurePreserving_snd (μ := P) (ν := E)).ae hE
    filter_upwards [hback, hcenter] with w hw hw₀
    obtain ⟨hpaths, hclock, hheight⟩ := hw
    refine ⟨hw₀, fun n => (hpaths n).1, ?_, ?_, ?_⟩
    · intro n
      have ht := positive_upperPassage (Y w n).2 (a := a w n)
        (by change y (w.1 n).1 0 < (w.1 n).2; rw [hy.zero]; exact (hpaths n).2)
      have hf := upperPassage_lt_top (a := a w n) (hpaths n).1
      have hpos : 0 < (upperPassage (a w n) (Y w n).1).toNNReal :=
        ENNReal.toNNReal_pos ht.ne' hf.ne
      have hxpos : 0 < x w n := Real.exp_pos _
      have he := (N5.eventTime_strictMono (α := -β) (Y w n).2 hxpos) hpos
      have hz : N5.eventTime (-β) (x w n) (Y w n).1 0 = 0 := by
        simp [N5.eventTime, PlanarMapsGrowthFragmentations.LampertiPath.clock_zero]
      rw [hz] at he
      exact he
    · simp_rw [d, x, Y, a, physicalCycleDuration_backward_eq hy, ENNReal.tsum_mul_left]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hclock
    · have hlim : Tendsto (fun n => Real.exp (-w.2.2 -
          ∑ i ∈ Finset.range n, cycleHeight y (w.1 i))) atTop (𝓝 0) := by
        apply Real.tendsto_exp_atBot.comp
        apply tendsto_atBot.2
        intro b
        filter_upwards [hheight.eventually_ge_atTop (-w.2.2 - b)] with n hn
        linarith
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) ?_
      intro n
      have hp := level_le_at_upperPassage (Y w n).2
        (upperPassage_lt_top (a := a w n) (hpaths n).1)
      change a w n ≤ cycleHeight y (w.1 n) at hp
      dsimp [x, backwardInitialMass]
      rw [← Real.exp_add, Finset.sum_range_succ, Real.exp_le_exp]
      linarith
  obtain ⟨D, hsub, hD, hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hG)
  let B := Dᶜ
  have hB : MeasurableSet B := hD.compl
  have hprobB : A B = 1 := (prob_compl_eq_zero_iff hB).mp (by simpa [B] using hzero)
  have hgood (w : B) : G w.1 := by
    by_contra hg
    exact w.2 (hsub hg)
  let Z (w : B) := concatenateEntrance (τ w.1) (S w.1)
    (pastClockCut_tendsto (hgood w).2.2.2.1)
  refine ⟨B, hB, hprobB, Z, ?_, ?_, ?_⟩
  · intro t
    have hY (n : ℕ) : Measurable (fun w : B => Y w.1 n) :=
      (N4.measurable_driverPath hy).comp (measurable_fst.comp
        ((measurable_pi_apply n).comp (measurable_fst.comp measurable_subtype_coe)))
    have ha (n : ℕ) : Measurable (fun w : B => a w.1 n) :=
      measurable_snd.comp ((measurable_pi_apply n).comp
        (measurable_fst.comp measurable_subtype_coe))
    have hu : Measurable (fun w : B => w.1.2.2) := measurable_snd.comp
      (measurable_snd.comp measurable_subtype_coe)
    have hx (n : ℕ) : Measurable (fun w : B => x w.1 n) :=
      (hu.neg.sub (Finset.measurable_fun_sum _ fun i _ =>
        (measurable_cycleHeight hy).comp ((measurable_pi_apply i).comp
          (measurable_fst.comp measurable_subtype_coe)))).exp
    have hY₀ : Measurable (fun w : B => Y₀ w.1) :=
      (N4.measurable_driverPath hy).comp (measurable_fst.comp
        (measurable_fst.comp (measurable_snd.comp measurable_subtype_coe)))
    exact measurable_concatenateEntrance (fun w => pastClockCut_tendsto (hgood w).2.2.2.1)
      (fun n => measurable_pastClockCut (measurable_physicalCycleDuration hx hY ha (-β)) n)
      (fun n t => measurable_physicalCycleSegments hx (fun _ _ => Real.exp_pos _) hY ha
        hu.neg.exp (fun _ => Real.exp_pos _) hY₀ (-β) t n) t
  · intro w
    obtain ⟨h₀, hY, hd, hsum, hsm⟩ := hgood w
    exact ⟨isCadlag_physicalCycleEntrance hβ.le (Real.exp_pos _) h₀
      (fun _ => Real.exp_pos _) hY hd hsum hsm, glueEntrance_zero _ _ _⟩
  · intro w n t ht
    change concatenateEntrance (τ w.1) (S w.1) (pastClockCut_tendsto
      (hgood w).2.2.2.1) t = cycleTails (τ w.1) (S w.1) n t
    rw [concatenateEntrance]
    have hm := pastClockCut_strictAnti (hgood w).2.2.1 (hgood w).2.2.2.1
    exact glueEntrance_eq _ (fun n m t hn hm' =>
      (le_total n m).elim (fun h => (cycleTails_eq_of_le hm.antitone h hn.le).symm)
        (fun h => cycleTails_eq_of_le hm.antitone h hm'.le)) ht

end GrowthFragmentationMartingales.N17
