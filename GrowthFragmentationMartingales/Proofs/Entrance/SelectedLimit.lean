/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.SelectedWindow
public import GrowthFragmentationMartingales.Proofs.Entrance.WindowLimit

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N17

/-- A test of the retained marks, the central driver, and the age has the
equilibrium-cycle expectation as its limit on the actual selected window. -/
theorem tendsto_selectedStreamWindowReward_equilibrium {c c' : Characteristics} {ωp : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) (k : ℕ)
    {F : CycleTuple CycleMark k × (DLoc × ℝ) → ℝ} (hF : Measurable F)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ p, F p ∈ Icc 0 C)
    (hreg :
      let ν := expMeasure 1
      let D := μ.map (N4.driverPath hy)
      let M := (μ.prod ν).map (fun p : Ω × ℝ => passageMark p.2 (y p.1))
      ∀ᵐ q ∂cycleTupleLaw M k, ∀ b : ℝ, ∀ᵐ f ∂D,
        (∃ L, Tendsto (fun r => F (q, (f, r))) (𝓝[<] b) (𝓝 L)) ∧
          ∃ R, Tendsto (fun r => F (q, (f, r))) (𝓝[>] b) (𝓝 R)) :
    let ν := expMeasure 1
    let P := (μ.map (N4.driverPath hy)).prod (triggerStreamLaw ν)
    let M := (μ.prod ν).map (fun p : Ω × ℝ => passageMark p.2 (y p.1))
    let σ := cycleTupleLaw M k
    let G (q : CycleTuple CycleMark k × (DriverStreamState × ℝ)) : ℝ≥0∞ :=
      ENNReal.ofReal (F (q.1, (q.2.1.1, q.2.2)))
    Tendsto (fun b => (∫⁻ p, selectedStreamWindowReward k G b p ∂P).toReal)
      atTop (𝓝 (∫ q, (∫ p, F (q, (N4.driverPath hy p.1.1, p.2)) ∂equilibriumCycleLaw μ y) ∂σ)) := by
  dsimp only at hreg ⊢
  let _ := hy.isProbabilityMeasure
  let ν := expMeasure 1
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let D := μ.map (N4.driverPath hy)
  let P := D.prod (triggerStreamLaw ν)
  let M := (μ.prod ν).map (fun p : Ω × ℝ => passageMark p.2 (y p.1))
  let σ := cycleTupleLaw M k
  let G (v : CycleTuple CycleMark k × (DriverStreamState × ℝ)) :=
    F (v.1, (v.2.1.1, v.2.2))
  have hG : Measurable G := hF.comp (by fun_prop)
  have hc' : ∀ᵐ q ∂σ, ∀ b : ℝ, ∀ᵐ p ∂P,
      (∃ L, Tendsto (fun r => G (q, (p, r))) (𝓝[<] b) (𝓝 L)) ∧
        ∃ R, Tendsto (fun r => G (q, (p, r))) (𝓝[>] b) (𝓝 R) :=
    hreg.mono fun _ hq b => Measure.quasiMeasurePreserving_fst.ae (hq b)
  have h := tendsto_selectedStreamWindowReward hc hs hy hlat k hG hC
    (fun p => hbound (p.1, (p.2.1.1, p.2.2))) hc'
  have he (q : CycleTuple CycleMark k) (r : ℝ) :
      cycleAgeKernel P (driverStreamHeight 1) (fun p => G (q, p)) r =
        cycleAgeKernel (μ.prod ν) (cycleHeight y)
          (fun p => F (q, (N4.driverPath hy p.1.1, p.2))) r := by
    let V (p : DLoc × ℝ) := p.1.1 (upperPassage p.2 p.1.1).toNNReal
    let J (p : DLoc × ℝ) := if 0 ≤ r ∧ r < V p then F (q, (p.1, r)) else 0
    have hV : Measurable V := DLoc.measurable_eval₂.comp (measurable_fst.prodMk
      (ENNReal.measurable_toNNReal.comp
        (measurable_upperPassage measurable_snd
          (fun t => (DLoc.measurable_eval t).comp measurable_fst) fun p => p.1.2)))
    have hJ : Measurable J :=
      (hF.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_const))).ite
        ((measurableSet_le (show Measurable (fun _ : DLoc × ℝ => (0 : ℝ)) from measurable_const)
          (show Measurable (fun _ : DLoc × ℝ => r) from measurable_const)).inter
          (measurableSet_lt measurable_const hV)) measurable_const
    have hmap : P.map (fun p : DriverStreamState => (p.1, p.2 0)) = D.prod ν :=
      (preserving_prod_map (MeasurePreserving.id D)
        (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) 0)).map_eq
    have hm : (μ.prod ν).map (Prod.map (N4.driverPath hy) id) = D.prod ν := by
      simpa only [Measure.map_id] using
        (Measure.map_prod_map μ ν (N4.measurable_driverPath hy) measurable_id).symm
    calc
      _ = ∫ p, J (p.1, p.2 0) ∂P := by
        unfold cycleAgeKernel
        apply integral_congr_ae
        apply ae_of_all
        intro p
        have hH : driverStreamHeight 1 p = V (p.1, p.2 0) := by
          change markTerminalValue (passageMark (p.2 0) p.1.1) + 0 = _
          rw [add_zero, markTerminalValue_passageMark]
        simp only [hH, J, G]
      _ = ∫ p, J p ∂D.prod ν := by
        rw [← hmap]
        have hHead : Measurable (fun p : DriverStreamState => (p.1, p.2 0)) :=
          measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
        exact (integral_map hHead.aemeasurable hJ.aestronglyMeasurable).symm
      _ = _ := by
        rw [← hm, integral_map ((N4.measurable_driverPath hy).prodMap
          measurable_id).aemeasurable hJ.aestronglyMeasurable]
        rfl
  have hcq (q : CycleTuple CycleMark k) :
      (∫ p, F (q, (N4.driverPath hy p.1.1, p.2)) ∂equilibriumCycleLaw μ y) =
        (∫ u, u ∂renewalStepLaw μ y)⁻¹ *
          ∫ r in Ioi 0, cycleAgeKernel P (driverStreamHeight 1) (fun p => G (q, p)) r := by
    simp_rw [he q]
    apply integral_equilibriumCycleLaw_eq_ageKernel hc hs hy hlat
    · exact hF.comp (measurable_const.prodMk
        (((N4.measurable_driverPath hy).comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd))
    · intro p
      rw [abs_of_nonneg (hbound _).1]
      exact (hbound _).2
  simp_rw [hcq]
  exact h

end GrowthFragmentationMartingales.N17
