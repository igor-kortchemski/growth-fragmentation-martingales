/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.DriverArrays

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod

namespace GrowthFragmentationMartingales.N13

open N4 N5 N6

/-- The canonical carrier of drivers constrained to start at zero. -/
abbrev ZeroDriver := {f : DLoc // f.1 0 = 0}

/-- An unkilled driver can be realized on the càdlàg zero-start carrier. -/
theorem isDriver_zeroDriver_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (hc : c.killing = 0) :
    IsDriver c (fun f : ZeroDriver => f.1.1) (fun _ => ⊤)
      (μ.map (fun v => (⟨driverPath hξ v, hξ.zero v⟩ : ZeroDriver))) := by
  let Z (v : Ω) : ZeroDriver := ⟨driverPath hξ v, hξ.zero v⟩
  let := hξ.isProbabilityMeasure
  have hm : Measurable Z := (measurable_driverPath hξ).subtype_mk
  have hP : IsProbabilityMeasure (μ.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hξ.isProbabilityMeasure
  have heval (t : ℝ≥0) : Measurable (fun f : ZeroDriver => f.1.1 t) :=
    (DLoc.measurable_eval t).comp measurable_subtype_coe
  change IsDriver c (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) (μ.map Z)
  refine ⟨hP, heval, measurable_const, fun f => f.1.2, fun f => f.2, ?_, ?_,
    indepFun_const_left ⊤ _, ?_⟩
  · intro n t ht
    let V (i : Fin n) (f : ZeroDriver) := f.1.1 (t i.succ) - f.1.1 (t i.castSucc)
    have hV (i : Fin n) : Measurable (V i) := (heval _).sub (heval _)
    change iIndepFun V (μ.map Z)
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hV i).aemeasurable),
      Measure.map_map (Measurable.of_eval hV) hm]
    have he (i : Fin n) :
        (μ.map Z).map (V i) = μ.map (fun v => ξ v (t i.succ) - ξ v (t i.castSucc)) :=
      Measure.map_map (hV i) hm
    simp_rw [he]
    exact (hξ.indep n t ht).map_fun_eq_pi_map (fun i => ((hξ.measurable _).sub
      (hξ.measurable _)).aemeasurable)
  · intro s t hst q hq hfin
    have hg : Measurable (fun f : ZeroDriver => Real.exp (q * (f.1.1 t - f.1.1 s))) :=
      (((heval t).sub (heval s)).const_mul q).exp
    rw [mgf, integral_map hm.aemeasurable hg.aestronglyMeasurable]
    exact hξ.laplace s t hst q hq hfin
  · intro s
    have := hP
    simp [hc]

end GrowthFragmentationMartingales.N13
