/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.CutObservations

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N6

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- The daughter-array law on the canonical driving coordinates, retaining
every daughter's shifted history together with her truncated future. -/
theorem GenerationBranchingLaw.map_cutRows {I : Type*} [IsProbabilityMeasure μ]
    (hξ : IsCellDriving c ξ ζ μ) {α : ℝ} {t : ℝ≥0} {n : ℕ} (b : I → ℝ≥0) (z : I → ℝ)
    (ih : ∀ i, GenerationBranchingLaw α (z i) ξ ζ μ (t - b i) n) :
    let ν := μ.map (drivingArray hξ)
    let Λ := Measure.infinitePi fun _ : Ulam => ν
    (Measure.infinitePi fun _ : I => ν).map (fun D i => actualCutRow α (z i) t (b i) n (D i)) =
      (Measure.infinitePi fun _ : I => ν.prod Λ).map
        (fun D i => branchingCutRow α (z i) t (b i) n (D i)) := by
  let R := drivingArray hξ
  let ν := μ.map R
  let Λ := Measure.infinitePi fun _ : Ulam => ν
  let R' (w : Ulam → Ω) (u : Ulam) := R (w u)
  have hR : Measurable R := measurable_drivingArray hξ
  have hR' : Measurable R' := Measurable.of_eval fun u => hR.comp (measurable_pi_apply u)
  have hν' : (Measure.infinitePi fun _ : Ulam => μ).map R' = Λ :=
    Measure.infinitePi_map_pi _ (fun _ => hR)
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
  have hmap :
      (Measure.infinitePi fun _ : I => μ).map (fun (w : I → Ω) i => R (w i)) =
        Measure.infinitePi fun _ : I => ν :=
    Measure.infinitePi_map_pi _ (fun _ => hR)
  have hprod :
      (μ.prod (Measure.infinitePi fun _ : Ulam => μ)).map (Prod.map R R') = ν.prod Λ := by
    rw [← Measure.map_prod_map _ _ hR hR', hν']
  have hmap' :
      (Measure.infinitePi fun _ : I => μ.prod (Measure.infinitePi fun _ : Ulam => μ)).map
        (fun w i => Prod.map R R' (w i)) = Measure.infinitePi fun _ : I => ν.prod Λ := by
    rw [Measure.infinitePi_map_pi _ (fun _ => hR.prodMap hR')]
    simp only [hprod]
  have hA : Measurable (fun (D : I → DrivingArray) i => actualCutRow α (z i) t (b i) n (D i)) :=
    Measurable.of_eval fun i => measurable_actualCutRow measurable_const measurable_const
      (measurable_pi_apply i) α t n
  have hB : Measurable (fun (D : I → DrivingArray × (Ulam → DrivingArray)) i =>
      branchingCutRow α (z i) t (b i) n (D i)) :=
    Measurable.of_eval fun i => measurable_branchingCutRow measurable_const measurable_const
      (measurable_pi_apply i) α t n
  change _ = (Measure.infinitePi fun _ : I => ν.prod Λ).map _
  have hC : Measurable (fun (w : I → Ω) i => R (w i)) :=
    Measurable.of_eval fun i => hR.comp (measurable_pi_apply i)
  have hD : Measurable (fun (w : I → Ω × (Ulam → Ω)) i => Prod.map R R' (w i)) :=
    Measurable.of_eval fun i => (hR.prodMap hR').comp (measurable_pi_apply i)
  rw [← hmap, ← hmap', Measure.map_map hA hC, Measure.map_map hB hD]
  exact GenerationBranchingLaw.map_daughterRows hξ b z ih

end GrowthFragmentationMartingales.N6
