/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.TiltedMassKernel
public import Mathlib.Probability.Kernel.Composition.MapComap

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

/-- Select the driver at each address from its own generation row. -/
@[expose] def flattenDriverRows {Ω : Type*} (r : ℕ → Ulam → Ω) : Ulam → Ω :=
  fun u => r u.length u

theorem measurable_flattenDriverRows {Ω : Type*} [MeasurableSpace Ω] :
    Measurable (flattenDriverRows (Ω := Ω)) :=
  measurable_pi_iff.mpr fun u => (measurable_pi_apply u).comp (measurable_pi_apply u.length)

/-- The selected coordinates of the independent rows have the iid tree law. -/
theorem map_flattenDriverRows {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    (Measure.infinitePi (fun _ : ℕ => Measure.infinitePi fun _ : Ulam => μ)).map
      flattenDriverRows = Measure.infinitePi (fun _ : Ulam => μ) := by
  let Q : Measure (ℕ → Ulam → Ω) := Measure.infinitePi fun _ => Measure.infinitePi fun _ : Ulam => μ
  have he (u : Ulam) : Q.map (fun r => flattenDriverRows r u) = μ := by
    change Q.map ((fun a : Ulam → Ω => a u) ∘ fun r => r u.length) = _
    rw [← Measure.map_map (measurable_pi_apply u) (measurable_pi_apply u.length),
      Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hI : iIndepFun (fun (p : ℕ × Ulam) (r : ℕ → Ulam → Ω) => r p.1 p.2) Q :=
    iIndepFun_uncurry_infinitePi' (X := fun _ _ => id) (fun _ _ => μ) (fun _ _ => measurable_id)
  have hi : Function.Injective (fun u : Ulam => (u.length, u)) := fun _ _ h => congrArg Prod.snd h
  have hI' : iIndepFun (fun u r => flattenDriverRows r u) Q := hI.precomp hi
  have hEval (u : Ulam) : Measurable (fun r : ℕ → Ulam → Ω => flattenDriverRows r u) :=
    (measurable_pi_apply u).comp (measurable_pi_apply u.length)
  have hm := hI'.map_fun_eq_infinitePi_map hEval
  change Q.map flattenDriverRows = _
  exact hm.trans (congrArg Measure.infinitePi (funext he))

/-- Ordinary iid tree drivers on the raw driver sample space. -/
theorem isCellDriving_iidTree {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) :
    IsCellDriving c (fun (W : Ulam → Ω) u => ξ (W u)) (fun W u => ζ (W u))
      (Measure.infinitePi fun _ : Ulam => μ) := by
  let := hξ.isProbabilityMeasure
  refine ⟨fun u => N1.driver_comp (measurePreserving_eval_infinitePi (fun _ : Ulam => μ) u) hξ, ?_⟩
  exact iIndepFun_infinitePi (fun _ => (Measurable.of_eval hξ.measurable).prodMk hξ.measurable_lifetime)

/-- The measurable tilted family on ordinary tree drivers with their tag. -/
@[expose] noncomputable def tiltedTreeKernel {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (α : ℝ) {q : ℝ} (hq : c.IsRoot q)
    (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) : Kernel PositiveMass ((Ulam → Ω) × (ℕ → ℕ)) :=
  (tiltedRowsMassKernel hξ α hq hneg).map (Prod.map flattenDriverRows id)

theorem isMarkovKernel_tiltedTreeKernel {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (α : ℝ) {q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) :
    IsMarkovKernel (tiltedTreeKernel hξ α hq hneg) := by
  let := isMarkovKernel_tiltedRowsMassKernel hξ α hq hneg
  unfold tiltedTreeKernel
  exact Kernel.IsMarkovKernel.map _ (measurable_flattenDriverRows.prodMap measurable_id)

theorem isTiltedLaw_tiltedTreeKernel {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (α : ℝ) (x : PositiveMass) {q : ℝ} (hq : c.IsRoot q)
    (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) :
    IsTiltedLaw α x.1 (fun (W : Ulam → Ω) u => ξ (W u)) (fun W u => ζ (W u))
      (Measure.infinitePi fun _ : Ulam => μ) q (tiltedTreeKernel hξ α hq hneg x) := by
  let := hξ.isProbabilityMeasure
  intro n A hA u hu
  let B := {ℓ | leafAncestor ℓ (n + 1) = u}
  have hB : MeasurableSet B := measurableSet_leafCylinder (n + 1) u
  have hA₀ : MeasurableSet A := N20.genFiltration_le (isCellDriving_iidTree hξ) α x.1 n A hA
  have hp : Measurable[genFiltration α x.1 (fun (r : ℕ → Ulam → Ω) u => ξ (r u.length u))
    (fun r u => ζ (r u.length u)) n,
    genFiltration α x.1 (fun W u => ξ (W u)) (fun W u => ζ (W u)) n] flattenDriverRows := by
    apply Measurable.of_comap_le
    simp only [genFiltration, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    rfl
  have hA' := hp hA
  have hT := isTiltedLaw_tiltedRowsMassKernel hξ α x hq hneg n (flattenDriverRows ⁻¹' A) hA' u hu
  change tiltedTreeKernel hξ α hq hneg x (A ×ˢ B) = _
  rw [tiltedTreeKernel, Kernel.map_apply' _ (measurable_flattenDriverRows.prodMap measurable_id) _
    (hA₀.prod hB)]
  rw [Set.preimage_prod_map_prod, preimage_id, hT]
  let R : Measure (ℕ → Ulam → Ω) := Measure.infinitePi fun _ => Measure.infinitePi fun _ : Ulam => μ
  have hmap : R.map flattenDriverRows = Measure.infinitePi fun _ : Ulam => μ :=
    map_flattenDriverRows μ
  let F (W : Ulam → Ω) := N20.birthWeight q (cell α x.1 (fun u => ξ (W u)) (fun u => ζ (W u)) u 0)
  have hF : Measurable F := (N20.measurable_birthWeight q).comp
    (N20.measurable_cell_eval (isCellDriving_iidTree hξ) α x.1 u 0)
  congr 1
  change (∫⁻ w in flattenDriverRows ⁻¹' A, F (flattenDriverRows w) ∂R) =
    ∫⁻ W in A, F W ∂(Measure.infinitePi fun _ : Ulam => μ)
  rw [← setLIntegral_map hA₀ hF measurable_flattenDriverRows, hmap]

end GrowthFragmentationMartingales.N21
