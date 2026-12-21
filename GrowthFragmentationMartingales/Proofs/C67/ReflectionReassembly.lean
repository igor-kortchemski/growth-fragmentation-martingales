/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.ReflectionRows

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
open BGW.Skorokhod BGW.Probability

namespace GrowthFragmentationMartingales.C67

open N5 N6 N13 N2Shift

/-- Power of a unit or rescaled population assembled from its root and rows. -/
noncomputable def rootAssemblyMass (q x : ℝ) (t : ℝ≥0)
    (d : KilledDriver) (D : ℕ → DrivingArray) : ℝ≥0∞ :=
  let f := motherPath 0 x d
  measurePopulationPower q
    (assemblePopulation 0 (negJumpTime f) (negJumpSize f) D (f t) t)

theorem measurable_rootAssemblyMass (q : ℝ) :
    Measurable (fun p : ℝ × ℝ≥0 × KilledDriver × (ℕ → DrivingArray) =>
      rootAssemblyMass q p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let Ω := ℝ × ℝ≥0 × KilledDriver × (ℕ → DrivingArray)
  have hx : Measurable (fun p : Ω => p.1) := measurable_fst
  have ht : Measurable (fun p : Ω => p.2.1) := measurable_snd.fst
  have hy : Measurable (fun p : Ω => p.2.2.1.1) := measurable_snd.snd.fst.fst
  have hl : Measurable (fun p : Ω => p.2.2.1.2) := measurable_snd.snd.fst.snd
  have hD (j : ℕ) : Measurable (fun p : Ω => p.2.2.2 j) :=
    (measurable_pi_apply j).comp measurable_snd.snd.snd
  have hJ (j : ℕ) := measurable_ranked_cellProcess hx hy hl 0 j
  have hA := measurable_assemblePopulation (fun j => (hJ j).1) (fun j => (hJ j).2) hD
    (measurable_cellProcess_eval hx hy hl ht 0) ht 0
  exact (measurable_measurePopulationPower q).comp hA

/-- The daughters' driver rows extracted from a full driving array. -/
def reflectionDaughterRows (D : Ulam → DLoc × ℝ≥0∞) :
    ℕ → Ulam → DLoc × ℝ≥0∞ := fun j u => D (u ++ [j])

@[simp] theorem reflectionDaughterRows_apply (D : DrivingArray) (j : ℕ) (u : Ulam) :
    reflectionDaughterRows D j u = D (u ++ [j]) := rfl

/-- Separate the root driver from the daughter rows. -/
def reflectionRootRows (D : Ulam → DLoc × ℝ≥0∞) :
    (DLoc × ℝ≥0∞) × (ℕ → Ulam → DLoc × ℝ≥0∞) :=
  (D [], reflectionDaughterRows D)

theorem measurable_reflectionDaughterRows : Measurable reflectionDaughterRows :=
  Measurable.of_eval fun j => Measurable.of_eval fun u => measurable_pi_apply (u ++ [j])

theorem measurable_reflectionRootRows : Measurable reflectionRootRows :=
  (measurable_pi_apply ([] : Ulam)).prodMk measurable_reflectionDaughterRows

theorem rootAssemblyMass_rootRows (q x : ℝ) (t : ℝ≥0) (D : DrivingArray) :
    rootAssemblyMass q x t (reflectionRootRows D).1 (reflectionRootRows D).2 =
      reflectionMass q x t D := by
  have hh := enrichedPop_eq_assemblePopulation 0 x D t
  exact (congrArg (measurePopulationPower q) hh.symm).trans
    (measurePopulationPower_enrichedPop q x t D)

theorem map_reflectionRootRows {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) :
    (μ.map (drivingArray h)).map reflectionRootRows =
      (μ.map (fun w => drivingArray h w [])).prod
        (Measure.infinitePi fun _ : ℕ => μ.map (drivingArray h)) := by
  rw [Measure.map_map measurable_reflectionRootRows (measurable_drivingArray h)]
  exact map_root_daughterArrays h

theorem measurable_rootAssemblyMass_fixed (q x : ℝ) (t : ℝ≥0) :
    Measurable (fun p : KilledDriver × (ℕ → DrivingArray) => rootAssemblyMass q x t p.1 p.2) := by
  let f (p : KilledDriver × (ℕ → DrivingArray)) : ℝ × ℝ≥0 × KilledDriver × (ℕ → DrivingArray) :=
    (x, t, p)
  have hf : Measurable f := measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have he : (fun p : KilledDriver × (ℕ → DrivingArray) => rootAssemblyMass q x t p.1 p.2) =
      (fun p : ℝ × ℝ≥0 × KilledDriver × (ℕ → DrivingArray) =>
        rootAssemblyMass q p.1 p.2.1 p.2.2.1 p.2.2.2) ∘ f := rfl
  rw [he]
  exact (measurable_rootAssemblyMass q).comp hf

/-- Reassembly of a fresh root and its daughter rows gives the original
population test under the full array law. -/
theorem lintegral_rootAssemblyMass {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) (q x : ℝ) (t : ℝ≥0)
    {H : ℝ≥0∞ → ℝ≥0∞} (hH : Measurable H) :
    let ν := μ.map (drivingArray h)
    let K := μ.map (fun w => drivingArray h w [])
    (∫⁻ d, ∫⁻ D, H (rootAssemblyMass q x t d D) ∂Measure.infinitePi (fun _ => ν) ∂K) =
      ∫⁻ D, H (reflectionMass q x t D) ∂ν := by
  let := (h.isDriver []).isProbabilityMeasure
  let ν := μ.map (drivingArray h)
  let K := μ.map (fun w => drivingArray h w [])
  let N := Measure.infinitePi fun _ : ℕ => ν
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_drivingArray h).aemeasurable).2 inferInstance
  let A (p : KilledDriver × (ℕ → DrivingArray)) := H (rootAssemblyMass q x t p.1 p.2)
  have hA : Measurable A := hH.comp (measurable_rootAssemblyMass_fixed q x t)
  change (∫⁻ d, ∫⁻ D, A (d, D) ∂N ∂K) = ∫⁻ D, H (reflectionMass q x t D) ∂ν
  have hmap : ν.map reflectionRootRows = K.prod N := map_reflectionRootRows h
  calc
    _ = ∫⁻ p, A p ∂K.prod N :=
      (lintegral_prod (μ := K) (ν := N) A hA.aemeasurable).symm
    _ = ∫⁻ p, A p ∂ν.map reflectionRootRows :=
      congrArg (fun m => ∫⁻ p, A p ∂m) hmap.symm
    _ = ∫⁻ D, A (reflectionRootRows D) ∂ν :=
      lintegral_map hA measurable_reflectionRootRows
    _ = _ := lintegral_congr fun D => congrArg H (rootAssemblyMass_rootRows q x t D)

/-- Ordinary branches in the stopped residual cell. -/
noncomputable def reflectionOrdinaryMass (q : ℝ) (t : ℝ≥0) (h : ReflectionHistory)
    (D : ℕ → DrivingArray) : ℝ≥0∞ :=
  ∑' j, reflectionWeight q t h (j + 2) * reflectionMass q 1 (reflectionAge t h (j + 2)) (D j)

theorem measurable_reflectionOrdinaryMass (q : ℝ) (t : ℝ≥0) :
    Measurable (Function.uncurry (reflectionOrdinaryMass q t)) :=
  Measurable.tsum fun i => ((measurable_reflectionWeight q t (i + 2)).comp measurable_fst).mul
    ((measurable_reflectionMass q).comp (measurable_const.prodMk
      (((measurable_reflectionAge t (i + 2)).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))))

theorem reflectionCutMass_prepend (q : ℝ) (t : ℝ≥0) (h : ReflectionHistory)
    (D : DrivingArray × DrivingArray × (ℕ → DrivingArray)) :
    reflectionCutMass q t h (prependReflectionRows D) =
      reflectionAtom q t h +
        (reflectionWeight q t h 0 * reflectionMass q 1 (t - h.1) D.1 +
          reflectionWeight q t h 1 * reflectionMass q 1 (t - h.1) D.2.1 +
            reflectionOrdinaryMass q t h D.2.2) := by
  unfold reflectionCutMass
  rw [tsum_eq_zero_add' ENNReal.summable, tsum_eq_zero_add' ENNReal.summable]
  simp only [prependReflectionRows, reflectionAge, reflectionBirth, ENNReal.toNNReal_coe]
  rw [add_assoc]
  rfl

/-- Root of a marked system, sampled without killing. -/
noncomputable def markedRoot {r : ℝ} (hr : 0 < r) (p : SpinePoint) : KilledDriver :=
  (spineDriver hr p, ⊤)

theorem measurable_markedRoot {r : ℝ} (hr : 0 < r) : Measurable (markedRoot hr) :=
  (measurable_spineDriver hr).prodMk measurable_const

/-- The cut test expressed using the actual restarted root and independent
rows for ordinary births and for the marked daughter. -/
noncomputable def cutAssemblyMass (q : ℝ) (t : ℝ≥0) (h : ReflectionHistory)
    (d : KilledDriver) (D : DrivingArray × (ℕ → DrivingArray) × (ℕ → DrivingArray)) : ℝ≥0∞ :=
  if t < h.1 then reflectionAtom q t h + reflectionOrdinaryMass q t h D.2.1
  else rootAssemblyMass q (reflectionSize h 0) (t - h.1) d D.2.2 +
    reflectionOrdinaryMass q t h D.2.1 +
      reflectionMass q (reflectionSize h 1) (t - h.1) D.1

theorem measurable_rootAssemblyMass_param {Ω : Type*} [MeasurableSpace Ω]
    (q : ℝ) {x : Ω → ℝ} {t : Ω → ℝ≥0} {d : Ω → KilledDriver} {D : Ω → ℕ → DrivingArray}
    (hx : Measurable x) (ht : Measurable t) (hd : Measurable d) (hD : Measurable D) :
    Measurable (fun w => rootAssemblyMass q (x w) (t w) (d w) (D w)) := by
  let f (w : Ω) : ℝ × ℝ≥0 × KilledDriver × (ℕ → DrivingArray) := (x w, t w, d w, D w)
  have hf : Measurable f := hx.prodMk (ht.prodMk (hd.prodMk hD))
  change Measurable ((fun p : ℝ × ℝ≥0 × KilledDriver × (ℕ → DrivingArray) =>
    rootAssemblyMass q p.1 p.2.1 p.2.2.1 p.2.2.2) ∘ f)
  exact (measurable_rootAssemblyMass q).comp hf

theorem measurable_reflectionMass_param {Ω : Type*} [MeasurableSpace Ω]
    (q : ℝ) {x : Ω → ℝ} {t : Ω → ℝ≥0} {D : Ω → DrivingArray}
    (hx : Measurable x) (ht : Measurable t) (hD : Measurable D) :
    Measurable (fun w => reflectionMass q (x w) (t w) (D w)) := by
  let f (w : Ω) : ℝ × ℝ≥0 × DrivingArray := (x w, t w, D w)
  have hf : Measurable f := hx.prodMk (ht.prodMk hD)
  change Measurable ((fun p : ℝ × ℝ≥0 × DrivingArray => reflectionMass q p.1 p.2.1 p.2.2) ∘ f)
  exact (measurable_reflectionMass q).comp hf

theorem measurable_reflectionOrdinaryMass_param {Ω : Type*} [MeasurableSpace Ω]
    (q : ℝ) (t : ℝ≥0) {k : Ω → ReflectionHistory} {D : Ω → ℕ → DrivingArray}
    (hk : Measurable k) (hD : Measurable D) :
    Measurable (fun w => reflectionOrdinaryMass q t (k w) (D w)) := by
  let f (w : Ω) : ReflectionHistory × (ℕ → DrivingArray) := (k w, D w)
  have hf : Measurable f := hk.prodMk hD
  change Measurable (Function.uncurry (reflectionOrdinaryMass q t) ∘ f)
  exact (measurable_reflectionOrdinaryMass q t).comp hf

end GrowthFragmentationMartingales.C67
