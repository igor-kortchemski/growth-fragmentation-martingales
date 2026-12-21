/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.TreeSampling
public import GrowthFragmentationMartingales.Proofs.T42.TiltedSubtreeHistory

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

open N6

/-- Genealogical filtration commutes with pulling the driver samples back
along an arbitrary map. -/
theorem genFiltration_comp_eq {A C : Type*} [MeasurableSpace A] [MeasurableSpace C]
    (α x : ℝ) (ξ : C → Ulam → Path) (ζ : C → Ulam → ℝ≥0∞) (n : ℕ) (g : A → C) :
    genFiltration α x (ξ ∘ g) (ζ ∘ g) n =
      MeasurableSpace.comap g (genFiltration α x ξ ζ n) := by
  simp only [genFiltration, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

theorem measurable_genFiltration_comp {A C : Type*} [MeasurableSpace A] [MeasurableSpace C]
    {α x : ℝ} {ξ : C → Ulam → Path} {ζ : C → Ulam → ℝ≥0∞} {n : ℕ} {F : C → ℝ≥0∞}
    (hF : Measurable[genFiltration α x ξ ζ n] F) (g : A → C) :
    Measurable[genFiltration α x (ξ ∘ g) (ζ ∘ g) n] (F ∘ g) := by
  rw [genFiltration_comp_eq]
  exact hF.comp (Measurable.of_comap_le le_rfl)

/-- At fixed root and off-tag rows, the raw sample version of the subtree
history restriction uses the genealogy relative to the selected birth. -/
theorem genFiltration_assembleSamples_le {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {ξ : E → Path} {ζ : E → ℝ≥0∞} {c : Characteristics}
    (hξ : IsDriver c ξ ζ μ) (α x : ℝ) (d : E) (D : ℕ → Ulam → E) (j n : ℕ) :
    let z := negJumpSize (cellProcess α x (ξ d) (ζ d)) j
    let Y (W : Ulam → E) := assembleTreeSamples d (fun k => if k = j then W else D k)
    genFiltration α x (fun W v => ξ (Y W v)) (fun W v => ζ (Y W v)) (n + 1) ≤
      genFiltration α z (fun W v => ξ (W v)) (fun W v => ζ (W v)) n := by
  let k (v : E) : KilledDriver := (N4.driverPath hξ v, ζ v)
  let K (W : Ulam → E) : DrivingArray := fun v => k (W v)
  let d' := k d
  let D' := fun j => K (D j)
  let Y' (W : DrivingArray) := assembleDrivers d' (fun a => if a = j then W else D' a)
  have he (W : Ulam → E) : K (assembleTreeSamples d (fun a => if a = j then W else D a)) = Y' (K W) := by
    funext u
    by_cases hn : u = []
    · subst u
      rfl
    · have h := List.dropLast_append_getLast hn
      nth_rw 1 2 [← h]
      simp only [K, Y', assembleTreeSamples_append, assembleDrivers_append]
      split_ifs <;> rfl
  have hh := MeasurableSpace.comap_mono (g := K) (genFiltration_assemble_ite_le α x d' D' j n)
  dsimp only at hh
  rw [← genFiltration_comp_eq, ← genFiltration_comp_eq] at hh
  change genFiltration α x (fun W v => (Y' (K W) v).1.1) (fun W v => (Y' (K W) v).2) (n + 1) ≤
    genFiltration α (negJumpSize (cellProcess α x (ξ d) (ζ d)) j)
      (fun W v => ξ (W v)) (fun W v => ζ (W v)) n at hh
  simp_rw [← he] at hh
  exact hh

/-- Reassembly changes no driver in the chosen subtree, including its initial
birth mark computed by the mother. -/
theorem cell_assembleSamples_daughter {E : Type*} (ξ : E → Path) (ζ : E → ℝ≥0∞)
    (α x : ℝ) (d : E) (D : ℕ → Ulam → E) (j : ℕ) (u : Ulam) :
    let Y := assembleTreeSamples d D
    cell α x (fun v => ξ (Y v)) (fun v => ζ (Y v)) (u ++ [j]) =
      cell α (negJumpSize (cellProcess α x (ξ d) (ζ d)) j)
        (fun v => ξ (D j v)) (fun v => ζ (D j v)) u := by
  dsimp only
  rw [cell_subtree]
  simp only [initialSize, cell, assembleTreeSamples_nil, assembleTreeSamples_append]

/-- At fixed mother and off-tag rows, the tilted subtree cylinder weighted
by the selected birth has exactly the deeper unnormalized cylinder weight. -/
theorem lintegral_treeKernel_subtreeCylinder {E : Type} [MeasurableSpace E]
    {μ : Measure E} {ξ : E → Path} {ζ : E → ℝ≥0∞} {c : Characteristics}
    (hξ : IsDriver c ξ ζ μ) {α x q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (d : E) (D : ℕ → Ulam → E) (j : ℕ) {n : ℕ} {u : Ulam} (hu : u.length = n + 1)
    {F : (Ulam → E) → ℝ≥0∞} :
    let z := negJumpSize (cellProcess α x (ξ d) (ζ d)) j
    let Y (W : Ulam → E) := assembleTreeSamples d (fun k => if k = j then W else D k)
    (hz : 0 < z) →
    Measurable[genFiltration α x (fun W v => ξ (Y W v)) (fun W v => ζ (Y W v)) (n + 1)] F →
    N20.birthWeight q z * (∫⁻ p in {p | leafAncestor p.2 (n + 1) = u}, F p.1
      ∂tiltedTreeKernel hξ α hq hneg ⟨z, hz⟩) =
      ∫⁻ W, N20.birthWeight q (cell α x (fun v => ξ (Y W v)) (fun v => ζ (Y W v)) (u ++ [j]) 0) *
        F W ∂(Measure.infinitePi fun _ : Ulam => μ) := by
  intro z Y hz hF
  have hh := lintegral_tiltedCylinder (isCellDriving_iidTree hξ)
    (isTiltedLaw_tiltedTreeKernel hξ α ⟨z, hz⟩ hq hneg) hu
    (hF.mono (genFiltration_assembleSamples_le hξ α x d D j n) le_rfl)
  have hzpow := Real.rpow_pos_of_pos hz q
  rw [hh, ← mul_assoc, N20.birthWeight, ite_eq_left hz, Real.rpow_neg hz.le,
    ENNReal.ofReal_inv_of_pos hzpow,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hzpow).ne' ENNReal.ofReal_ne_top, one_mul]
  apply lintegral_congr
  intro W
  have he := cell_assembleSamples_daughter ξ ζ α x d (fun k => if k = j then W else D k) j u
  simp only [ite_true] at he
  change _ = N20.birthWeight q (cell α x
    (fun v => ξ (assembleTreeSamples d (fun k => if k = j then W else D k) v))
    (fun v => ζ (assembleTreeSamples d (fun k => if k = j then W else D k) v)) (u ++ [j]) 0) * F W
  rw [he]
  rfl

end GrowthFragmentationMartingales.N21
