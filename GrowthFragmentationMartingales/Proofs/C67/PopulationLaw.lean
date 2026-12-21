/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.Index
public import GrowthFragmentationMartingales.Proofs.ExistsAreaMeasure
public import GrowthFragmentationMartingales.Proofs.Area.FiniteCut

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.C67

/-- The area law is the image of the homogeneous population observations
at integer times under the sequential liminf. -/
theorem map_genLimit_eq_map_homogeneous_liminf (h37 : Theorem3_7)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) {ωm ωp x : ℝ} (ha : c.IsAdmissible ωp)
    (hm : c.IsLowerRoot ωm ωp) (hx : 0 < x) (α : ℝ) :
    μ.map (fun w => genLimit α x (ξ w) (ζ w) ωm) =
      (μ.map (fun (w : Ω) (n : ℕ) => popSum 0 x (ξ w) (ζ w) ωm n)).map
        (fun s : ℕ → ℝ≥0∞ => liminf s atTop) := by
  obtain ⟨A, _, hA⟩ := existsAreaMeasure_proof c ωp ωm 0 x ha hm hx Ω μ ξ ζ h
  have hpop := ((h37 c ωp ωm 0 x ha hm hx Ω μ ξ ζ h A hA).2 le_rfl).2.2
  have hs : Measurable (fun (w : Ω) (n : ℕ) => popSum 0 x (ξ w) (ζ w) ωm n) :=
    measurable_pi_iff.mpr fun n => N26.measurable_popSum h 0 x ωm n
  have hliminf : Measurable (fun s : ℕ → ℝ≥0∞ => liminf s atTop) :=
    Measurable.liminf fun n => measurable_pi_apply n
  rw [Measure.map_map hliminf hs]
  apply Measure.map_congr
  filter_upwards [ae_genLimit_index_eq h α 0 x ωm, hpop] with w he ht
  have hNat : Tendsto (fun n : ℕ => (n : ℝ≥0)) atTop atTop := tendsto_natCast_atTop_atTop
  exact he.trans (ht.comp hNat).liminf_eq.symm

/-- Theorem 3.7 (`T3`) reduces area-law invariance to equality in law of the
homogeneous power-sum observations at integer times. -/
theorem map_genLimit_eq_of_homogeneous_law (h37 : Theorem3_7) {Ω₁ Ω₂ : Type}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    {c₁ c₂ : Characteristics} {ξ₁ : Ω₁ → Ulam → Path} {ξ₂ : Ω₂ → Ulam → Path}
    {ζ₁ : Ω₁ → Ulam → ℝ≥0∞} {ζ₂ : Ω₂ → Ulam → ℝ≥0∞}
    (h₁ : IsCellDriving c₁ ξ₁ ζ₁ μ₁) (h₂ : IsCellDriving c₂ ξ₂ ζ₂ μ₂) {ωm ωp x : ℝ}
    (ha₁ : c₁.IsAdmissible ωp) (ha₂ : c₂.IsAdmissible ωp)
    (hm₁ : c₁.IsLowerRoot ωm ωp) (hm₂ : c₂.IsLowerRoot ωm ωp) (hx : 0 < x)
    (hlaw : μ₁.map (fun (w : Ω₁) (n : ℕ) => popSum 0 x (ξ₁ w) (ζ₁ w) ωm n) =
      μ₂.map (fun (w : Ω₂) (n : ℕ) => popSum 0 x (ξ₂ w) (ζ₂ w) ωm n)) (α₁ α₂ : ℝ) :
    μ₁.map (fun w => genLimit α₁ x (ξ₁ w) (ζ₁ w) ωm) =
      μ₂.map (fun w => genLimit α₂ x (ξ₂ w) (ζ₂ w) ωm) := by
  rw [map_genLimit_eq_map_homogeneous_liminf h37 h₁ ha₁ hm₁ hx,
    map_genLimit_eq_map_homogeneous_liminf h37 h₂ ha₂ hm₂ hx, hlaw]

end GrowthFragmentationMartingales.C67
