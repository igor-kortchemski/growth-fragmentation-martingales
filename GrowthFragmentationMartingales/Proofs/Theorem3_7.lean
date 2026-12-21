/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.ExistsAreaMeasure
public import GrowthFragmentationMartingales.Proofs.Area.FiniteCut
public import GrowthFragmentationMartingales.Proofs.Area.LowerMoments
public import GrowthFragmentationMartingales.Proofs.Area.LowerLimit
public import GrowthFragmentationMartingales.Proofs.Area.AreaConditioning
public import GrowthFragmentationMartingales.Proofs.Area.Nonexplosion
public import GrowthFragmentationMartingales.Proofs.Area.AreaProjection
public import GrowthFragmentationMartingales.Proofs.Area.PopulationMoments
public import GrowthFragmentationMartingales.Proofs.Area.TimeLimit
public import GrowthFragmentationMartingales.Proofs.Area.TerminalLimit
public import GrowthFragmentationMartingales.Proofs.Area.GenerationTail
public import GrowthFragmentationMartingales.Proofs.Area.RealTime
public import GrowthFragmentationMartingales.Proofs.Area.BornReduction
public import GrowthFragmentationMartingales.Proofs.Area.CompensatorLimit

/-! # Intrinsic area and leaf birth times in Theorem 3.7 (`T3`)

Part (i) uses the finite-cut identity and the enriched-past measurability of the
born area, obtained from the compensators of the generation birth weights.
Part (ii) uses the uniform population moment bounds and the limit along all real times.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N26

open N20

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- The area measures appearing in Theorem 3.7 have finite total mass almost surely. -/
theorem ae_areaMeasure_finite (h : IsCellDriving c ξ ζ μ) {q x : ℝ} (hq : c.IsRoot q)
    (hneg : c.levy (Iio 0) ≠ 0) (hx : 0 < x) (α : ℝ) {A : Ω → Measure (ℕ → ℕ)}
    (hA : ∀ᵐ w ∂μ, IsAreaMeasure α x (ξ w) (ζ w) q (A w)) :
    ∀ᵐ w ∂μ, IsFiniteMeasure (A w) := by
  filter_upwards [hA, ae_descendantMass_spec h hq hneg hx α] with w hw hs
  have ht := ((isAreaMeasure_iff_subtree α x q (ξ w) (ζ w) (A w)).mp hw [])
  have he : leafCylinder [] = univ := by ext ℓ; simp [leafCylinder, leafAncestor]
  have hh : A w univ = descendantMass α x q (ξ w) (ζ w) [] :=
    he ▸ tendsto_nhds_unique ht (hs []).1
  exact ⟨hh ▸ (hs []).2.1.lt_top⟩

/-- The area measure is almost surely unique, including for families without an imposed
measurability assumption. -/
theorem ae_areaMeasure_eq (h : IsCellDriving c ξ ζ μ) {q x : ℝ} (hq : c.IsRoot q)
    (hneg : c.levy (Iio 0) ≠ 0) (hx : 0 < x) (α : ℝ) {A B : Ω → Measure (ℕ → ℕ)}
    (hA : ∀ᵐ w ∂μ, IsAreaMeasure α x (ξ w) (ζ w) q (A w))
    (hB : ∀ᵐ w ∂μ, IsAreaMeasure α x (ξ w) (ζ w) q (B w)) : A =ᵐ[μ] B := by
  filter_upwards [hA, hB, ae_areaMeasure_finite h hq hneg hx α hA] with w h₁ h₂ hfin
  exact measure_ext_leafCylinder fun u => tendsto_nhds_unique
    ((isAreaMeasure_iff_subtree α x q (ξ w) (ζ w) (A w)).mp h₁ u)
    ((isAreaMeasure_iff_subtree α x q (ξ w) (ζ w) (B w)).mp h₂ u)

/-- The finite-generation birth events approximate the area of leaves born by `t`. -/
theorem ae_tendsto_areaMeasure_bornCylinderEvent (h : IsCellDriving c ξ ζ μ) {q x : ℝ}
    (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) (hx : 0 < x) (α : ℝ)
    {A : Ω → Measure (ℕ → ℕ)} (hA : ∀ᵐ w ∂μ, IsAreaMeasure α x (ξ w) (ζ w) q (A w)) :
    ∀ᵐ w ∂μ, ∀ t : ℝ≥0, Tendsto (fun n => (A w) (bornCylinderEvent α x (ξ w) (ζ w) t n))
      atTop (𝓝 ((A w) {ℓ | leafBirthTime α x (ξ w) (ζ w) ℓ ≤ t})) := by
  filter_upwards [ae_areaMeasure_finite h hq hneg hx α hA] with w hw
  intro t
  exact tendsto_measure_bornCylinderEvent (A w) α x (ξ w) (ζ w) t

/-- The uniform population moment bound of Theorem 3.7 (`T3`) for orders at most one. -/
theorem popSum_moment_le_one (h : IsCellDriving c ξ ζ μ) {α q x p : ℝ} (hq : c.IsRoot q)
    (hneg : c.levy (Iio 0) ≠ 0) (hx : 0 < x) (hp : 0 < p) (hp₁ : p ≤ 1) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t : ℝ≥0, ∫⁻ w, popSum α x (ξ w) (ζ w) q t ^ p ∂μ ≤ C := by
  have := (h.isDriver []).isProbabilityMeasure
  refine ⟨1 + ENNReal.ofReal (x ^ q), ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩,
    fun t => ?_⟩
  have he (z : ℝ≥0∞) : z ^ p ≤ 1 + z := by
    rcases le_total z 1 with hz | hz
    · exact (ENNReal.rpow_le_one hz hp.le).trans le_self_add
    · calc
        z ^ p ≤ z ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le hz hp₁
        _ = z := ENNReal.rpow_one _
        _ ≤ 1 + z := le_add_self
  calc
    _ ≤ ∫⁻ w, 1 + popSum α x (ξ w) (ζ w) q t ∂μ := lintegral_mono fun w => he _
    _ = 1 + ∫⁻ w, popSum α x (ξ w) (ζ w) q t ∂μ := by rw [lintegral_add_left measurable_const]; simp
    _ ≤ _ := add_le_add_right (lintegral_popSum_le h hq hneg hx t) _

/-- The full uniform population moment clause in Theorem 3.7 (`T3`). -/
theorem popSum_moments_bdd_of_nonneg {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) {α x m p : ℝ}
    (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hx : 0 < x) (hα : 0 ≤ α)
    {A : Ω → Measure (ℕ → ℕ)} (hA : ∀ᵐ w ∂μ, IsAreaMeasure α x (ξ w) (ζ w) m (A w)) :
    ∀ r : ℝ, 0 < r → r < p / m →
      ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t : ℝ≥0, ∫⁻ w, popSum α x (ξ w) (ζ w) m t ^ r ∂μ ≤ C := by
  intro r hr hrp
  rcases le_or_gt r 1 with h₁ | h₁
  · exact popSum_moment_le_one h ⟨hm.1.le, hm.2.2.1⟩ ha.1 hx hr h₁
  · exact popSum_moment_one_lt h ha hm hx hα h₁ hrp hA

/-- Part (ii) of Theorem 3.7 (`T3`), in the form of the frozen statement. -/
theorem theorem3_7_part_ii (c : Characteristics) (ωp ωm α x : ℝ) (ha : c.IsAdmissible ωp)
    (hm : c.IsLowerRoot ωm ωp) (hx : 0 < x) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞) (h : IsCellDriving c ξ ζ μ)
    (A : Ω → Measure (ℕ → ℕ)) (hA : ∀ᵐ w ∂μ, IsAreaMeasure α x (ξ w) (ζ w) ωm (A w)) :
    0 ≤ α →
      (∀ᵐ w ∂μ, A w {ℓ | leafBirthTime α x (ξ w) (ζ w) ℓ < ⊤} = 0) ∧
      (∀ p : ℝ, 0 < p → p < ωp / ωm →
        ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t : ℝ≥0, ∫⁻ w, popSum α x (ξ w) (ζ w) ωm t ^ p ∂μ ≤ C) ∧
      ∀ᵐ w ∂μ, Tendsto (fun t : ℝ≥0 => popSum α x (ξ w) (ζ w) ωm t) atTop
        (𝓝 (genLimit α x (ξ w) (ζ w) ωm)) := fun hα =>
  ⟨ae_areaMeasure_finiteTime_eq_zero h ha hm hx hα hA,
    popSum_moments_bdd_of_nonneg h ha hm hx hα hA,
    ae_popSum_tendsto_genLimit h ha hm hx hα hA⟩

/-- Theorem 3.7 (`T3`) follows from the almost everywhere measurability, in the enriched past at
a time `t`, of the birth weight of each generation born by `t` (only needed at negative index). -/
theorem theorem3_7_of_bornBirthMass_measurable
    (hmeas : ∀ (c : Characteristics) (ωp ωm α x : ℝ), c.IsAdmissible ωp →
      c.IsLowerRoot ωm ωp → 0 < x → α < 0 →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
        (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ → ∀ (t : ℝ≥0) (n : ℕ),
          AEStronglyMeasurable[enrichedFiltration α x ξ ζ t]
            (fun w => (bornBirthMass α x ωm (ξ w) (ζ w) t n).toReal) μ) :
    Theorem3_7 := by
  intro c ωp ωm α x ha hm hx Ω mΩ μ ξ ζ h A hA
  refine ⟨fun t => ?_, theorem3_7_part_ii c ωp ωm α x ha hm hx Ω μ ξ ζ h A hA⟩
  rcases le_or_gt 0 α with hα | hα
  · exact condExp_genLimit_eq_area_add_popSum_of_nonneg h ha hm hx hα hA t
  · exact condExp_genLimit_eq_area_add_popSum_of_measurable h ha hm hx hA t
      (hmeas c ωp ωm α x ha hm hx hα Ω μ ξ ζ h t)

/-- Theorem 3.7 (`T3`). -/
theorem theorem3_7_proof : Theorem3_7 := by
  intro c ωp ωm α x ha hm hx Ω mΩ μ ξ ζ h A hA
  refine ⟨fun t => ?_, theorem3_7_part_ii c ωp ωm α x ha hm hx Ω μ ξ ζ h A hA⟩
  filter_upwards [condExp_genLimit_eq_condExp_bornArea_add_popSum h ha hm hx t hA,
    condExp_bornArea_eq_of_compensator h ha hm hx hA t,
    ae_bornArea_eq_measure h ⟨hm.1.le, hm.2.2.1⟩ ha.1 hx hA] with w h₁ h₂ h₃
  rw [h₁, h₂, h₃ t]

end GrowthFragmentationMartingales.N26
