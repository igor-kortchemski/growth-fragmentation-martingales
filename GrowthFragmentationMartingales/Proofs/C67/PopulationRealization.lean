/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.EntranceAssembly
public import GrowthFragmentationMartingales.Proofs.T42.SideLawTransfer
public import GrowthFragmentationMartingales.Proofs.P66.CellIdentification
public import GrowthFragmentationMartingales.Proofs.C67.PopulationLaw
public import GrowthFragmentationMartingales.Proofs.C67.Admissible

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.C67

/-- The law of countably many population power sums depends only on the
characteristics and the index. -/
theorem map_popSum_eq_of_isCellDriving
    {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} {c : Characteristics}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {ξ' : Ω' → Ulam → Path} {ζ' : Ω' → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) (h' : IsCellDriving c ξ' ζ' μ')
    (α x q : ℝ) (t : I → ℝ≥0) :
    μ.map (fun w i => popSum α x (ξ w) (ζ w) q (t i)) =
      μ'.map (fun w i => popSum α x (ξ' w) (ζ' w) q (t i)) := by
  let F (d : N6.DrivingArray) (i : I) :=
    popSum α x (fun u => (d u).1.1) (fun u => (d u).2) q (t i)
  have hF : Measurable F := measurable_pi_iff.mpr fun i =>
    (N28.measurable_popSum_array α q).comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))
  change μ.map (F ∘ N6.drivingArray h) = μ'.map (F ∘ N6.drivingArray h')
  rw [← Measure.map_map hF (N6.measurable_drivingArray h),
    ← Measure.map_map hF (N6.measurable_drivingArray h'),
    N21.map_drivingArray_eq_of_isCellDriving h h']

/-- Locally largest realizations of one cumulant have the same homogeneous
population power sums. -/
theorem map_homogeneous_popSum_eq_of_kappaThetaCell {θ : ℝ} (hθ : 1 / 2 < θ)
    {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} {c c' : Characteristics}
    (hc : IsKappaThetaCell θ c) (hc' : IsKappaThetaCell θ c')
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {ξ' : Ω' → Ulam → Path} {ζ' : Ω' → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) (h' : IsCellDriving c' ξ' ζ' μ')
    (x q : ℝ) (t : I → ℝ≥0) :
    μ.map (fun w i => popSum 0 x (ξ w) (ζ w) q (t i)) =
      μ'.map (fun w i => popSum 0 x (ξ' w) (ζ' w) q (t i)) := by
  cases P66.kappaThetaCell_unique hθ hc hc'
  exact map_popSum_eq_of_isCellDriving h h' 0 x q t

/-- An interior shift is determined by the common cumulant on its finite
window, even for cells with unrestricted negative jump sizes. -/
theorem eq_shift_of_common_cumulant {c₁ c₂ d₁ d₂ : Characteristics} {θ w : ℝ}
    (hw : w ∈ Set.Ioo θ (2 * θ + 1))
    (h₁ : ∀ q ∈ Set.Ioo θ (2 * θ + 1), c₁.kappa q = (kappaTheta θ q : EReal))
    (h₂ : ∀ q ∈ Set.Ioo θ (2 * θ + 1), c₂.kappa q = (kappaTheta θ q : EReal))
    (hd₁ : d₁.IsShiftOf c₁ w) (hd₂ : d₂.IsShiftOf c₂ w) :
    d₁ = d₂ := by
  let r := 2 * θ + 1 - w
  have hr : 0 < r := sub_pos.mpr hw.2
  have hqr (q : ℝ) (hq : q ∈ Set.Ioo (r / 2) r) :
      0 ≤ q ∧ w + q ∈ Set.Ioo θ (2 * θ + 1) := by
    refine ⟨by linarith [hq.1], ?_, ?_⟩
    · linarith [hw.1, hq.1]
    · linarith [hq.2, show r = 2 * θ + 1 - w from rfl]
  apply T51.psi_eqOn_injective d₁ d₂ (a := r / 2) (b := r) (by linarith) (by linarith)
  · intro q hq
    obtain ⟨hq₀, hqwin⟩ := hqr q hq
    rw [hd₁ q hq₀, add_comm q w, h₁ _ hqwin]
    exact EReal.coe_ne_top _
  · intro q hq
    obtain ⟨hq₀, hqwin⟩ := hqr q hq
    rw [hd₁ q hq₀, hd₂ q hq₀, add_comm q w, h₁ _ hqwin, h₂ _ hqwin]

/-- The locally largest realizations of one cumulant have the same area law
at every self-similarity index, by Theorem 3.7 (T3). -/
theorem map_genLimit_eq_of_kappaThetaCell (h37 : Theorem3_7) {θ : ℝ} (hθ : 1 / 2 < θ)
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} {c c' : Characteristics}
    (hc : IsKappaThetaCell θ c) (hc' : IsKappaThetaCell θ c')
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {ξ' : Ω' → Ulam → Path} {ζ' : Ω' → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) (h' : IsCellDriving c' ξ' ζ' μ')
    {x : ℝ} (hx : 0 < x) (α α' : ℝ) :
    μ.map (fun w => genLimit α x (ξ w) (ζ w) (θ + 1 / 2)) =
      μ'.map (fun w => genLimit α' x (ξ' w) (ζ' w) (θ + 1 / 2)) := by
  obtain ⟨ha, hm⟩ := admissible_of_kappaTheta (h.isDriver []) hθ hc.2.2
  obtain ⟨ha', hm'⟩ := admissible_of_kappaTheta (h'.isDriver []) hθ hc'.2.2
  exact map_genLimit_eq_of_homogeneous_law h37 h h' ha ha' hm hm' hx
    (map_homogeneous_popSum_eq_of_kappaThetaCell hθ hc hc' h h' x (θ + 1 / 2)
      (fun n : ℕ => n)) α α'

end GrowthFragmentationMartingales.C67
