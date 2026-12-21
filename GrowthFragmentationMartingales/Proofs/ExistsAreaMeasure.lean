/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.Area.Extension
public import GrowthFragmentationMartingales.Proofs.Area.Descendants
public import GrowthFragmentationMartingales.Proofs.Area.Consistency
public import GrowthFragmentationMartingales.Proofs.P41.CellObservations

/-! # Construction of the intrinsic area measure -/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace GrowthFragmentationMartingales.N26

open N6 N20

/-- The intrinsic mass assigned to a cylinder is the liminf of its rooted generation sums. -/
@[expose] noncomputable def descendantMass (α x q : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) (u : Ulam) :
    ℝ≥0∞ :=
  liminf (fun n => genSum α (initialSize α x y l u) (fun v => y (v ++ u))
    (fun v => l (v ++ u)) q n) atTop

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

theorem measurable_descendantMass (h : IsCellDriving c ξ ζ μ) (α x q : ℝ) (u : Ulam) :
    Measurable (fun w => descendantMass α x q (ξ w) (ζ w) u) := by
  apply Measurable.liminf
  intro n
  simp_rw [← tsum_descendant_eq_genSum]
  exact Measurable.tsum fun v => (measurable_birthWeight q).comp (measurable_cell_eval h α x v 0)

/-- Subtree convergence to finite consistent limits suffices to construct the intrinsic area. -/
theorem existsAreaMeasure_of_subtreeLimits (h : IsCellDriving c ξ ζ μ) (α x q : ℝ)
    (hlim : ∀ᵐ w ∂μ, ∀ u : Ulam, Tendsto (fun n => genSum α
      (initialSize α x (ξ w) (ζ w) u) (fun v => ξ w (v ++ u)) (fun v => ζ w (v ++ u)) q n)
      atTop (𝓝 (descendantMass α x q (ξ w) (ζ w) u)))
    (hfin : ∀ᵐ w ∂μ, ∀ u, descendantMass α x q (ξ w) (ζ w) u ≠ ⊤)
    (hcon : ∀ᵐ w ∂μ, ∀ u, descendantMass α x q (ξ w) (ζ w) u =
      ∑' j : ℕ, descendantMass α x q (ξ w) (ζ w) (j :: u)) :
    ∃ A : Ω → Measure (ℕ → ℕ), Measurable A ∧ ∀ᵐ w ∂μ, IsAreaMeasure α x (ξ w) (ζ w) q (A w) := by
  obtain ⟨A, hA, hc⟩ := exists_measurable_boundaryMeasure _ (measurable_descendantMass h α x q)
  refine ⟨A, hA, ?_⟩
  filter_upwards [hlim, hfin, hcon] with w hw hf hs
  refine (isAreaMeasure_iff_subtree α x q (ξ w) (ζ w) (A w)).mpr fun u => ?_
  rw [hc w hf hs u]
  exact hw u

/-- The area cylinder masses simultaneously converge, are finite, and are consistent. -/
theorem ae_descendantMass_spec (h : IsCellDriving c ξ ζ μ) {q x : ℝ} (hq : c.IsRoot q)
    (hneg : c.levy (Iio 0) ≠ 0) (hx : 0 < x) (α : ℝ) :
    ∀ᵐ w ∂μ, ∀ u : Ulam,
      Tendsto (fun n => genSum α (initialSize α x (ξ w) (ζ w) u)
        (fun v => ξ w (v ++ u)) (fun v => ζ w (v ++ u)) q n)
        atTop (𝓝 (descendantMass α x q (ξ w) (ζ w) u)) ∧
      descendantMass α x q (ξ w) (ζ w) u ≠ ⊤ ∧
      descendantMass α x q (ξ w) (ζ w) u = ∑' j : ℕ, descendantMass α x q (ξ w) (ζ w) (j :: u) := by
  filter_upwards [ae_all_iff.mpr fun u => ae_generationBirthMass_tendsto (isCellDriving_subtree h u) hq hneg α,
    ae_all_iff.mpr fun u => ae_generationBirthMass_eq_genSum (isCellDriving_subtree h u) α q,
    ae_all_iff.mpr fun u => ae_unitBirthLimit_eq_tsum (isCellDriving_subtree h u) hq hneg α]
    with w hlim heq hcon
  let D (u : Ulam) : DrivingArray := fun v => drivingArray h w (v ++ u)
  let z (u : Ulam) := initialSize α x (ξ w) (ζ w) u
  let Q (u : Ulam) (n : ℕ) := genSum α (z u) (fun v => ξ w (v ++ u)) (fun v => ζ w (v ++ u)) q n
  let b (u : Ulam) := birthWeight q (z u)
  let W := unitBirthLimit α q
  have hz (u : Ulam) : 0 ≤ z u := initialSize_nonneg hx.le _ _ u
  have ht (u : Ulam) : Tendsto (Q u) atTop (𝓝 (b u * W (D u))) :=
    ((hlim u).2 _ (hz u)).congr (fun n => heq u (z u) n)
  have he (u : Ulam) : descendantMass α x q (ξ w) (ζ w) u = b u * W (D u) := (ht u).liminf_eq
  have hd (u : Ulam) (j : ℕ) :
      z (j :: u) = z u * negJumpSize (motherPath α 1 (D u [])) j := by
    change negJumpSize (cell α x (ξ w) (ζ w) u) j = _
    have hc : cell α x (ξ w) (ζ w) u = cellProcess α (z u) (ξ w u) (ζ w u) := by cases u <;> rfl
    rw [hc, negJumpSize_cellProcess_eq_mul ((h.isDriver u).cadlag w) (hz u)]
    rfl
  have hb (u : Ulam) (j : ℕ) : b (j :: u) = b u * birthWeight q (negJumpSize (motherPath α 1 (D u [])) j) := by
    change birthWeight q (z (j :: u)) = _
    rw [hd, birthWeight_mul q (hz u)]
    rcases negJumpSize_eq_zero_or_pos (motherPath α 1 (D u [])) j with hh | hh
    · simp [hh]
    · exact hh.le
  intro u
  refine ⟨he u ▸ ht u, ?_, ?_⟩
  · rw [he]
    have hbu : b u ≠ ⊤ := by by_cases h : 0 < z u <;> simp [b, birthWeight, h]
    exact ENNReal.mul_ne_top hbu (hlim u).1
  · simp_rw [he]
    have hc : W (D u) = ∑' j : ℕ, birthWeight q (negJumpSize (motherPath α 1 (D u [])) j) *
        W (fun v => D u (v ++ [j])) := hcon u
    conv_lhs => rw [hc]
    have hD (j : ℕ) : (fun v => D u (v ++ [j])) = D (j :: u) :=
      funext fun v => congrArg (drivingArray h w) (List.append_assoc v [j] u)
    simp only [hD]
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun j => by rw [hb, mul_assoc]

end GrowthFragmentationMartingales.N26

namespace GrowthFragmentationMartingales

/-- The intrinsic area measure exists as a measurable family of finite measures. -/
theorem existsAreaMeasure_proof : ExistsAreaMeasure := by
  intro c ωp ωm α x ha hm hx Ω _ μ ξ ζ h
  have hs := N26.ae_descendantMass_spec h (q := ωm) ⟨hm.1.le, hm.2.2.1⟩ ha.1 hx α
  exact N26.existsAreaMeasure_of_subtreeLimits h α x ωm
    (hs.mono fun _ hw u => (hw u).1) (hs.mono fun _ hw u => (hw u).2.1)
    (hs.mono fun _ hw u => (hw u).2.2)

end GrowthFragmentationMartingales
