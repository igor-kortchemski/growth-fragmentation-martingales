/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section4
public import GrowthFragmentationMartingales.Proofs.T42.TaggedLaw
public import GrowthFragmentationMartingales.Proofs.T42.ReassembledTilt
public import GrowthFragmentationMartingales.Proofs.T42.SideProductTransfer

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

/-- The frozen P7 product identity with a variable starting mass. -/
@[expose] def SideProductFormula {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞)
    (P : Measure (Ω × (ℕ → ℕ))) (α x : ℝ) : Prop :=
  ∀ (S : Finset (ℕ × ℕ)) (G : (ℝ≥0 → ℝ × ℕ) → ℝ≥0∞), Measurable G →
  ∀ H : ℕ × ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞, (∀ l, Measurable (H l)) →
    (∫⁻ p, G (taggedPath α x (ξ p.1) (ζ p.1) p.2) *
      ∏ l ∈ S, H l (sideFamily α x (ξ p.1) (ζ p.1) p.2 l.1 l.2) ∂P) =
    ∫⁻ p, G (taggedPath α x (ξ p.1) (ζ p.1) p.2) *
      ∏ l ∈ S, ∫⁻ w, H l (pop α (labelJumpSize α x (ξ p.1) (ζ p.1) p.2 l.1 l.2)
        (ξ w) (ζ w)) ∂μ ∂P

/-- It suffices to prove the finite P7 product formula on reassembled
trees. The driver and tilted law in Theorem 4.2 are arbitrary. -/
theorem theorem4_2_of_reassembledSideProduct
    (hs : ∀ {E : Type} [MeasurableSpace E] {μ : Measure E} {c : Characteristics}
      {ξ : E → Path} {ζ : E → ℝ≥0∞} (hξ : IsDriver c ξ ζ μ) (α q : ℝ)
      (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0),
      SideProductFormula (Measure.infinitePi fun _ : Ulam => μ)
        (fun (W : Ulam → E) u => ξ (W u)) (fun W u => ζ (W u))
        (reassembledTilt hξ α ⟨1, one_pos⟩ hq hneg) α 1) :
    Theorem4_2 := by
  intro c q α hc Ω _ μ ξ ζ h P hP Ω' _ ν η N hη
  refine ⟨fun _ hG => lintegral_taggedPath_eq_spinePath hc h hP hη hG, ?_⟩
  let hξ := h.isDriver []
  have hq : c.IsRoot q := ⟨hc.2.1.le, hc.2.2.2.1⟩
  let x : PositiveMass := ⟨1, one_pos⟩
  have hR := isTiltedLaw_reassembledTilt hξ α x hq hc.1
  intro S G hG H hH
  exact (sideProduct_iff_of_isCellDriving one_pos hq hc.1 h
    (isCellDriving_iidTree hξ) hP hR S hG hH).mpr (hs hξ α q hq hc.1 S G hG H hH)

end GrowthFragmentationMartingales.N21
