/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.FiniteSideProduct
public import GrowthFragmentationMartingales.Proofs.T42.CompletionReduction

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

open N6

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {ξ : E → Path} {ζ : E → ℝ≥0∞}
variable {c : Characteristics} (hξ : IsDriver c ξ ζ μ) (α : ℝ)
variable {q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)

local notation "M" => (Measure.infinitePi fun _ : Ulam => μ)
local notation "Y" => (fun (W : Ulam → E) u => ξ (W u))
local notation "L" => (fun (W : Ulam → E) u => ζ (W u))

/-- The segment test may be the composition of any measurable tagged-path
test with concatenation. -/
theorem sideProduct_tiltedTree (x : PositiveMass) :
    SideProductFormula M Y L (tiltedTreeKernel hξ α hq hneg x) α x.1 := by
  let h := isCellDriving_iidTree hξ
  let P := tiltedTreeKernel hξ α hq hneg x
  let M' := Measure.map (drivingArray h) M
  let V := taggedData α x.1 Y L
  let hP := isTiltedLaw_tiltedTreeKernel hξ α x hq hneg
  let : Nonempty JumpCutIndex := ⟨(0, ⟨1, one_pos⟩)⟩
  obtain ⟨e, he⟩ := exists_surjective_nat JumpCutIndex
  obtain ⟨ev, hev, hevc⟩ := exists_measurable_cadlag_eval
  let D₀ : DrivingArray := fun _ => (⟨0, IsCadlag.const⟩, 0)
  intro S G hG B hB
  let G' := G ∘ concatPath ev
  have hG' : Measurable G' := hG.comp (measurable_concatPath hev)
  have hc : ∀ᵐ p ∂P, G' (V p).1 = G (taggedPath α x.1 (Y p.1) (L p.1) p.2) := by
    filter_upwards [ae_leafAncestor_birthTime_ne_top h hP] with p hp
    exact congrArg G (concat_taggedSegment_eq α x.1 (Y p.1) (L p.1) p.2
      (fun u => hξ.cadlag (p.1 u)) hp ev hevc)
  calc
    _ = ∫⁻ p, G' (V p).1 * ∏ l ∈ S, B l ((V p).2 l).1 ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hc] with p hp
      exact congrArg (· * ∏ l ∈ S, B l ((V p).2 l).1) hp.symm
    _ = ∫⁻ p, G' (V p).1 * ∏ l ∈ S, arrayPopMean α M' (B l) ((V p).2 l).2 ∂P :=
      lintegral_tiltedTree_finiteSideProduct hξ α hq hneg e he D₀ x S hG' hB
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hc] with p hp
      rw [hp]
      congr 1
      exact Finset.prod_congr rfl fun l _ =>
        arrayPopMean_drivingArray_eq h α ((V p).2 l).2 (hB l)

/-- The finite conditional product identity at any positive mass and either
root, under an arbitrary realization of the tilted cell system. -/
theorem sideProduct_of_isTiltedLaw {Ω : Type} [MeasurableSpace Ω]
    {ν : Measure Ω} {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {α x q : ℝ} {P : Measure (Ω × (ℕ → ℕ))}
    (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (h : IsCellDriving c ξ ζ ν) (hP : IsTiltedLaw α x ξ ζ ν q P) :
    SideProductFormula ν ξ ζ P α x := by
  let hξ := h.isDriver []
  let z : PositiveMass := ⟨x, hx⟩
  have hT := isTiltedLaw_tiltedTreeKernel hξ α z hq hneg
  have hf := sideProduct_tiltedTree hξ α hq hneg z
  intro S G hG B hB
  exact (sideProduct_iff_of_isCellDriving hx hq hneg h (isCellDriving_iidTree hξ)
    hP hT S hG hB).mpr (hf S G hG B hB)

end GrowthFragmentationMartingales.N21
