/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.CompareSegments
public import GrowthFragmentationMartingales.Proofs.T42.Concatenate
public import Mathlib.MeasureTheory.Constructions.Projective

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

open N13 (SpinePoint ZeroDriver markedSwitchLaw daughterMarkProbability)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
    {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}

/-- The whole physical segment sequence of the tilted transcript and the
canonical marked spine have the same evaluation law. -/
theorem map_rowSegment_eq_spineSegment {Q : Measure ZeroDriver} {α x w r : ℝ} (hx : 0 < x)
    (hw : 0 < w) (hroot : c.kappa w = 0)
    (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) (hr : 0 < r)
    (hstrip : ∀ q ∈ Icc 0 r, c.Psi (q + w) ≠ ⊤) (hξ : IsDriver c ξ ζ μ) {hexp}
    (hη : IsDriver (N13.esscherCharacteristics c w hw (hroot.symm ▸ EReal.zero_ne_top) hexp)
      (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q) :
    let rate := -(c.Psi w).toReal
    let J := daughterMarkProbability c w ⟨hw.le, hroot⟩ hneg
    let M := Q.prod (markedSwitchLaw J)
    (N20.taggedRowTrajectory hξ α x ⟨hw.le, hroot⟩ hneg).map (rowSegment hξ α x) =
      M.map (fun p => spineSegment rate α (x, p)) := by
  let hw' : c.IsRoot w := ⟨hw.le, hroot⟩
  let rate := -(c.Psi w).toReal
  let J := daughterMarkProbability c w hw' hneg
  let M := Q.prod (markedSwitchLaw J)
  let T := N20.taggedRowTrajectory hξ α x hw' hneg
  let X := rowSegment hξ α x
  let Y (p : SpinePoint) := spineSegment rate α (x, p)
  let := N20.isProbabilityMeasure_taggedRowTrajectory hξ α x hw' hneg
  have hX : Measurable X := Measurable.of_eval (measurable_rowSegment hξ α x)
  have hY : Measurable Y := Measurable.of_eval fun n => (measurable_spineSegment rate α n).comp
    (measurable_const.prodMk measurable_id)
  let P (I : Finset ℕ) := T.map (fun p (i : I) => X p i)
  have (I : Finset ℕ) : IsProbabilityMeasure (P I) := by
    dsimp [P]
    infer_instance
  have hT : IsProjectiveLimit (T.map X) P := by
    intro I
    rw [Measure.map_map (Finset.measurable_restrict I) hX]
    rfl
  have hM : IsProjectiveLimit (M.map Y) P := by
    intro I
    rw [Measure.map_map (Finset.measurable_restrict I) hY]
    let n := I.sup id + 1
    let idx (i : I) : Fin n := ⟨i.1, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2)⟩
    let read (p : Fin n → TagSegment) (i : I) := p (idx i)
    have hread : Measurable read := Measurable.of_eval fun i => measurable_pi_apply (idx i)
    ext S hS
    let F (z : I → TagSegment) := S.indicator (fun _ => (1 : ℝ≥0∞)) z
    have hF : Measurable F := measurable_const.indicator hS
    have he := lintegral_rowPrefix_eq_spinePrefix (α := α) hx hw hroot hneg hr hstrip hξ hη n (hF.comp hread)
    let cutX := I.restrict ∘ X
    let cutY := I.restrict ∘ Y
    have hcX : Measurable cutX := (Finset.measurable_restrict I).comp hX
    have hcY : Measurable cutY := (Finset.measurable_restrict I).comp hY
    change (∫⁻ p, F (cutX p) ∂T) = ∫⁻ p, F (cutY p) ∂M at he
    rw [← lintegral_map hF hcX, ← lintegral_map hF hcY] at he
    change (∫⁻ p, S.indicator (1 : (I → TagSegment) → ℝ≥0∞) p ∂T.map cutX) =
      ∫⁻ p, S.indicator (1 : (I → TagSegment) → ℝ≥0∞) p ∂M.map cutY at he
    rw [lintegral_indicator_one hS, lintegral_indicator_one hS] at he
    exact he.symm
  exact hT.unique hM

/-- Concatenating the canonical segment sequences gives the same path law,
including for tests depending on several observation times at once. -/
theorem lintegral_concat_row_eq_spine {Q : Measure ZeroDriver} {α x w r : ℝ} (hx : 0 < x)
    (hw : 0 < w) (hroot : c.kappa w = 0)
    (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) (hr : 0 < r)
    (hstrip : ∀ q ∈ Icc 0 r, c.Psi (q + w) ≠ ⊤) (hξ : IsDriver c ξ ζ μ) {hexp}
    (hη : IsDriver (N13.esscherCharacteristics c w hw (hroot.symm ▸ EReal.zero_ne_top) hexp)
      (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    {E : Path × ℝ≥0 → ℝ} (hE : Measurable E)
    {G : (ℝ≥0 → ℝ × ℕ) → ℝ≥0∞} (hG : Measurable G) :
    let rate := -(c.Psi w).toReal
    let J := daughterMarkProbability c w ⟨hw.le, hroot⟩ hneg
    let M := Q.prod (markedSwitchLaw J)
    (∫⁻ r, G (concatPath E (rowSegment hξ α x r))
        ∂N20.taggedRowTrajectory hξ α x ⟨hw.le, hroot⟩ hneg) =
      ∫⁻ p, G (concatPath E (spineSegment rate α (x, p))) ∂M := by
  let rate := -(c.Psi w).toReal
  let J := daughterMarkProbability c w ⟨hw.le, hroot⟩ hneg
  let M := Q.prod (markedSwitchLaw J)
  let T := N20.taggedRowTrajectory hξ α x ⟨hw.le, hroot⟩ hneg
  let X := rowSegment hξ α x
  let Y (p : SpinePoint) := spineSegment rate α (x, p)
  let F := G ∘ concatPath E
  have hX : Measurable X := Measurable.of_eval (measurable_rowSegment hξ α x)
  have hY : Measurable Y := Measurable.of_eval fun n => (measurable_spineSegment rate α n).comp
    (measurable_const.prodMk measurable_id)
  have hF : Measurable F := hG.comp (measurable_concatPath hE)
  change (∫⁻ r, F (X r) ∂T) = ∫⁻ p, F (Y p) ∂M
  rw [← lintegral_map hF hX, ← lintegral_map hF hY,
    map_rowSegment_eq_spineSegment hx hw hroot hneg hr hstrip hξ hη]

end GrowthFragmentationMartingales.N21
