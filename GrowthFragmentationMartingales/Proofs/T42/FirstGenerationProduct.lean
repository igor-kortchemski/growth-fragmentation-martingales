/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.OneStepSideProduct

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

/-- The first-generation tests factor into their ordinary population means,
jointly with an arbitrary test of the first segment and all later data. -/
theorem lintegral_tiltedTree_firstGeneration (x : PositiveMass)
    (e : ℕ → JumpCutIndex) (he : Function.Surjective e) (D₀ : DrivingArray) (S : Finset ℕ)
    {F : TagSegment × TaggedData → ℝ≥0∞} (hF : Measurable F)
    {B : ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞} (hB : ∀ r, Measurable (B r)) :
    let V := taggedData α x.1 Y L
    let P := tiltedTreeKernel hξ α hq hneg x
    let M' := Measure.map (drivingArray (isCellDriving_iidTree hξ)) M
    (∫⁻ p, F ((V p).1 0, tailTaggedData (V p)) * (∏ r ∈ S, B r ((V p).2 (0, r)).1) ∂P) =
    ∫⁻ p, F ((V p).1 0, tailTaggedData (V p)) *
      (∏ r ∈ S, arrayPopMean α M' (B r) ((V p).2 (0, r)).2) ∂P := by
  let h := isCellDriving_iidTree hξ
  let := hξ.isProbabilityMeasure
  let M' := Measure.map (drivingArray h) M
  let : IsProbabilityMeasure M' := inferInstanceAs (IsProbabilityMeasure (Measure.map _ M))
  let C := continuationIntegral hξ α hq hneg F
  let Z := (ENNReal.ofReal (x.1 ^ q))⁻¹
  let P := tiltedTreeKernel hξ α hq hneg x
  let V := taggedData α x.1 Y L
  let d (w : Ulam → E) := drivingArray h w []
  let W (w : Ulam → E) (j : ℕ) := N20.daughterBirthWeight α q x.1 (d w) j
  let s (w : Ulam → E) (j : ℕ) := birthSegment α x.1 (d w) j
  let B₁ (r : ℕ) (v : SideDatum) := B r v.1
  let B₂ (r : ℕ) (v : SideDatum) := arrayPopMean α M' (B r) v.2
  obtain ⟨R, hR, hRe⟩ := exists_rootSide_observation h α x.1
  have hstep (K : ℕ → SideDatum → ℝ≥0∞) (hK : ∀ r, Measurable (K r)) :
      (∫⁻ p, F ((V p).1 0, tailTaggedData (V p)) * (∏ r ∈ S, K r ((V p).2 (0, r))) ∂P) =
      Z * ∫⁻ w, ∑' j, W w j * (C (s w j) * ∏ r ∈ S, K r (R w j r)) ∂M := by
    exact lintegral_tiltedTree_rootTail hξ α hq hneg x e he S hF hK hR hRe
  refine (hstep B₁ (fun r => (hB r).comp measurable_fst)).trans
    (?_ : _ = _)
  refine Eq.trans ?_ (hstep B₂ (fun r => (measurable_arrayPopMean α M' (hB r)).comp measurable_snd)).symm
  refine Eq.trans ?_ (lintegral_rootSide_means h D₀ x hq hneg e he S
    (measurable_continuationIntegral hξ α hq hneg hF) hB
    (A := fun w j r => (R w j r).2) (fun j r => (hR j r).snd)
    (fun w j r ht => congrArg Prod.snd (hRe w j r ht)))
  congr 1
  apply lintegral_congr
  intro w
  apply tsum_congr
  intro j
  change W w j * (C (s w j) * ∏ r ∈ S, B r (R w j r).1) =
    W w j * (C (s w j) * ∏ r ∈ S, B r ((taggedData α x.1 Y L (w, fun _ => j)).2 (0, r)).1)
  by_cases hw : W w j = 0
  · simp only [hw, zero_mul]
  have ht := (daughterBirthWeight_live (d w) hw).2
  congr 2
  exact Finset.prod_congr rfl fun r _ => congrArg (fun p : SideDatum => B r p.1) (hRe w j r ht)

end GrowthFragmentationMartingales.N21
