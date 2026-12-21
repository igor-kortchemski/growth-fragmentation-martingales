/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.FirstGenerationProduct
public import GrowthFragmentationMartingales.Proofs.T42.GenerationLabels

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

open N6

/-- Apply the first physical segment and all later data to the remaining
tests after removing the first generation from the finite product. -/
@[expose] noncomputable def laterSideTest (S : Finset (ℕ × ℕ))
    (G : (ℕ → TagSegment) → ℝ≥0∞) (H : (ℕ × ℕ) → SideDatum → ℝ≥0∞)
    (p : TagSegment × TaggedData) : ℝ≥0∞ :=
  G (prependSegment (p.1, p.2.1)) * ∏ l ∈ laterLabels S, H (laterLabel l) (p.2.2 l)

theorem measurable_laterSideTest (S : Finset (ℕ × ℕ))
    {G : (ℕ → TagSegment) → ℝ≥0∞} (hG : Measurable G)
    {H : (ℕ × ℕ) → SideDatum → ℝ≥0∞} (hH : ∀ l, Measurable (H l)) :
    Measurable (laterSideTest S G H) :=
  (hG.comp (measurable_prependSegment.comp (measurable_fst.prodMk measurable_snd.fst))).mul
    ((laterLabels S).measurable_prod fun l _ =>
      (hH (laterLabel l)).comp ((measurable_pi_apply l).comp measurable_snd.snd))

theorem split_taggedProduct (S : Finset (ℕ × ℕ)) (G : (ℕ → TagSegment) → ℝ≥0∞)
    (H : (ℕ × ℕ) → SideDatum → ℝ≥0∞) (v : TaggedData) :
    G v.1 * (∏ l ∈ S, H l (v.2 l)) =
      laterSideTest S G H (v.1 0, tailTaggedData v) *
        ∏ r ∈ firstLabels S, H (firstLabel r) (v.2 (0, r)) := by
  rw [prod_split_generation S (fun l => H l (v.2 l)), laterSideTest]
  change G v.1 * ((∏ r ∈ firstLabels S, H (firstLabel r) (v.2 (0, r))) *
    ∏ l ∈ laterLabels S, H (laterLabel l) (v.2 (laterLabel l))) =
      (G (prependSegment (v.1 0, fun n => v.1 (n + 1))) *
        ∏ l ∈ laterLabels S, H (laterLabel l) (v.2 (laterLabel l))) *
        ∏ r ∈ firstLabels S, H (firstLabel r) (v.2 (0, r))
  rw [prependSegment_head_tail]
  ac_rfl

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {ξ : E → Path} {ζ : E → ℝ≥0∞}
variable {c : Characteristics} (hξ : IsDriver c ξ ζ μ) (α : ℝ)
variable {q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)

local notation "M" => (Measure.infinitePi fun _ : Ulam => μ)
local notation "Y" => (fun (W : Ulam → E) u => ξ (W u))
local notation "L" => (fun (W : Ulam → E) u => ζ (W u))

/-- The complete finite P7 product identity with tests of the entire
physical segment sequence. -/
theorem lintegral_tiltedTree_finiteSideProduct
    (e : ℕ → JumpCutIndex) (he : Function.Surjective e) (D₀ : DrivingArray)
    (x : PositiveMass) (S : Finset (ℕ × ℕ))
    {G : (ℕ → TagSegment) → ℝ≥0∞} (hG : Measurable G)
    {B : (ℕ × ℕ) → (ℝ≥0 → Measure ℝ) → ℝ≥0∞} (hB : ∀ l, Measurable (B l)) :
    let V := taggedData α x.1 Y L
    let P := tiltedTreeKernel hξ α hq hneg x
    let M' := Measure.map (drivingArray (isCellDriving_iidTree hξ)) M
    (∫⁻ p, G (V p).1 * (∏ l ∈ S, B l ((V p).2 l).1) ∂P) =
    ∫⁻ p, G (V p).1 * (∏ l ∈ S, arrayPopMean α M' (B l) ((V p).2 l).2) ∂P := by
  let h := isCellDriving_iidTree hξ
  let := hξ.isProbabilityMeasure
  let M' := Measure.map (drivingArray h) M
  let : IsProbabilityMeasure M' := inferInstanceAs (IsProbabilityMeasure (Measure.map _ M))
  revert x S G B
  suffices ∀ (n : ℕ) (x : PositiveMass) (S : Finset (ℕ × ℕ))
      {G : (ℕ → TagSegment) → ℝ≥0∞} (hG : Measurable G)
      {B : (ℕ × ℕ) → (ℝ≥0 → Measure ℝ) → ℝ≥0∞} (hB : ∀ l, Measurable (B l)),
      (∀ l ∈ S, l.1 < n) →
      let V := taggedData α x.1 Y L
      let P := tiltedTreeKernel hξ α hq hneg x
      (∫⁻ p, G (V p).1 * (∏ l ∈ S, B l ((V p).2 l).1) ∂P) =
      ∫⁻ p, G (V p).1 * (∏ l ∈ S, arrayPopMean α M' (B l) ((V p).2 l).2) ∂P by
    intro x S G hG B hB
    exact this (S.sup Prod.fst + 1) x S hG hB (fun l hl => Nat.lt_succ_of_le (Finset.le_sup hl))
  intro n
  induction n with
  | zero =>
    intro x S G hG B hB hs
    have hz : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun l hl => (Nat.not_lt_zero _ (hs l hl))
    simp only [hz, Finset.prod_empty]
  | succ n ih =>
    intro x S G hG B hB hs
    let H₁ (l : ℕ × ℕ) (p : SideDatum) := B l p.1
    let H₂ (l : ℕ × ℕ) (p : SideDatum) := arrayPopMean α M' (B l) p.2
    let F₁ := laterSideTest S G H₁
    let F₂ := laterSideTest S G H₂
    have hm₁ (l : ℕ × ℕ) : Measurable (H₁ l) := (hB l).comp measurable_fst
    have hm₂ (l : ℕ × ℕ) : Measurable (H₂ l) :=
      (measurable_arrayPopMean α M' (hB l)).comp measurable_snd
    have hF₁ := measurable_laterSideTest S hG hm₁
    have hF₂ := measurable_laterSideTest S hG hm₂
    have hb (l : ℕ × ℕ) (hl : l ∈ laterLabels S) : l.1 < n :=
      Nat.lt_of_succ_lt_succ (hs (laterLabel l) (mem_laterLabels.mp hl))
    have hC : continuationIntegral hξ α hq hneg F₁ = continuationIntegral hξ α hq hneg F₂ := by
      funext s
      let z := continuationMass s
      let G' (v : ℕ → TagSegment) := G (prependSegment (s, v))
      have hG' : Measurable G' := hG.comp
        (measurable_prependSegment.comp (measurable_const.prodMk measurable_id))
      have hs' := ih z (laterLabels S) hG' (B := fun l => B (laterLabel l))
        (fun l => hB (laterLabel l)) hb
      dsimp only at hs'
      rw [tiltedTreeKernel_eq_at_one hξ α hq hneg z] at hs'
      exact hs'
    let V := taggedData α x.1 Y L
    let P := tiltedTreeKernel hξ α hq hneg x
    calc
      _ = ∫⁻ p, F₁ ((V p).1 0, tailTaggedData (V p)) *
          ∏ r ∈ firstLabels S, H₁ (firstLabel r) ((V p).2 (0, r)) ∂P :=
        lintegral_congr fun p => split_taggedProduct S G H₁ (V p)
      _ = ∫⁻ p, F₁ ((V p).1 0, tailTaggedData (V p)) *
          ∏ r ∈ firstLabels S, H₂ (firstLabel r) ((V p).2 (0, r)) ∂P :=
        lintegral_tiltedTree_firstGeneration hξ α hq hneg x e he D₀ (firstLabels S)
          (F := F₁) hF₁ (B := fun r => B (firstLabel r)) (fun r => hB (firstLabel r))
      _ = ∫⁻ p, F₂ ((V p).1 0, tailTaggedData (V p)) *
          ∏ r ∈ firstLabels S, H₂ (firstLabel r) ((V p).2 (0, r)) ∂P :=
        lintegral_tiltedTree_rootTail_congr hξ α hq hneg x e he (firstLabels S)
          hF₁ hF₂ (B := fun r => H₂ (firstLabel r)) (fun r => hm₂ (firstLabel r)) hC
      _ = _ := lintegral_congr fun p => (split_taggedProduct S G H₂ (V p)).symm

end GrowthFragmentationMartingales.N21
