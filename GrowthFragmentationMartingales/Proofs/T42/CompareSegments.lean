/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.RowSegments
public import GrowthFragmentationMartingales.Proofs.T42.SpinePrefix

public section

open MeasureTheory ProbabilityTheory Preorder Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

open N13 (SpinePoint ZeroDriver markedSwitchLaw daughterMarkProbability)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
    {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}

/-- The first n segments revealed in the tilted driving rows. -/
@[expose] noncomputable def rowPrefix (hξ : IsDriver c ξ ζ μ) (α x : ℝ)
    (r : ℕ → TagRow Ω) (n : ℕ) : Fin n → TagSegment :=
  fun i => rowSegment hξ α x r i

private theorem lintegral_rowSegment_next (hξ : IsDriver c ξ ζ μ) (α x : ℝ)
    {w : ℝ} (hw : c.IsRoot w) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (n : ℕ) {F : (Fin n → TagSegment) × TagSegment → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ r, F (rowPrefix hξ α x r n, rowSegment hξ α x r n) ∂N20.taggedRowTrajectory hξ α x hw hneg) =
      ∫⁻ r, ∫⁻ s, F (rowPrefix hξ α x r n, s)
        ∂segmentTransition hξ α hw hneg (segmentStart x n (rowPrefix hξ α x r n))
        ∂N20.taggedRowTrajectory hξ α x hw hneg := by
  let := N20.isProbabilityMeasure_taggedRowTrajectory hξ α x hw hneg
  cases n with
  | zero =>
    have he (r : ℕ → TagRow Ω) : rowPrefix hξ α x r 0 = Fin.elim0 := by
      funext i
      exact i.elim0
    let G (s : TagSegment) := F (Fin.elim0, s)
    have hG : Measurable G := hF.comp (measurable_const.prodMk measurable_id)
    simp only [he, segmentStart, lintegral_const, measure_univ, mul_one]
    rw [lintegral_segmentTransition hξ α x hw hneg hG]
    exact lintegral_rowSegment_zero hξ α x hw hneg hG
  | succ n =>
    let i (j : Fin (n + 1)) : Finset.Iic n := ⟨j.1, Finset.mem_Iic.mpr (Nat.le_of_lt_succ j.2)⟩
    let G (p : (Finset.Iic n → TagSegment) × TagSegment) := F (fun j => p.1 (i j), p.2)
    have hG : Measurable G :=
      hF.comp ((Measurable.of_eval fun j => (measurable_pi_apply (i j)).comp measurable_fst).prodMk
        measurable_snd)
    exact lintegral_rowSegment_succ hξ α x hw hneg n hG

private def appendSegment {n : ℕ} (p : (Fin n → TagSegment) × TagSegment) :
    Fin (n + 1) → TagSegment :=
  Fin.snoc (α := fun _ : Fin (n + 1) => TagSegment) p.1 p.2

private theorem measurable_appendSegment (n : ℕ) : Measurable (appendSegment (n := n)) := by
  apply Measurable.of_eval
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [appendSegment, Fin.snoc_last] using
      (measurable_snd : Measurable (Prod.snd : (Fin n → TagSegment) × TagSegment → TagSegment))
  · have he : (fun p : (Fin n → TagSegment) × TagSegment => appendSegment p j.castSucc) =
        (fun f : Fin n → TagSegment => f j) ∘ Prod.fst := by
      funext p
      exact Fin.snoc_castSucc ..
    rw [he]
    exact (measurable_pi_apply j).comp measurable_fst

private theorem appendSegment_prefix {n : ℕ} (g : ℕ → TagSegment) :
    appendSegment ((fun i : Fin n => g i), g n) = fun i : Fin (n + 1) => g i := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [appendSegment]
  · simp [appendSegment]

/-- Every finite prefix of the segments in the tilted row transcript has the
same law as the corresponding prefix of the canonical marked spine. -/
theorem lintegral_rowPrefix_eq_spinePrefix {Q : Measure ZeroDriver} {α x w r : ℝ} (hx : 0 < x)
    (hw : 0 < w) (hroot : c.kappa w = 0)
    (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) (hr : 0 < r)
    (hstrip : ∀ q ∈ Icc 0 r, c.Psi (q + w) ≠ ⊤) (hξ : IsDriver c ξ ζ μ) {hexp}
    (hη : IsDriver (N13.esscherCharacteristics c w hw (hroot.symm ▸ EReal.zero_ne_top) hexp)
      (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    (n : ℕ) {F : (Fin n → TagSegment) → ℝ≥0∞} (hF : Measurable F) :
    let rate := -(c.Psi w).toReal
    let J := daughterMarkProbability c w ⟨hw.le, hroot⟩ hneg
    let M := Q.prod (markedSwitchLaw J)
    (∫⁻ r, F (rowPrefix hξ α x r n) ∂N20.taggedRowTrajectory hξ α x ⟨hw.le, hroot⟩ hneg) =
      ∫⁻ p, F (spinePrefix rate α (x, p) n) ∂M := by
  let hw' : c.IsRoot w := ⟨hw.le, hroot⟩
  let rate := -(c.Psi w).toReal
  let J := daughterMarkProbability c w hw' hneg
  let M := Q.prod (markedSwitchLaw J)
  let T := N20.taggedRowTrajectory hξ α x hw' hneg
  let K := segmentTransition hξ α hw' hneg
  let := hη.isProbabilityMeasure
  let := N20.isProbabilityMeasure_taggedRowTrajectory hξ α x hw' hneg
  let := isMarkovKernel_segmentTransition hξ α hw' hneg
  change (∫⁻ r, F (rowPrefix hξ α x r n) ∂T) = ∫⁻ p, F (spinePrefix rate α (x, p) n) ∂M
  induction n with
  | zero =>
    have he (r : ℕ → TagRow Ω) : rowPrefix hξ α x r 0 = Fin.elim0 := by
      funext i
      exact i.elim0
    have hp (p : SpinePoint) : spinePrefix rate α (x, p) 0 = Fin.elim0 := by
      funext i
      exact i.elim0
    simp only [he, hp, lintegral_const, measure_univ, mul_one]
  | succ n ih =>
    let G := F ∘ appendSegment (n := n)
    have hG : Measurable G := hF.comp (measurable_appendSegment n)
    have hT (r : ℕ → TagRow Ω) : F (rowPrefix hξ α x r (n + 1)) =
        G (rowPrefix hξ α x r n, rowSegment hξ α x r n) :=
      congrArg F (appendSegment_prefix (rowSegment hξ α x r)).symm
    have hM (p : SpinePoint) : F (spinePrefix rate α (x, p) (n + 1)) =
        G (spinePrefix rate α (x, p) n, spineSegment rate α (x, p) n) :=
      congrArg F (appendSegment_prefix (spineSegment rate α (x, p))).symm
    simp_rw [hT, hM]
    rw [lintegral_rowSegment_next hξ α x hw' hneg n hG,
      lintegral_spineSegment_next hx hw hroot hneg hr hstrip hξ hη n hG]
    let L (s : Fin n → TagSegment) := ∫⁻ y, G (s, y) ∂K (segmentStart x n s)
    have hL : Measurable L := by
      let K' := K.comap (segmentStart x n) (measurable_segmentStart x n)
      have : IsSFiniteKernel K' := by dsimp [K']; infer_instance
      change Measurable (fun s => ∫⁻ y, G (s, y) ∂K' s)
      exact hG.lintegral_kernel_prod_right'
    exact ih hL

end GrowthFragmentationMartingales.N21
