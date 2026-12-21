/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.FirstTransitionLaw

public section

open MeasureTheory ProbabilityTheory Preorder Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21
open N13 (SpinePoint ZeroDriver markedSwitchLaw spineTail daughterMarkProbability)

@[expose] noncomputable def spineStep (rate α : ℝ) (p : ℝ × SpinePoint) : ℝ × SpinePoint :=
  ((spineFirstSegment rate α p.1 p.2).2, spineTail rate p.2)

private theorem measurable_spineStep (rate α : ℝ) : Measurable (spineStep rate α) :=
  (measurable_spineFirstSegment rate α).snd.prodMk
    ((N13.measurable_spineTail rate).comp measurable_snd)

@[expose] noncomputable def spineState (rate α : ℝ) : ℕ → (ℝ × SpinePoint) → ℝ × SpinePoint
  | 0 => id
  | n + 1 => spineStep rate α ∘ spineState rate α n

private theorem measurable_spineState (rate α : ℝ) (n : ℕ) :
    Measurable (spineState rate α n) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih => exact (measurable_spineStep rate α).comp ih

theorem spineState_succ_front (rate α : ℝ) (n : ℕ) (p : ℝ × SpinePoint) :
    spineState rate α (n + 1) p = spineState rate α n (spineStep rate α p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change spineStep rate α (spineState rate α (n + 1) p) =
      spineStep rate α (spineState rate α n (spineStep rate α p))
    rw [ih]

/-- The physical segments of the canonical spine, obtained by successive restarts. -/
@[expose] noncomputable def spineSegment (rate α : ℝ) (p : ℝ × SpinePoint) (n : ℕ) : TagSegment :=
  let q := spineState rate α n p
  spineFirstSegment rate α q.1 q.2

theorem measurable_spineSegment (rate α : ℝ) (n : ℕ) :
    Measurable (fun p => spineSegment rate α p n) :=
  (measurable_spineFirstSegment rate α).comp (measurable_spineState rate α n)

theorem spineSegment_succ_front (rate α : ℝ) (p : ℝ × SpinePoint) (n : ℕ) :
    spineSegment rate α p (n + 1) = spineSegment rate α (spineStep rate α p) n := by
  unfold spineSegment
  rw [spineState_succ_front]

/-- The first n physical segments of the canonical spine. -/
@[expose] noncomputable def spinePrefix (rate α : ℝ) (p : ℝ × SpinePoint) (n : ℕ) :
    Fin n → TagSegment := fun i => spineSegment rate α p i

private theorem measurable_spinePrefix (rate α : ℝ) (n : ℕ) :
    Measurable (fun p => spinePrefix rate α p n) :=
  Measurable.of_eval fun i => measurable_spineSegment rate α i.1

private theorem spinePrefix_succ (rate α : ℝ) (p : ℝ × SpinePoint) (n : ℕ) :
    spinePrefix rate α p (n + 1) =
      Fin.cons (spineFirstSegment rate α p.1 p.2) (spinePrefix rate α (spineStep rate α p) n) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · exact spineSegment_succ_front rate α p _

private theorem measurable_consSegment (n : ℕ) :
    Measurable (fun p : TagSegment × (Fin n → TagSegment) => Fin.cons (α := fun _ : Fin (n + 1) => TagSegment) p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using
      (measurable_fst : Measurable (Prod.fst : TagSegment × (Fin n → TagSegment) → TagSegment))
  · have he : (fun p : TagSegment × (Fin n → TagSegment) =>
        Fin.cons (α := fun _ : Fin (n + 1) => TagSegment) p.1 p.2 j.succ) =
          (fun f : Fin n → TagSegment => f j) ∘ Prod.snd := by
      funext p
      exact Fin.cons_succ ..
    rw [he]
    exact (measurable_pi_apply j).comp measurable_snd


private theorem lintegral_spinePrefix_indep_of_first {rate α : ℝ} {M : Measure SpinePoint}
    [IsProbabilityMeasure M]
    (hfirst : ∀ x > 0, ∀ {F : TagSegment × SpinePoint → ℝ≥0∞}, Measurable F →
      (∫⁻ p, F (spineFirstSegment rate α x p, spineTail rate p) ∂M) =
        ∫⁻ p, ∫⁻ q, F (spineFirstSegment rate α x p, q) ∂M ∂M)
    (n : ℕ) {x : ℝ} (hx : 0 < x)
    {F : (Fin n → TagSegment) × SpinePoint → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (spinePrefix rate α (x, p) n, (spineState rate α n (x, p)).2) ∂M) =
      ∫⁻ p, ∫⁻ q, F (spinePrefix rate α (x, p) n, q) ∂M ∂M := by
  induction n generalizing x with
  | zero =>
    have he (p : SpinePoint) : spinePrefix rate α (x, p) 0 = Fin.elim0 := by
      funext i
      exact i.elim0
    simp only [he, spineState, id, lintegral_const, measure_univ, mul_one]
  | succ n ih =>
    let G (p : TagSegment × ((Fin n → TagSegment) × SpinePoint)) :=
      F (Fin.cons p.1 p.2.1, p.2.2)
    have hG : Measurable G := hF.comp (((measurable_consSegment n).comp
      (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)
    let W (p : TagSegment × SpinePoint) := G (p.1,
      spinePrefix rate α (p.1.2, p.2) n, (spineState rate α n (p.1.2, p.2)).2)
    have hinput : Measurable (fun p : TagSegment × SpinePoint => (p.1.2, p.2)) :=
      measurable_fst.snd.prodMk measurable_snd
    have hW : Measurable W := hG.comp (measurable_fst.prodMk
      (((measurable_spinePrefix rate α n).comp hinput).prodMk
        ((measurable_spineState rate α n).comp hinput).snd))
    let V (p : TagSegment × SpinePoint) := ∫⁻ q, G (p.1,
      spinePrefix rate α (p.1.2, p.2) n, q) ∂M
    have hV : Measurable V := by
      let project (p : (TagSegment × SpinePoint) × SpinePoint) :=
        (p.1.1, spinePrefix rate α (p.1.1.2, p.1.2) n, p.2)
      have hp : Measurable project := measurable_fst.fst.prodMk
        (((measurable_spinePrefix rate α n).comp (hinput.comp measurable_fst)).prodMk measurable_snd)
      exact (hG.comp hp).lintegral_prod_right'
    rw [show (∫⁻ p, F (spinePrefix rate α (x, p) (n + 1),
          (spineState rate α (n + 1) (x, p)).2) ∂M) =
        ∫⁻ p, W (spineFirstSegment rate α x p, spineTail rate p) ∂M from by
      apply lintegral_congr
      intro p
      rw [spinePrefix_succ, spineState_succ_front]
      rfl]
    rw [hfirst x hx hW]
    have hWV (p : SpinePoint) :
        (∫⁻ q, W (spineFirstSegment rate α x p, q) ∂M) =
          ∫⁻ q, V (spineFirstSegment rate α x p, q) ∂M := by
      have hmass : 0 < (spineFirstSegment rate α x p).2 := mul_pos hx (Real.exp_pos _)
      exact ih hmass (hG.comp (measurable_const.prodMk measurable_id))
    rw [lintegral_congr hWV, ← hfirst x hx hV]
    apply lintegral_congr
    intro p
    rw [spinePrefix_succ]
    rfl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
    {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} {Q : Measure ZeroDriver}

/-- After any finite prefix of canonical segments, the residual spine input
has the original input law and is independent of the revealed prefix. -/
theorem lintegral_spinePrefix_restart {α x w r : ℝ} (hx : 0 < x)
    (hw : 0 < w) (hroot : c.kappa w = 0) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (hr : 0 < r) (hstrip : ∀ q ∈ Icc 0 r, c.Psi (q + w) ≠ ⊤)
    (hξ : IsDriver c ξ ζ μ) {hexp}
    (hη : IsDriver (N13.esscherCharacteristics c w hw (hroot.symm ▸ EReal.zero_ne_top) hexp)
      (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    (n : ℕ) {F : (Fin n → TagSegment) × SpinePoint → ℝ≥0∞} (hF : Measurable F) :
    let rate := -(c.Psi w).toReal
    let J := daughterMarkProbability c w ⟨hw.le, hroot⟩ hneg
    let M := Q.prod (markedSwitchLaw J)
    (∫⁻ p, F (spinePrefix rate α (x, p) n, (spineState rate α n (x, p)).2) ∂M) =
      ∫⁻ p, ∫⁻ q, F (spinePrefix rate α (x, p) n, q) ∂M ∂M := by
  let := hη.isProbabilityMeasure
  let rate := -(c.Psi w).toReal
  let J := daughterMarkProbability c w ⟨hw.le, hroot⟩ hneg
  let M := Q.prod (markedSwitchLaw J)
  let K := segmentTransition hξ α ⟨hw.le, hroot⟩ hneg
  refine lintegral_spinePrefix_indep_of_first (M := M) (rate := rate) ?_ n hx hF
  intro z hz H hH
  let L (s : TagSegment) := ∫⁻ p, H (s, p) ∂M
  let H' (p : TagSegment × SpinePoint) := L p.1
  have hH' : Measurable H' := hH.lintegral_prod_right'.comp measurable_fst
  rw [lintegral_spineSegment_transition_restart hz hw hroot hneg hr hstrip hξ hη hH]
  have he := lintegral_spineSegment_transition_restart (α := α) hz hw hroot hneg hr hstrip hξ hη hH'
  change (∫⁻ p, L (spineFirstSegment rate α z p) ∂M) = ∫⁻ s, ∫⁻ _ : SpinePoint, L s ∂M ∂K z at he
  simpa only [lintegral_const, measure_univ, mul_one, L] using he.symm

/-- The starting mass after a finite prefix is the last daughter's mass,
or the initial mass for the empty prefix. -/
@[expose] def segmentStart (x : ℝ) : (n : ℕ) → (Fin n → TagSegment) → ℝ
  | 0, _ => x
  | n + 1, p => (p (Fin.last n)).2

theorem measurable_segmentStart (x : ℝ) (n : ℕ) : Measurable (segmentStart x n) := by
  cases n
  · exact measurable_const
  · exact (measurable_pi_apply _).snd

private theorem spineState_size (rate α x : ℝ) (p : SpinePoint) (n : ℕ) :
    (spineState rate α n (x, p)).1 = segmentStart x n (spinePrefix rate α (x, p) n) := by
  cases n <;> rfl

private theorem spineState_size_pos (rate α : ℝ) {x : ℝ} (hx : 0 < x)
    (p : SpinePoint) (n : ℕ) : 0 < (spineState rate α n (x, p)).1 := by
  induction n with
  | zero => exact hx
  | succ n ih => exact mul_pos ih (Real.exp_pos _)

/-- The next spine segment, conditional on its finite segment prefix, uses
the same physical-segment kernel as the tilted row transcript. -/
theorem lintegral_spineSegment_next {α x w r : ℝ} (hx : 0 < x)
    (hw : 0 < w) (hroot : c.kappa w = 0) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (hr : 0 < r) (hstrip : ∀ q ∈ Icc 0 r, c.Psi (q + w) ≠ ⊤)
    (hξ : IsDriver c ξ ζ μ) {hexp}
    (hη : IsDriver (N13.esscherCharacteristics c w hw (hroot.symm ▸ EReal.zero_ne_top) hexp)
      (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    (n : ℕ) {F : (Fin n → TagSegment) × TagSegment → ℝ≥0∞} (hF : Measurable F) :
    let rate := -(c.Psi w).toReal
    let J := daughterMarkProbability c w ⟨hw.le, hroot⟩ hneg
    let M := Q.prod (markedSwitchLaw J)
    (∫⁻ p, F (spinePrefix rate α (x, p) n, spineSegment rate α (x, p) n) ∂M) =
      ∫⁻ p, ∫⁻ s, F (spinePrefix rate α (x, p) n, s)
        ∂segmentTransition hξ α ⟨hw.le, hroot⟩ hneg (segmentStart x n (spinePrefix rate α (x, p) n))
        ∂M := by
  let := hη.isProbabilityMeasure
  let rate := -(c.Psi w).toReal
  let J := daughterMarkProbability c w ⟨hw.le, hroot⟩ hneg
  let M := Q.prod (markedSwitchLaw J)
  let K := segmentTransition hξ α ⟨hw.le, hroot⟩ hneg
  let input (p : (Fin n → TagSegment) × SpinePoint) : ℝ × SpinePoint :=
    (segmentStart x n p.1, p.2)
  have hi : Measurable input :=
    ((measurable_segmentStart x n).comp measurable_fst).prodMk measurable_snd
  let first (p : ℝ × SpinePoint) := spineFirstSegment rate α p.1 p.2
  have hf : Measurable first := measurable_spineFirstSegment rate α
  let G := F ∘ (fun p => (p.1, (first ∘ input) p))
  have hG : Measurable G := hF.comp (measurable_fst.prodMk (hf.comp hi))
  change (∫⁻ p, F (spinePrefix rate α (x, p) n, spineSegment rate α (x, p) n) ∂M) =
    ∫⁻ p, ∫⁻ s, F (spinePrefix rate α (x, p) n, s)
      ∂K (segmentStart x n (spinePrefix rate α (x, p) n)) ∂M
  calc
    _ = ∫⁻ p, G (spinePrefix rate α (x, p) n, (spineState rate α n (x, p)).2) ∂M := by
      apply lintegral_congr
      intro p
      simp only [G, Function.comp_apply, first, input, ← spineState_size, spineSegment]
    _ = ∫⁻ p, ∫⁻ q, G (spinePrefix rate α (x, p) n, q) ∂M ∂M :=
      lintegral_spinePrefix_restart hx hw hroot hneg hr hstrip hξ hη n hG
    _ = _ := by
      apply lintegral_congr
      intro p
      let S := spinePrefix rate α (x, p) n
      let G' (p : TagSegment × SpinePoint) := F (S, p.1)
      have hG' : Measurable G' := hF.comp (measurable_const.prodMk measurable_fst)
      have hpos : 0 < segmentStart x n S := by
        rw [show S = spinePrefix rate α (x, p) n from rfl, ← spineState_size]
        exact spineState_size_pos rate α hx p n
      have he := lintegral_spineSegment_transition_restart (α := α)
        hpos hw hroot hneg hr hstrip hξ hη hG'
      change (∫⁻ q, G (S, q) ∂M) = ∫⁻ s, F (S, s) ∂K (segmentStart x n S)
      simpa only [G', G, first, input, Function.comp_apply, lintegral_const, measure_univ, mul_one] using he

end GrowthFragmentationMartingales.N21
