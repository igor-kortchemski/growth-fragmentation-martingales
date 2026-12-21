/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.StablePotential

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod BGW.StableTrees

namespace GrowthFragmentationMartingales.P52

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} {X : Ω → Path} {θ ρ C : ℝ}
  {c : Characteristics} {ξ : Ω' → Path} {ζ : Ω' → ℝ≥0∞}

/-- Survival expressed by the positive running infimum of the translated stable path. -/
@[expose] def stableAlive (hX : IsStableProcess θ ρ C X μ) (x : ℝ) (t : ℝ≥0) : Set Ω :=
  {ω | 0 < x + runningInfLoc (stableCadlagPath hX ω) t}

theorem measurableSet_stableAlive (hX : IsStableProcess θ ρ C X μ) (x : ℝ) (t : ℝ≥0) :
    MeasurableSet (stableAlive hX x t) :=
  measurableSet_lt measurable_const (((measurable_stable_inf_joint hX).comp
    (measurable_prodMk_left (x := t))).const_add x)

theorem lintegral_stableKilledLaw (hX : IsStableProcess θ ρ C X μ) (t : ℝ≥0) (x : ℝ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂stableWeightedLaw hX 0 t x) =
      ∫⁻ ω in stableAlive hX x t, f (x + X ω t) ∂μ := by
  rw [lintegral_stableWeightedLaw hX 0 t x hf, ← lintegral_indicator (measurableSet_stableAlive hX x t)]
  apply lintegral_congr
  intro ω
  by_cases h : ω ∈ stableAlive hX x t
  · rw [indicator_of_mem h]
    have hp : 0 < x + runningInfLoc (stableCadlagPath hX ω) t := h
    rw [stableWeight, ite_eq_left hp, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  · rw [indicator_of_notMem h]
    have hp : ¬ 0 < x + runningInfLoc (stableCadlagPath hX ω) t := h
    rw [stableWeight, ite_eq_right hp, zero_mul]

private theorem measurable_cell_eval (hξ : IsDriver c ξ ζ ν) (α x : ℝ) (t : ℝ≥0) :
    Measurable (fun ω => cellProcess α x (ξ ω) (ζ ω) t) :=
  N6.measurable_cellProcess_eval measurable_const (N4.measurable_driverPath hξ)
    hξ.measurable_lifetime measurable_const α

theorem lintegral_liveLaw_restrict (hξ : IsDriver c ξ ζ ν) (α x : ℝ) (t : ℝ≥0)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂N14.liveLaw α ν ξ ζ t x) =
      ∫⁻ ω in {v | 0 < cellProcess α x (ξ v) (ζ v) t}, f (cellProcess α x (ξ ω) (ζ ω) t) ∂ν := by
  let Y (ω : Ω') := cellProcess α x (ξ ω) (ζ ω) t
  change (∫⁻ y, f y ∂(ν.map Y).restrict (Ioi 0)) = _
  rw [Measure.restrict_map (measurable_cell_eval hξ α x t) measurableSet_Ioi,
    lintegral_map hf (measurable_cell_eval hξ α x t)]
  rfl

/-- The restarted unweighted killed stable law, with an arbitrary measurable test of its past. -/
theorem lintegral_stableKilled_restart_past (hX : IsStableProcess θ ρ C X μ)
    (x : ℝ) (s u : ℝ≥0) {G : (Iic s → ℝ) → ℝ≥0∞} (hG : Measurable G)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω in stableAlive hX x (s + u), G (fun r : Iic s => x + X ω r) * f (x + X ω (s + u)) ∂μ) =
      ∫⁻ ω in stableAlive hX x s, G (fun r : Iic s => x + X ω r) *
        (∫⁻ y, f y ∂stableWeightedLaw hX 0 u (x + X ω s)) ∂μ := by
  let v : Iic s := ⟨s, le_rfl⟩
  let A (p : Iic s → ℝ) : Prop := 0 < x + pastInf p
  let B (p : (Iic s → ℝ) × DLoc) : Prop := 0 < x + p.1 v + runningInfLoc p.2 u
  classical
  let H (p : (Iic s → ℝ) × DLoc) :=
    if A p.1 ∧ B p then G (fun r => x + p.1 r) * f (x + p.1 v + p.2.1 u) else 0
  have hp : Measurable (fun p : (Iic s → ℝ) × DLoc => p.1 v) :=
    (measurable_pi_apply v).comp measurable_fst
  have hB : MeasurableSet {p | B p} := measurableSet_lt measurable_const <|
    (hp.const_add x).add ((measurable_runningInfLoc_uncurry.comp
      ((measurable_const (a := u)).prodMk measurable_snd)))
  have hA : MeasurableSet {p : (Iic s → ℝ) × DLoc | A p.1} :=
    measurableSet_lt measurable_const (((measurable_pastInf s).comp measurable_fst).const_add x)
  have hmPast : Measurable (fun (p : (Iic s → ℝ) × DLoc) (r : Iic s) => x + p.1 r) :=
    measurable_pi_iff.mpr fun r => by
      have h : Measurable (fun (p : (Iic s → ℝ) × DLoc) => p.1 r) :=
        (measurable_pi_apply r).comp measurable_fst
      exact h.const_add x
  have hmLast : Measurable (fun p : (Iic s → ℝ) × DLoc => x + p.1 v + p.2.1 u) :=
    (hp.const_add x).add ((DLoc.measurable_eval u).comp measurable_snd)
  have hH : Measurable H :=
    Measurable.ite (hA.inter hB) ((hG.comp hmPast).mul (hf.comp hmLast)) measurable_const
  have hA' (ω : Ω) : A (fun r : Iic s => X ω r) ↔ ω ∈ stableAlive hX x s := by
    change 0 < x + pastInf (fun r : Iic s => (stableCadlagPath hX ω).1 r) ↔ _
    rw [pastInf_eq]
    rfl
  calc
    _ = ∫⁻ ω, H ((fun r : Iic s => X ω r), DLoc.shift s (stableCadlagPath hX ω)) ∂μ := by
      rw [← lintegral_indicator (measurableSet_stableAlive hX x (s + u))]
      apply lintegral_congr
      intro ω
      have hsurv : ω ∈ stableAlive hX x (s + u) ↔
          A (fun r : Iic s => X ω r) ∧ B ((fun r : Iic s => X ω r), DLoc.shift s (stableCadlagPath hX ω)) := by
        change 0 < x + runningInfLoc (stableCadlagPath hX ω) (s + u) ↔ _
        rw [runningInfLoc_add, add_min, lt_min_iff, hA']
        change (_ ∧ 0 < x + (X ω s + runningInfLoc _ u)) ↔ (_ ∧ 0 < x + X ω s + runningInfLoc _ u)
        rw [add_assoc]
        rfl
      have hval : x + X ω s + (DLoc.shift s (stableCadlagPath hX ω)).1 u = x + X ω (s + u) := by
        change x + X ω s + (X ω (s + u) - X ω s) = _
        ring
      by_cases hw : ω ∈ stableAlive hX x (s + u)
      · rw [indicator_of_mem hw]
        simp only [H, ite_eq_left (hsurv.mp hw)]
        change _ = _ * f (x + X ω s + (DLoc.shift s (stableCadlagPath hX ω)).1 u)
        rw [hval]
      · rw [indicator_of_notMem hw]
        exact (ite_eq_right (mt hsurv.mpr hw)).symm
    _ = ∫⁻ ω, ∫⁻ ω', H ((fun r : Iic s => X ω r), stableCadlagPath hX ω') ∂μ ∂μ :=
      lintegral_stable_restart hX s hH
    _ = _ := by
      rw [← lintegral_indicator (measurableSet_stableAlive hX x s)]
      apply lintegral_congr
      intro ω
      let y := x + X ω s
      by_cases hw : ω ∈ stableAlive hX x s
      · rw [indicator_of_mem hw, lintegral_stableKilledLaw hX _ _ hf,
          ← lintegral_indicator (measurableSet_stableAlive hX y u)]
        have hf' : Measurable (fun z => f (y + X z u)) := hf.comp ((hX.measurable u).const_add y)
        rw [← lintegral_const_mul _ (hf'.indicator (measurableSet_stableAlive hX y u))]
        apply lintegral_congr
        intro ω'
        have hb : B ((fun r : Iic s => X ω r), stableCadlagPath hX ω') ↔ ω' ∈ stableAlive hX y u := Iff.rfl
        by_cases hw' : ω' ∈ stableAlive hX y u
        · simp only [H, (hA' ω).mpr hw, hb.mpr hw', and_self, ite_true, indicator_of_mem hw']
          rfl
        · simp only [H, (hA' ω).mpr hw, mt hb.mp hw', and_false, ite_false, indicator_of_notMem hw', mul_zero]
      · rw [indicator_of_notMem hw, ← lintegral_zero]
        exact lintegral_congr fun _ => by simp only [H, mt (hA' ω).mp hw, false_and, ite_false]

/-- The restarted live cell law, with an arbitrary measurable test of its past. -/
theorem lintegral_cell_restart_past (hξ : IsDriver c ξ ζ ν) {α x : ℝ} (hx : 0 < x)
    (s u : ℝ≥0) {G : (Iic s → ℝ) → ℝ≥0∞} (hG : Measurable G)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    let Y (ω : Ω') := cellProcess α x (ξ ω) (ζ ω)
    (∫⁻ ω in {v | 0 < Y v (s + u)}, G (fun r : Iic s => Y ω r) * f (Y ω (s + u)) ∂ν) =
      ∫⁻ ω in {v | 0 < Y v s}, G (fun r : Iic s => Y ω r) *
        (∫⁻ y, f y ∂N14.liveLaw α ν ξ ζ u (Y ω s)) ∂ν := by
  let Y (ω : Ω') := cellProcess α x (ξ ω) (ζ ω)
  let A (t : ℝ≥0) := {w | 0 < Y w t}
  let H (p : (Iic s → ℝ) × Path) := G p.1 * (Ioi (0 : ℝ)).indicator f (p.2 u)
  have hm (t : ℝ≥0) : Measurable (fun w => Y w t) :=
    measurable_cell_eval hξ α x t
  have hA (t : ℝ≥0) : MeasurableSet (A t) := (hm t) measurableSet_Ioi
  have hH : Measurable H := (hG.comp measurable_fst).mul
    ((hf.indicator measurableSet_Ioi).comp ((measurable_pi_apply u).comp measurable_snd))
  have hmono : A (s + u) ⊆ A s := by
    intro w hw
    apply (N5.cellProcess_pos_iff (hξ.cadlag w) hx s).mpr
    exact (ENNReal.coe_le_coe.mpr (by gcongr; exact le_self_add)).trans_lt
      ((N5.cellProcess_pos_iff (hξ.cadlag w) hx (s + u)).mp hw)
  change (∫⁻ ω in A (s + u), _ ∂ν) = _
  calc
    _ = ∫⁻ ω in A s, H ((fun r : Iic s => Y ω r), fun r => Y ω (s + r)) ∂ν := by
      rw [← lintegral_indicator (hA (s + u)), ← lintegral_indicator (hA s)]
      apply lintegral_congr
      intro ω
      by_cases hw : ω ∈ A (s + u)
      · rw [indicator_of_mem hw, indicator_of_mem (hmono hw)]
        have hy : Y ω (s + u) ∈ Ioi (0 : ℝ) := hw
        simp only [H, indicator_of_mem hy]
        rfl
      · rw [indicator_of_notMem hw]
        have hy : Y ω (s + u) ∉ Ioi (0 : ℝ) := hw
        by_cases hs : ω ∈ A s
        · rw [indicator_of_mem hs]
          simp only [H, indicator_of_notMem hy, mul_zero]
        · rw [indicator_of_notMem hs]
    _ = ∫⁻ ω in A s, ∫⁻ z, H ((fun r : Iic s => Y ω r),
          cellProcess α (Y ω s) (ξ z) (ζ z)) ∂ν ∂ν := by
      simpa only [preimage_univ, univ_inter] using
        (N6.lintegral_cellProcess_restart_with_past hξ hx s MeasurableSet.univ hH)
    _ = _ := by
      apply lintegral_congr
      intro ω
      have hset : MeasurableSet {z | 0 < cellProcess α (Y ω s) (ξ z) (ζ z) u} :=
        (measurable_cell_eval hξ α (Y ω s) u) measurableSet_Ioi
      change (∫⁻ z, H ((fun r : Iic s => Y ω r), cellProcess α (Y ω s) (ξ z) (ζ z)) ∂ν) =
        G (fun r : Iic s => Y ω r) * (∫⁻ y, f y ∂N14.liveLaw α ν ξ ζ u (Y ω s))
      rw [lintegral_liveLaw_restrict hξ α _ u hf, ← lintegral_indicator hset]
      have htest : Measurable (fun z => (Ioi (0 : ℝ)).indicator f
          (cellProcess α (Y ω s) (ξ z) (ζ z) u)) :=
        (hf.indicator measurableSet_Ioi).comp (measurable_cell_eval hξ α (Y ω s) u)
      have hfun (z : Ω') :
          ({a | 0 < cellProcess α (Y ω s) (ξ a) (ζ a) u} : Set Ω').indicator
            (fun a => f (cellProcess α (Y ω s) (ξ a) (ζ a) u)) z =
          (Ioi (0 : ℝ)).indicator f (cellProcess α (Y ω s) (ξ z) (ζ z) u) := rfl
      simp_rw [hfun]
      rw [← lintegral_const_mul _ htest]

end GrowthFragmentationMartingales.P52
