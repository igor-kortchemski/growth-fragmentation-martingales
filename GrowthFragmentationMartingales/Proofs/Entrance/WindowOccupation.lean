/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.CycleWindows
public import GrowthFragmentationMartingales.Proofs.Entrance.CycleCuts
public import GrowthFragmentationMartingales.Proofs.Entrance.WindowRenewal

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)
open BGW.Probability (convPow convPow_zero convPow_succ renewalMeasure)

namespace GrowthFragmentationMartingales.N17

/-- The height reached by a finite sequence of complete cycles. -/
@[expose] def cycleTupleHeight {A : Type*} (H : A → ℝ) : (n : ℕ) → CycleTuple A n → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun p => H p.1 + cycleTupleHeight H n p.2

theorem measurable_cycleTupleHeight {A : Type*} [MeasurableSpace A] {H : A → ℝ}
    (hH : Measurable H) (n : ℕ) : Measurable (cycleTupleHeight H n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
      rw [cycleTupleHeight]
      exact (hH.comp measurable_fst).add (ih.comp measurable_snd)

/-- The height of the discarded prefix has the corresponding convolution
power of the step law. -/
theorem map_cycleTupleHeight {A : Type*} [MeasurableSpace A]
    (ρ : Measure A) [IsProbabilityMeasure ρ] {H : A → ℝ} (hH : Measurable H) (n : ℕ) :
    (cycleTupleLaw ρ n).map (cycleTupleHeight H n) = convPow (ρ.map H) n := by
  induction n with
  | zero =>
      rw [convPow_zero]
      change (Measure.dirac PUnit.unit : Measure PUnit).map (fun _ => 0) = Measure.dirac 0
      exact Measure.map_dirac' measurable_const PUnit.unit
  | succ n ih =>
      have hnext := measurable_cycleTupleHeight hH n
      change (ρ.prod (cycleTupleLaw ρ n)).map
        (fun p : A × CycleTuple A n => H p.1 + cycleTupleHeight H n p.2) = _
      have hadd : Measurable (fun p : ℝ × ℝ => p.1 + p.2) :=
        measurable_fst.add measurable_snd
      rw [convPow_succ, ← ih, Measure.conv, Measure.map_prod_map _ _ hnext hH,
        Measure.map_map hadd (hnext.prodMap hH)]
      have hs := Measure.prod_swap (μ := ρ) (ν := cycleTupleLaw ρ n)
      rw [← hs, Measure.map_map (hadd.comp (hnext.prodMap hH)) measurable_swap]
      apply Measure.map_congr
      exact ae_of_all _ fun p => add_comm _ _

/-- Summing a window reward over every discarded-prefix length gives a
renewal convolution. The window contains the retained marks, the crossing
mark (which can include the residual path), and the age at crossing. -/
theorem tsum_cycleWindow_eq_renewalOccupation {A B Q : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Q]
    (ρ : Measure A) [IsProbabilityMeasure ρ] (σ : Measure Q) [SFinite σ]
    (ρ₀ : Measure B) [SFinite ρ₀]
    {H : A → ℝ} (hH : Measurable H) {H₀ : B → ℝ} (hH₀ : Measurable H₀)
    {d : Q → ℝ} (hd : Measurable d)
    {F : Q × (B × ℝ) → ℝ≥0∞} (hF : Measurable F) (t : ℝ) :
    let K (p : Q × ℝ) := ∫⁻ b, if 0 ≤ p.2 ∧ p.2 < H₀ b then F (p.1, (b, p.2)) else 0 ∂ρ₀
    (∑' n : ℕ, ∫⁻ q, ∫⁻ a, K (q, t - d q - cycleTupleHeight H n a)
      ∂cycleTupleLaw ρ n ∂σ) =
        ∫⁻ q, ∫⁻ u, K (q, t - d q - u) ∂renewalMeasure (ρ.map H) ∂σ := by
  dsimp only
  let G (p : (Q × ℝ) × B) : ℝ≥0∞ :=
    if 0 ≤ p.1.2 ∧ p.1.2 < H₀ p.2 then F (p.1.1, (p.2, p.1.2)) else 0
  have hG : Measurable G :=
    (hF.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).ite
      ((measurableSet_le measurable_const (measurable_snd.comp measurable_fst)).inter
        (measurableSet_lt (measurable_snd.comp measurable_fst) (hH₀.comp measurable_snd)))
      measurable_const
  let K (p : Q × ℝ) := ∫⁻ b, G (p, b) ∂ρ₀
  have hK : Measurable K := hG.lintegral_prod_right'
  have hV : Measurable (fun p : Q × ℝ => K (p.1, t - d p.1 - p.2)) :=
    hK.comp (measurable_fst.prodMk ((measurable_const.sub (hd.comp measurable_fst)).sub
      measurable_snd))
  change (∑' n : ℕ, ∫⁻ q, ∫⁻ a, K (q, t - d q - cycleTupleHeight H n a)
    ∂cycleTupleLaw ρ n ∂σ) = ∫⁻ q, ∫⁻ u, K (q, t - d q - u) ∂renewalMeasure (ρ.map H) ∂σ
  calc
    _ = ∑' n : ℕ, ∫⁻ q, ∫⁻ u, K (q, t - d q - u) ∂convPow (ρ.map H) n ∂σ := by
      apply tsum_congr
      intro n
      apply lintegral_congr
      intro q
      rw [← map_cycleTupleHeight ρ hH n]
      exact (lintegral_map (f := fun u => K (q, t - d q - u)) (hV.comp measurable_prodMk_left)
        (measurable_cycleTupleHeight hH n)).symm
    _ = _ := by
      rw [← lintegral_tsum]
      · apply lintegral_congr
        intro q
        rw [renewalMeasure, lintegral_sum_measure]
      · intro n
        have (n : ℕ) : IsProbabilityMeasure (convPow (ρ.map H) n) := by
          let _ : IsProbabilityMeasure (ρ.map H) :=
            (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).2 inferInstance
          induction n with
          | zero => rw [convPow_zero]; infer_instance
          | succ n ih => rw [convPow_succ]; infer_instance
        exact (hV.lintegral_prod_right' (ν := convPow (ρ.map H) n)).aemeasurable


/-- The terminal value extracted from a stopped mark gives the established
renewal step law for exponential triggers. -/
theorem map_markTerminalValue_cycleLaw {Ω : Type*} [MeasurableSpace Ω]
    {c : Characteristics} {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) :
    ((μ.prod (expMeasure 1)).map (fun p : Ω × ℝ => passageMark p.2 (y p.1))).map
      markTerminalValue = renewalStepLaw μ y := by
  have hM : Measurable (fun p : Ω × ℝ => passageMark p.2 (y p.1)) :=
    measurable_passageMark_dloc measurable_snd ((N4.measurable_driverPath hy).comp measurable_fst)
  rw [Measure.map_map measurable_markTerminalValue hM]
  unfold renewalStepLaw
  apply Measure.map_congr
  exact ae_of_all _ fun p => markTerminalValue_passageMark p.2 (y p.1)

/-- In an actual driver sampled with independent exponential triggers, the
cumulative height over any fixed number of cuts has the convolution power
of the renewal step law. -/
theorem map_splitDriverCycles_height {Ω : Type*} [MeasurableSpace Ω]
    {c : Characteristics} {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) (hdrift : ∀ᵐ w ∂μ, ζ w = ⊤ ∧ Filter.Tendsto (y w) Filter.atTop Filter.atTop)
    (n : ℕ) :
    let D := μ.map (N4.driverPath hy)
    let ν := expMeasure 1
    (D.prod (cycleTupleLaw ν n)).map
      (fun p => cycleTupleHeight markTerminalValue n (splitDriverCycles n p).1) =
        convPow (renewalStepLaw μ y) n := by
  dsimp only
  let _ := hy.isProbabilityMeasure
  let ν := expMeasure 1
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let D := μ.map (N4.driverPath hy)
  let M := (μ.prod ν).map (fun p : Ω × ℝ => passageMark p.2 (y p.1))
  let _ : IsProbabilityMeasure D :=
    (Measure.isProbabilityMeasure_map_iff (N4.measurable_driverPath hy).aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_passageMark_dloc measurable_snd
        ((N4.measurable_driverPath hy).comp measurable_fst)).aemeasurable).2 inferInstance
  have hs := measurePreserving_splitDriverCycles hy hdrift ν n
  have hH := measurable_cycleTupleHeight measurable_markTerminalValue n
  change (D.prod (cycleTupleLaw ν n)).map
    ((cycleTupleHeight markTerminalValue n ∘ Prod.fst) ∘ splitDriverCycles n) = _
  rw [← Measure.map_map (hH.comp measurable_fst) hs.measurable, hs.map_eq,
    ← Measure.map_map hH measurable_fst, Measure.map_fst_prod, measure_univ, one_smul,
    map_cycleTupleHeight M measurable_markTerminalValue, map_markTerminalValue_cycleLaw hy]


/-- The first draws from a trigger stream in their original order. -/
@[expose] def cycleTupleOfFun {A : Type*} : (n : ℕ) → (ℕ → A) → CycleTuple A n
  | 0 => fun _ => PUnit.unit
  | n + 1 => fun a => (a 0, cycleTupleOfFun n (fun i => a (i + 1)))

/-- The sum of complete-cycle heights is the absolute driver height at the
corresponding cut. This identifies the heights in the renewal convolution
with the actual translated driver splits. -/
theorem cycleTupleHeight_splitDriverCycles (f : DLoc) (a : ℕ → ℝ) (hf₀ : f.1 0 = 0)
    (n : ℕ) :
    cycleTupleHeight markTerminalValue n (splitDriverCycles n (f, cycleTupleOfFun n a)).1 =
      f.1 (driverCycleCut f a n) := by
  induction n generalizing f a with
  | zero =>
      change 0 = f.1 0
      exact hf₀.symm
  | succ n ih =>
      let T := (upperPassage (a 0) f.1).toNNReal
      let g := DLoc.shift T f
      have hg : g.1 0 = 0 := by
        change f.1 (T + 0) - f.1 T = 0
        simp
      have he : driverCycleCut f a 1 = T := by
        have hshift : (DLoc.shift 0 f).1 = f.1 := by
          funext u
          change f.1 (0 + u) - f.1 0 = f.1 u
          simp [hf₀]
        change 0 + (upperPassage (a 0) (DLoc.shift 0 f).1).toNNReal = T
        rw [hshift, zero_add]
      change markTerminalValue (passageMark (a 0) f.1) +
        cycleTupleHeight markTerminalValue n
          (splitDriverCycles n (g, cycleTupleOfFun n (fun i => a (i + 1)))).1 =
        f.1 (driverCycleCut f a (n + 1))
      rw [ih g _ hg, markTerminalValue_passageMark, driverCycleCut_succ_eq_restart, he]
      change f.1 T + (f.1 (T + driverCycleCut g (fun i => a (i + 1)) n) - f.1 T) =
        f.1 (T + driverCycleCut g (fun i => a (i + 1)) n)
      ring

end GrowthFragmentationMartingales.N17
