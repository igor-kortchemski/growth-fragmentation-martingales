/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.WindowOccupation
public import Mathlib.Probability.Independence.InfinitePi

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N17

/-- An independent sequence of triggers, used on successive residual paths. -/
@[expose] noncomputable def triggerStreamLaw (ν : Measure ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => ν)

instance (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (triggerStreamLaw ν) := by
  unfold triggerStreamLaw
  infer_instance

theorem measurePreserving_streamHeadTail {A : Type*} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun a : ℕ → A => (a 0, fun i => a (i + 1)))
      (Measure.infinitePi (fun _ : ℕ => ν)) (ν.prod (Measure.infinitePi (fun _ : ℕ => ν))) := by
  let P := Measure.infinitePi (fun _ : ℕ => ν)
  let head (a : ℕ → A) := a 0
  let tail (a : ℕ → A) (i : ℕ) := a (i + 1)
  have hh : Measurable head := measurable_pi_apply 0
  have ht : Measurable tail := measurable_pi_iff.mpr fun i => measurable_pi_apply (i + 1)
  have hi : iIndepFun (fun (i : ℕ) (a : ℕ → A) => a i) P :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have hind := hi.indepFun_set ({0} : Set ℕ) (Ioi 0) (by simp [Set.disjoint_singleton_left])
    (fun i => measurable_pi_apply i)
  have hp : IndepFun head tail P := by
    exact hind.comp (measurable_pi_apply ⟨0, by simp⟩)
      (measurable_pi_iff.mpr fun i : ℕ => measurable_pi_apply ⟨i + 1, Nat.zero_lt_succ i⟩)
  refine ⟨hh.prodMk ht, ?_⟩
  change P.map (fun a => (head a, tail a)) = _
  rw [hp.map_prod_eq_prod_map_map hh.aemeasurable ht.aemeasurable]
  have h₀ : P.map head = ν := Measure.infinitePi_map_eval _ _
  have h₁ : P.map tail = P :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => ν) Nat.succ_injective
  rw [h₀, h₁]

theorem preserving_prod_map {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] {μ : Measure A} {ν : Measure B} [SFinite ν]
    {σ : Measure C} {τ : Measure D} {f : A → C} {g : B → D}
    (hf : MeasurePreserving f μ σ) (hg : MeasurePreserving g ν τ) :
    MeasurePreserving (Prod.map f g) (μ.prod ν) (σ.prod τ) := by
  refine ⟨hf.measurable.prodMap hg.measurable, ?_⟩
  rw [← Measure.map_prod_map _ _ hf.measurable hg.measurable, hf.map_eq, hg.map_eq]

/-- A split records its stopped mark and keeps the residual path and unused triggers. -/
@[expose] noncomputable def splitDriverStream (p : DLoc × (ℕ → ℝ)) :
    CycleMark × (DLoc × (ℕ → ℝ)) :=
  let v := splitDriverCycle (p.1, p.2 0)
  (v.1, v.2, fun i => p.2 (i + 1))

theorem measurePreserving_splitDriverStream {Ω : Type*} [MeasurableSpace Ω]
    {c : Characteristics} {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) (hdrift : ∀ᵐ w ∂μ, ζ w = ⊤ ∧ Tendsto (y w) atTop atTop)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    let D := μ.map (N4.driverPath hy)
    let M := (μ.prod ν).map (fun p : Ω × ℝ => passageMark p.2 (y p.1))
    let P := D.prod (triggerStreamLaw ν)
    MeasurePreserving splitDriverStream P (M.prod P) := by
  dsimp only
  let D := μ.map (N4.driverPath hy)
  let M := (μ.prod ν).map (fun p : Ω × ℝ => passageMark p.2 (y p.1))
  let _ := hy.isProbabilityMeasure
  let _ : IsProbabilityMeasure D :=
    (Measure.isProbabilityMeasure_map_iff (N4.measurable_driverPath hy).aemeasurable).2 inferInstance
  have h₁ := preserving_prod_map (MeasurePreserving.id D) (measurePreserving_streamHeadTail ν)
  have h₂ := (measurePreserving_prodAssoc D ν (triggerStreamLaw ν)).symm MeasurableEquiv.prodAssoc
  have h₃ := preserving_prod_map (measurePreserving_splitDriverCycle hy hdrift ν)
    (MeasurePreserving.id (triggerStreamLaw ν))
  have h₄ := measurePreserving_prodAssoc M D (triggerStreamLaw ν)
  exact h₄.comp (h₃.comp (h₂.comp h₁))

/-- Remove a fixed number of marks from the same driver and trigger stream. -/
@[expose] noncomputable def splitDriverStreamPrefix : (n : ℕ) →
    DLoc × (ℕ → ℝ) → CycleTuple CycleMark n × (DLoc × (ℕ → ℝ))
  | 0 => fun p => (PUnit.unit, p)
  | n + 1 => MeasurableEquiv.prodAssoc.symm ∘
      Prod.map id (splitDriverStreamPrefix n) ∘ splitDriverStream

/-- The used marks are independent of the residual path and the unused trigger stream. -/
theorem measurePreserving_splitDriverStreamPrefix {Ω : Type*} [MeasurableSpace Ω]
    {c : Characteristics} {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) (hdrift : ∀ᵐ w ∂μ, ζ w = ⊤ ∧ Tendsto (y w) atTop atTop)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) :
    let D := μ.map (N4.driverPath hy)
    let M := (μ.prod ν).map (fun p : Ω × ℝ => passageMark p.2 (y p.1))
    let P := D.prod (triggerStreamLaw ν)
    MeasurePreserving (splitDriverStreamPrefix n) P ((cycleTupleLaw M n).prod P) := by
  dsimp only
  let _ := hy.isProbabilityMeasure
  let D := μ.map (N4.driverPath hy)
  let M := (μ.prod ν).map (fun p : Ω × ℝ => passageMark p.2 (y p.1))
  let P := D.prod (triggerStreamLaw ν)
  let _ : IsProbabilityMeasure D :=
    (Measure.isProbabilityMeasure_map_iff (N4.measurable_driverPath hy).aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_passageMark_dloc measurable_snd
        ((N4.measurable_driverPath hy).comp measurable_fst)).aemeasurable).2 inferInstance
  change MeasurePreserving (splitDriverStreamPrefix n) P ((cycleTupleLaw M n).prod P)
  induction n with
  | zero =>
      change MeasurePreserving (fun p => (PUnit.unit, p)) P ((Measure.dirac PUnit.unit).prod P)
      exact ⟨measurable_const.prodMk measurable_id, (Measure.dirac_prod (ν := P) PUnit.unit).symm⟩
  | succ n ih =>
      have h₁ := measurePreserving_splitDriverStream hy hdrift ν
      have h₂ := preserving_prod_map (MeasurePreserving.id M) ih
      have h₃ := (measurePreserving_prodAssoc M (cycleTupleLaw M n) P).symm
        MeasurableEquiv.prodAssoc
      rw [splitDriverStreamPrefix, cycleTupleLaw]
      exact h₃.comp (h₂.comp h₁)


/-- Height and residual state at a fixed index in the trigger stream. -/
@[expose] noncomputable def driverStreamHeight (n : ℕ) (p : DLoc × (ℕ → ℝ)) : ℝ :=
  cycleTupleHeight markTerminalValue n (splitDriverStreamPrefix n p).1

@[expose] noncomputable def driverStreamResidual (n : ℕ) (p : DLoc × (ℕ → ℝ)) :
    DLoc × (ℕ → ℝ) :=
  (splitDriverStreamPrefix n p).2

private theorem driverStreamHeight_succ (n : ℕ) (p : DLoc × (ℕ → ℝ)) :
    driverStreamHeight (n + 1) p = markTerminalValue (splitDriverStream p).1 +
      driverStreamHeight n (splitDriverStream p).2 := rfl

private theorem driverStreamResidual_succ (n : ℕ) (p : DLoc × (ℕ → ℝ)) :
    driverStreamResidual (n + 1) p = driverStreamResidual n (splitDriverStream p).2 := rfl

/-- The state at the end of two successive blocks is obtained by advancing
the state after the first block. -/
theorem driverStreamResidual_add (n k : ℕ) (p : DLoc × (ℕ → ℝ)) :
    driverStreamResidual (n + k) p = driverStreamResidual k (driverStreamResidual n p) := by
  induction n generalizing p with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [Nat.succ_add, driverStreamResidual_succ, ih, driverStreamResidual_succ]

/-- At the end of two blocks the absolute height adds the second block's
relative height to the height at the first cut. -/
theorem driverStreamHeight_add (n k : ℕ) (p : DLoc × (ℕ → ℝ)) :
    driverStreamHeight (n + k) p =
      driverStreamHeight n p + driverStreamHeight k (driverStreamResidual n p) := by
  induction n generalizing p with
  | zero => rw [Nat.zero_add]; exact (zero_add _).symm
  | succ n ih =>
      rw [Nat.succ_add, driverStreamHeight_succ, ih, driverStreamHeight_succ,
        driverStreamResidual_succ, add_assoc]

/-- The residual state after a fixed prefix has the original stream law and
is independent of the discarded height. -/
theorem measurePreserving_driverStreamHeight_residual {Ω : Type*} [MeasurableSpace Ω]
    {c : Characteristics} {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) (hdrift : ∀ᵐ w ∂μ, ζ w = ⊤ ∧ Tendsto (y w) atTop atTop)
    (n : ℕ) :
    let P := (μ.map (N4.driverPath hy)).prod (triggerStreamLaw (expMeasure 1))
    MeasurePreserving (fun p => (driverStreamHeight n p, driverStreamResidual n p)) P
      ((BGW.Probability.convPow (renewalStepLaw μ y) n).prod P) := by
  dsimp only
  let _ := hy.isProbabilityMeasure
  let ν := expMeasure 1
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let D := μ.map (N4.driverPath hy)
  let M := (μ.prod ν).map (fun p : Ω × ℝ => passageMark p.2 (y p.1))
  let P := D.prod (triggerStreamLaw ν)
  let _ : IsProbabilityMeasure D :=
    (Measure.isProbabilityMeasure_map_iff (N4.measurable_driverPath hy).aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_passageMark_dloc measurable_snd
        ((N4.measurable_driverPath hy).comp measurable_fst)).aemeasurable).2 inferInstance
  have h := measurePreserving_splitDriverStreamPrefix hy hdrift ν n
  have hH : MeasurePreserving (cycleTupleHeight markTerminalValue n) (cycleTupleLaw M n)
      (BGW.Probability.convPow (renewalStepLaw μ y) n) := by
    refine ⟨measurable_cycleTupleHeight measurable_markTerminalValue n, ?_⟩
    rw [map_cycleTupleHeight M measurable_markTerminalValue, map_markTerminalValue_cycleLaw hy]
  exact (preserving_prod_map hH (MeasurePreserving.id P)).comp h

/-- On a centered driver, the prefix height on the stream is the actual
driver height at the corresponding absolute cut. -/
theorem driverStreamHeight_eq_at_cut (p : DLoc × (ℕ → ℝ)) (h₀ : p.1.1 0 = 0)
    (n : ℕ) : driverStreamHeight n p = p.1.1 (driverCycleCut p.1 p.2 n) := by
  have he (n : ℕ) (p : DLoc × (ℕ → ℝ)) :
      (splitDriverStreamPrefix n p).1 = (splitDriverCycles n (p.1, cycleTupleOfFun n p.2)).1 := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih =>
        change ((splitDriverStream p).1, (splitDriverStreamPrefix n (splitDriverStream p).2).1) =
          ((splitDriverStream p).1, (splitDriverCycles n
            ((splitDriverStream p).2.1, cycleTupleOfFun n (splitDriverStream p).2.2)).1)
        rw [ih]
  exact (congrArg (cycleTupleHeight markTerminalValue n) (he n p)).trans
    (cycleTupleHeight_splitDriverCycles p.1 p.2 h₀ n)


/-- Each prefix height has the convolution power of the renewal step law. -/
theorem map_driverStreamHeight {Ω : Type*} [MeasurableSpace Ω]
    {c : Characteristics} {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) (hdrift : ∀ᵐ w ∂μ, ζ w = ⊤ ∧ Tendsto (y w) atTop atTop)
    (n : ℕ) :
    let P := (μ.map (N4.driverPath hy)).prod (triggerStreamLaw (expMeasure 1))
    P.map (driverStreamHeight n) = BGW.Probability.convPow (renewalStepLaw μ y) n := by
  dsimp only
  let _ := hy.isProbabilityMeasure
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let _ : IsProbabilityMeasure (μ.map (N4.driverPath hy)) :=
    (Measure.isProbabilityMeasure_map_iff (N4.measurable_driverPath hy).aemeasurable).2 inferInstance
  have h := measurePreserving_driverStreamHeight_residual hy hdrift n
  dsimp only at h
  have hh := congrArg (Measure.map Prod.fst) h.map_eq
  rw [Measure.map_map measurable_fst h.measurable, Measure.map_fst_prod,
    measure_univ, one_smul] at hh
  exact hh

/-- Almost surely the successive cut heights on the same trigger stream
are increasing. This also covers zero age at the left endpoint of a cycle. -/
theorem ae_monotone_driverStreamHeight {c c' : Characteristics} {ωp : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) :
    let P := (μ.map (N4.driverPath hy)).prod (triggerStreamLaw (expMeasure 1))
    ∀ᵐ p ∂P, Monotone (fun n => driverStreamHeight n p) := by
  dsimp only
  let _ := hy.isProbabilityMeasure
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let D := μ.map (N4.driverPath hy)
  let P := D.prod (triggerStreamLaw (expMeasure 1))
  let V := renewalStepLaw μ y
  let _ : IsProbabilityMeasure D :=
    (Measure.isProbabilityMeasure_map_iff (N4.measurable_driverPath hy).aemeasurable).2 inferInstance
  obtain ⟨hν, hpos, _⟩ := renewalStepLaw_properties hc hs hy hlat
  let _ : IsProbabilityMeasure V := hν
  have (n : ℕ) : IsProbabilityMeasure (BGW.Probability.convPow V n) := by
    induction n with
    | zero => rw [BGW.Probability.convPow_zero]; infer_instance
    | succ n ih => rw [BGW.Probability.convPow_succ]; infer_instance
  have hdrift := shifted_driver_tendsto_atTop hc hs hy
  have hH := measurePreserving_driverStreamHeight_residual hy hdrift 1
  have hmap : P.map (driverStreamHeight 1) = V := by
    rw [map_driverStreamHeight hy hdrift, BGW.Probability.convPow_succ,
      BGW.Probability.convPow_zero, Measure.dirac_zero_conv]
  have h₁ : ∀ᵐ p ∂P, 0 < driverStreamHeight 1 p := by
    have hh : ∀ᵐ h ∂V, 0 < h := hpos
    have hm : Measurable (driverStreamHeight 1) := hH.measurable.fst
    rw [← hmap] at hh
    exact (ae_map_iff hm.aemeasurable (p := fun h : ℝ => 0 < h) measurableSet_Ioi).1 hh
  have hz (n : ℕ) : ∀ᵐ p ∂P, driverStreamHeight n p ≤ driverStreamHeight (n + 1) p := by
    have h := measurePreserving_driverStreamHeight_residual hy hdrift n
    have he := (Measure.quasiMeasurePreserving_snd (μ := BGW.Probability.convPow V n) (ν := P)).ae h₁
    filter_upwards [h.quasiMeasurePreserving.ae he] with p hp
    rw [driverStreamHeight_add]
    exact le_add_of_nonneg_right hp.le
  exact (ae_all_iff.mpr hz).mono fun _ hp => monotone_nat_of_le_succ hp


/-- The heights along the single trigger stream eventually exceed every bound. -/
theorem ae_tendsto_driverStreamHeight {c c' : Characteristics} {ωp : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) :
    let P := (μ.map (N4.driverPath hy)).prod (triggerStreamLaw (expMeasure 1))
    ∀ᵐ p ∂P, Tendsto (fun n => driverStreamHeight n p) atTop atTop := by
  dsimp only
  let V := renewalStepLaw μ y
  let P := (μ.map (N4.driverPath hy)).prod (triggerStreamLaw (expMeasure 1))
  obtain ⟨hν, hpos, _⟩ := renewalStepLaw_properties hc hs hy hlat
  let _ : IsProbabilityMeasure V := hν
  obtain ⟨q, hq, hbound⟩ := exists_geom_convPow_Iic V hpos
  have hdrift := shifted_driver_tendsto_atTop hc hs hy
  have he (j : ℕ) : ∀ᵐ p ∂P, ∃ n, (j : ℝ) < driverStreamHeight n p := by
    let B : Set (DLoc × (ℕ → ℝ)) := {p | ∀ n, driverStreamHeight n p ≤ (j : ℝ)}
    have hb (n : ℕ) : P B ≤ ENNReal.ofReal (Real.exp j) * q ^ n := by
      have hm : Measurable (driverStreamHeight n) :=
        (measurePreserving_driverStreamHeight_residual hy hdrift n).measurable.fst
      calc
        _ ≤ P ((driverStreamHeight n) ⁻¹' Iic (j : ℝ)) :=
          measure_mono fun p (hp : ∀ n, driverStreamHeight n p ≤ (j : ℝ)) => hp n
        _ = BGW.Probability.convPow V n (Iic (j : ℝ)) := by
          rw [← Measure.map_apply hm measurableSet_Iic, map_driverStreamHeight hy hdrift]
        _ ≤ _ := hbound j n
    have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp j) * q ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Real.exp j))
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq) (Or.inr ENNReal.ofReal_ne_top)
    have hzero : P B = 0 := le_antisymm (ge_of_tendsto ht (Eventually.of_forall hb)) bot_le
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero] with p hp
    change ¬ (∀ n, driverStreamHeight n p ≤ (j : ℝ)) at hp
    push Not at hp
    exact hp
  filter_upwards [ae_monotone_driverStreamHeight hc hs hy hlat, ae_all_iff.mpr he] with p hm hp
  refine tendsto_atTop.mpr fun b => ?_
  obtain ⟨j, hj⟩ := exists_nat_gt b
  obtain ⟨n, hn⟩ := hp j
  filter_upwards [eventually_ge_atTop n] with m hnm
  exact hj.le.trans (hn.le.trans (hm hnm))


/-- The residual state on the common stream has the original driver shifted
by the absolute cut time. -/
theorem driverStreamResidual_path_eq_shift (n : ℕ) (p : DLoc × (ℕ → ℝ))
    (h₀ : p.1.1 0 = 0) :
    (driverStreamResidual n p).1 = DLoc.shift (driverCycleCut p.1 p.2 n) p.1 := by
  have hz (v : DLoc) (h : v.1 0 = 0) : DLoc.shift 0 v = v := by
    apply Subtype.ext
    funext t
    change v.1 (0 + t) - v.1 0 = v.1 t
    simp [h]
  induction n generalizing p with
  | zero => exact (hz p.1 h₀).symm
  | succ n ih =>
      let T := (upperPassage (p.2 0) p.1.1).toNNReal
      have hT : driverCycleCut p.1 p.2 1 = T := by
        change 0 + (upperPassage (p.2 0) (DLoc.shift 0 p.1).1).toNNReal = T
        rw [hz p.1 h₀, zero_add]
      let q := (splitDriverStream p).2
      have hq : q.1.1 0 = 0 := by
        change p.1.1 (T + 0) - p.1.1 T = 0
        simp
      rw [driverStreamResidual_succ, ih q hq, driverCycleCut_succ_eq_restart, hT]
      change DLoc.shift (driverCycleCut (DLoc.shift T p.1) (fun i => p.2 (i + 1)) n)
        (DLoc.shift T p.1) = _
      rw [DLoc.shift_shift]

/-- At the physical time of any selected cut, the original Lamperti cell
agrees with the positive cell reconstructed from the residual state. -/
theorem cellProcess_restart_driverStreamResidual {α x : ℝ} (hx : 0 < x)
    (n : ℕ) (p : DLoc × (ℕ → ℝ)) (h₀ : p.1.1 0 = 0) (s : ℝ≥0) :
    cellProcess α x p.1.1 ⊤ (N5.eventTime α x p.1.1 (driverCycleCut p.1 p.2 n) + s) =
      cellProcess α (x * Real.exp (driverStreamHeight n p)) (driverStreamResidual n p).1.1 ⊤ s := by
  rw [driverStreamHeight_eq_at_cut p h₀, driverStreamResidual_path_eq_shift n p h₀]
  have h := N6.cellProcess_restart_eventTime (α := α) (ζ := ⊤) p.1.2 hx
    (a := driverCycleCut p.1 p.2 n) ENNReal.coe_lt_top s
  rw [ENNReal.top_sub_coe] at h
  exact h


/-- Taking the first draws from an independent stream gives the finite
ordered product law. -/
theorem measurePreserving_cycleTupleOfFun {A : Type*} [MeasurableSpace A]
    (ν : Measure A) [IsProbabilityMeasure ν] (n : ℕ) :
    MeasurePreserving (cycleTupleOfFun n) (Measure.infinitePi (fun _ : ℕ => ν))
      (cycleTupleLaw ν n) := by
  let P := Measure.infinitePi (fun _ : ℕ => ν)
  induction n with
  | zero =>
      change MeasurePreserving (fun _ : ℕ → A => PUnit.unit) P (Measure.dirac PUnit.unit)
      exact ⟨measurable_const, by rw [Measure.map_const, measure_univ, one_smul]⟩
  | succ n ih =>
      exact (preserving_prod_map (MeasurePreserving.id ν) ih).comp
        (measurePreserving_streamHeadTail ν)

end GrowthFragmentationMartingales.N17
