/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.CanonicalWindow
public import GrowthFragmentationMartingales.Proofs.Entrance.SelectedLimit
public import GrowthFragmentationMartingales.Proofs.Entrance.EquilibriumPath

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N17

private def reversePrefixIndex (n i : ℕ) : ℕ := if i < n then n - 1 - i else i

private theorem reversePrefixIndex_injective (n : ℕ) : Function.Injective (reversePrefixIndex n) := by
  intro i j h
  unfold reversePrefixIndex at h
  split_ifs at h <;> omega

private theorem cycleTupleOfFun_congr {A : Type*} (n : ℕ) {a b : ℕ → A}
    (h : ∀ i < n, a i = b i) : cycleTupleOfFun n a = cycleTupleOfFun n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
      change (a 0, cycleTupleOfFun n (fun i => a (i + 1))) =
        (b 0, cycleTupleOfFun n (fun i => b (i + 1)))
      rw [h 0 (Nat.zero_lt_succ n), ih (fun i hi => h (i + 1) (by omega))]

private theorem backwardWindowMarks_eq_reversed {Ω : Type*} (y : Ω → Path)
    (w : ℕ → Ω × ℝ) (n : ℕ) :
    backwardWindowMarks y w n =
      cycleTupleOfFun n (fun i => passageMark (w (reversePrefixIndex n i)).2
        (y (w (reversePrefixIndex n i)).1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (passageMark (w n).2 (y (w n).1), backwardWindowMarks y w n) =
        (passageMark (w (reversePrefixIndex (n + 1) 0)).2 (y (w (reversePrefixIndex (n + 1) 0)).1),
          cycleTupleOfFun n (fun i => passageMark (w (reversePrefixIndex (n + 1) (i + 1))).2
            (y (w (reversePrefixIndex (n + 1) (i + 1))).1)))
      have hz : reversePrefixIndex (n + 1) 0 = n := by simp [reversePrefixIndex]
      rw [hz, ih]
      congr 1
      apply cycleTupleOfFun_congr
      intro i hi
      have he : reversePrefixIndex (n + 1) (i + 1) = reversePrefixIndex n i := by
        unfold reversePrefixIndex
        split_ifs <;> omega
      rw [he]

/-- Chronologically ordered equilibrium marks have the same finite product
law as the complete marks retained by the positive-start window. -/
theorem measurePreserving_backwardWindowMarks {Ω : Type*} [MeasurableSpace Ω]
    {c : Characteristics} {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) (n : ℕ) :
    let ρ := μ.prod (expMeasure 1)
    let M := ρ.map (fun p : Ω × ℝ => passageMark p.2 (y p.1))
    MeasurePreserving (fun w => backwardWindowMarks y w n)
      (Measure.infinitePi (fun _ : ℕ => ρ)) (cycleTupleLaw M n) := by
  dsimp only
  let _ := hy.isProbabilityMeasure
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let ρ := μ.prod (expMeasure 1)
  let m (p : Ω × ℝ) := passageMark p.2 (y p.1)
  let M := ρ.map m
  have hm : Measurable m :=
    measurable_passageMark_dloc measurable_snd ((N4.measurable_driverPath hy).comp measurable_fst)
  let _ : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have h₁ : MeasurePreserving (fun (w : ℕ → Ω × ℝ) i => w (reversePrefixIndex n i))
      (Measure.infinitePi (fun _ : ℕ => ρ)) (Measure.infinitePi (fun _ : ℕ => ρ)) :=
    ⟨measurable_pi_iff.mpr fun i => measurable_pi_apply (reversePrefixIndex n i),
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => ρ)
        (reversePrefixIndex_injective n)⟩
  have h₂ : MeasurePreserving (fun (w : ℕ → Ω × ℝ) i => m (w i))
      (Measure.infinitePi (fun _ : ℕ => ρ)) (Measure.infinitePi (fun _ : ℕ => M)) :=
    ⟨measurable_pi_iff.mpr fun i => hm.comp (measurable_pi_apply i),
      Measure.infinitePi_map_pi _ (fun _ => hm)⟩
  have he := (measurePreserving_cycleTupleOfFun M n).comp (h₂.comp h₁)
  convert he using 1
  funext w
  exact backwardWindowMarks_eq_reversed y w n


/-- The canonical path law of the shifted driver has an unbounded Lamperti clock. -/
theorem ae_infiniteClock_driverPathLaw {c c' : Characteristics} {ωp β : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hβ : 0 ≤ β) :
    ∀ᵐ f ∂μ.map (N4.driverPath hy), lampertiTotal (-β) f.1 ⊤ = ⊤ := by
  have hcD : Measurable (fun f : DLoc => lampertiTotal (-β) f.1 ⊤) :=
    (N5.measurable_dloc_lampertiTotal (-β)).comp (measurable_const.prodMk measurable_id)
  exact (ae_map_iff (N4.measurable_driverPath hy).aemeasurable
      (p := fun f : DLoc => lampertiTotal (-β) f.1 ⊤ = ⊤)
      (measurableSet_eq_fun hcD measurable_const)).2
    ((shifted_driver_tendsto_atTop hc hs hy).mono fun _ h =>
      lampertiTotal_eq_top_of_tendsto hβ h.2)

/-- Bounded observations of the actual selected finite Lamperti window
converge to observations of the equilibrium window, with the clocks
measured from the first retained cut. -/
theorem tendsto_agedFiniteWindow_observations {c c' : Characteristics} {ωp β : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) (hβ : 0 < β) (n : ℕ)
    {j : ℕ} (s : Fin j → ℝ≥0) {g : (Fin j → ℝ) → ℝ} (hg : Continuous g)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ v, g v ∈ Icc 0 C) :
    let ν := expMeasure 1
    let P := (μ.map (N4.driverPath hy)).prod (triggerStreamLaw ν)
    let M := (μ.prod ν).map (fun p : Ω × ℝ => passageMark p.2 (y p.1))
    let σ := cycleTupleLaw M n
    let F (q : CycleTuple CycleMark n × (DriverStreamState × ℝ)) : ℝ≥0∞ :=
      ENNReal.ofReal (g (fun i => agedFiniteWindow β n q.1 q.2.1.1 q.2.2 (s i)))
    Tendsto (fun b => (∫⁻ p, selectedStreamWindowReward n F b p ∂P).toReal)
      atTop (𝓝 (∫ q, (∫ p, g (fun i =>
        agedFiniteWindow β n q (N4.driverPath hy p.1.1) p.2 (s i)) ∂equilibriumCycleLaw μ y) ∂σ)) := by
  dsimp only
  let F (p : CycleTuple CycleMark n × (DLoc × ℝ)) :=
    g (fun i => agedFiniteWindow β n p.1 p.2.1 p.2.2 (s i))
  have hF : Measurable F := hg.measurable.comp
    (measurable_pi_iff.mpr fun i => measurable_agedFiniteWindow β n (s i))
  have hgood := ae_infiniteClock_driverPathLaw hc hs hy hβ.le
  refine tendsto_selectedStreamWindowReward_equilibrium hc hs hy hlat n hF hC
    (fun p => hbound _) (ae_of_all _ fun q r => ?_)
  filter_upwards [hgood] with f hf
  have hcad : IsCadlag (agedFiniteWindow β n q f 0) := isCadlag_canonicalFiniteWindow n q f hf _
  have he : (fun a => F (q, (f, a))) = (fun a =>
      g (fun i => Real.exp (-a) * agedFiniteWindow β n q f 0 ((Real.exp (β * a)).toNNReal * s i))) :=
    funext fun a => congrArg g (funext fun i => agedFiniteWindow_eq_dilation β n q f a (s i))
  rw [he]
  exact ⟨(oneSided_dilated_observations hcad hβ s hg r).1,
    ⟨_, (oneSided_dilated_observations hcad hβ s hg r).2⟩⟩


/-- Observation of the aged retained window equals observation of the original
cell at the requested time plus the discarded physical clock. -/
theorem agedFiniteWindow_eq_postCut (β b : ℝ) (j n : ℕ) (p : DriverStreamState)
    (h₀ : p.1.1 0 = 0) (t : ℝ≥0) :
    let v := splitDriverStreamPrefix n (driverStreamResidual j p)
    let T := driverCycleCut p.1 p.2 j
    agedFiniteWindow β n v.1 v.2.1 (b - driverStreamHeight (j + n) p) t =
      cellProcess (-β) (Real.exp (-b)) p.1.1 ⊤
        (N5.eventTime (-β) (Real.exp (-b)) p.1.1 T + t) := by
  dsimp only
  let v := splitDriverStreamPrefix n (driverStreamResidual j p)
  let d := cycleTupleHeight markTerminalValue n v.1
  let x : PositiveMass := ⟨Real.exp (-(b - driverStreamHeight (j + n) p) - d), Real.exp_pos _⟩
  have he : x.1 = Real.exp (-b) * Real.exp (driverStreamHeight j p) := by
    change Real.exp (-(b - driverStreamHeight (j + n) p) - d) = _
    rw [← Real.exp_add, driverStreamHeight_add j n p]
    have hd : driverStreamHeight n (driverStreamResidual j p) = d := rfl
    rw [hd]
    congr 1
    ring
  change finiteWindow (canonicalWindowEvaluations (-β)) n (v.1, (v.2.1, (x, t))) = _
  rw [finiteWindow_splitDriverStreamPrefix]
  rw [he]
  exact (cellProcess_restart_driverStreamResidual (α := -β) (Real.exp_pos (-b)) j p h₀ t).symm

/-- The equilibrium expectation on chronological tuples can be integrated
on the candidate's original sample of independent backward draws. -/
theorem integral_agedFiniteWindow_equilibriumAssembly {c c' : Characteristics} {ωp β : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) (n : ℕ)
    {j : ℕ} (s : Fin j → ℝ≥0) {g : (Fin j → ℝ) → ℝ} (hg : Continuous g)
    {C : ℝ} (hbound : ∀ v, |g v| ≤ C) :
    let M := (μ.prod (expMeasure 1)).map (fun p : Ω × ℝ => passageMark p.2 (y p.1))
    (∫ q, (∫ p, g (fun i => agedFiniteWindow β n q (N4.driverPath hy p.1.1) p.2 (s i))
      ∂equilibriumCycleLaw μ y) ∂cycleTupleLaw M n) =
      ∫ w, g (fun i => agedFiniteWindow β n (backwardWindowMarks y w.1 n)
        (N4.driverPath hy w.2.1.1) w.2.2 (s i)) ∂equilibriumAssemblyLaw μ y := by
  dsimp only
  let _ := hy.isProbabilityMeasure
  let ν := expMeasure 1
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let P := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
  let E := equilibriumCycleLaw μ y
  let M := (μ.prod ν).map (fun p : Ω × ℝ => passageMark p.2 (y p.1))
  let σ := cycleTupleLaw M n
  let _ : IsProbabilityMeasure E := (equilibriumCycleLaw_isProbability hc hs hy hlat).1
  let _ : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_passageMark_dloc measurable_snd
        ((N4.measurable_driverPath hy).comp measurable_fst)).aemeasurable).2 inferInstance
  let G (p : CycleTuple CycleMark n × ((Ω × ℝ) × ℝ)) :=
    g (fun i => agedFiniteWindow β n p.1 (N4.driverPath hy p.2.1.1) p.2.2 (s i))
  have hG : Measurable G := hg.measurable.comp (measurable_pi_iff.mpr fun i =>
    (measurable_agedFiniteWindow β n (s i)).comp (measurable_fst.prodMk
      (((N4.measurable_driverPath hy).comp (measurable_fst.comp
        (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd))))
  have hGi : Integrable G (σ.prod E) :=
    (integrable_const C).mono' hG.aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]; exact hbound _)
  have he := preserving_prod_map (measurePreserving_backwardWindowMarks hy n)
    (MeasurePreserving.id E)
  change (∫ q, (∫ p, G (q, p) ∂E) ∂σ) =
    ∫ w, G (backwardWindowMarks y w.1 n, w.2) ∂P.prod E
  rw [← integral_prod _ hGi, ← he.map_eq]
  exact integral_map he.measurable.aemeasurable hG.aestronglyMeasurable

end GrowthFragmentationMartingales.N17
