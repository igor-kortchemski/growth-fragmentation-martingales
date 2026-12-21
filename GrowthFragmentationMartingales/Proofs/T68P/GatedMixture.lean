/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.BinaryTransfer
public import GrowthFragmentationMartingales.Proofs.T68P.SwitchMixture

/-!
Pass to the limit in the three weighted restart tests at a matched split. The root path supplies the test on inactive samples.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68P

private theorem tendsto_probability_map_of_sequential_join
    {E F : Type*} [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E]
    [PseudoMetricSpace F] [MeasurableSpace F] [BorelSpace F]
    {Q : ℕ → ProbabilityMeasure E} {R : ProbabilityMeasure E}
    (hQ : Tendsto Q atTop (𝓝 R)) {J : ℕ → E → F} {J' : E → F}
    (hJ : ∀ n, Measurable (J n)) (hJ' : Measurable J')
    (hlim : ∀ᵐ z ∂(R : Measure E), ∀ u : ℕ → E, Tendsto u atTop (𝓝 z) →
      Tendsto (fun n => J n (u n)) atTop (𝓝 (J' z))) :
    Tendsto (fun n => (Q n).map (J n)) atTop (𝓝 (R.map J')) := by
  refine tendsto_weighted_restart_mixture_with_joins (E := E) (F := F)
    (I := Unit) (Measure.dirac ()) (fun _ _ _ => 1) (fun _ _ => 1)
    (fun n _ _ => Q n) (fun _ _ => R) (fun n _ _ => J n) (fun _ _ => J')
    (fun _ _ => aemeasurable_const) (fun _ => ae_of_all _ fun _ => ?_)
    (fun _ => ae_of_all _ fun _ => hQ) (fun n _ _ => hJ n) (fun _ _ => hJ')
    (fun _ => ae_of_all _ fun _ => hlim) (fun _ _ => measurable_const) ?_ ?_
  · simp only [liminf_const, le_refl]
  · intro n S hS
    simp
  · intro S hS
    simp

private theorem probability_map_const {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (Q : ProbabilityMeasure E) (x : F) :
    Q.map (fun _ => x) = diracProba x := by
  apply Subtype.ext
  ext S hS
  change (Q.map (fun _ => x) : Measure F) S = Measure.dirac x S
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_const hS]
  by_cases hx : x ∈ S
  · rw [show (fun _ : E => x) ⁻¹' S = univ by ext; simp [hx]]
    simp [Measure.dirac_apply' _ hS, hx]
  · rw [show (fun _ : E => x) ⁻¹' S = ∅ by ext; simp [hx]]
    simp [Measure.dirac_apply' _ hS, hx]

/-- On the active branches use the three joined channels, and on the
other branch use only the stopped-root observation. The discrete law
can dominate the tested mixture on exceptional uncoded samples. -/
theorem tendsto_weighted_restart_mixture_with_gated_joins
    {W E F I : Type*} [MeasurableSpace W] [Fintype I]
    [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E]
    [PseudoMetricSpace F] [MeasurableSpace F] [BorelSpace F]
    (ρ : Measure W) (d : ℕ → W → I → ℝ≥0∞) (e : W → I → ℝ≥0∞)
    (Q : ℕ → W → I → ProbabilityMeasure E) (R : W → I → ProbabilityMeasure E)
    (A : ℕ → Set W) (B : Set W)
    (J : ℕ → W → E → F) (J' : W → E → F)
    (X : ℕ → W → F) (Y : W → F)
    (hd : ∀ n i, AEMeasurable (fun w => d n w i) ρ)
    (hw : ∀ i, ∀ᵐ w ∂ρ, e w i ≤ liminf (fun n => d n w i) atTop)
    (hactive : ∀ i, ∀ᵐ w ∂ρ, w ∈ B →
      (∀ᶠ n in atTop, w ∈ A n) ∧ Tendsto (fun n => Q n w i) atTop (𝓝 (R w i)) ∧
        ∀ᵐ z ∂(R w i : Measure E), ∀ u : ℕ → E, Tendsto u atTop (𝓝 z) →
          Tendsto (fun n => J n w (u n)) atTop (𝓝 (J' w z)))
    (hinactive : ∀ᵐ w ∂ρ, w ∉ B →
      (∀ᶠ n in atTop, w ∉ A n) ∧ Tendsto (fun n => X n w) atTop (𝓝 (Y w)))
    (hJ : ∀ n w, Measurable (J n w)) (hJ' : ∀ w, Measurable (J' w)) :
    let Fₙ (n : ℕ) (w : W) (z : E) := if w ∈ A n then J n w z else X n w
    let Fend (w : W) (z : E) := if w ∈ B then J' w z else Y w
    let Uₙ (n : ℕ) (w : W) (i : I) := (Q n w i).map (Fₙ n w)
    let Uend (w : W) (i : I) := (R w i).map (Fend w)
    (∀ n i, Measurable (fun w => (Uₙ n w i : Measure F))) →
    ∀ {U : ℕ → ProbabilityMeasure F} {V : ProbabilityMeasure F},
      (∀ n S, MeasurableSet S →
        (∑ i, ∫⁻ w, d n w i * (Uₙ n w i : Measure F) S ∂ρ) ≤ (U n : Measure F) S) →
      (∀ S, MeasurableSet S →
        (V : Measure F) S = ∑ i, ∫⁻ w, e w i * (Uend w i : Measure F) S ∂ρ) →
      Tendsto U atTop (𝓝 V) := by
  intro Fₙ Fend Uₙ Uend hm U V hU hV
  refine tendsto_weighted_restart_mixture_of_le ρ d e Uₙ Uend hd hm hw (fun i => ?_) hU hV
  filter_upwards [hactive i, hinactive] with w h₁ h₀
  by_cases h : w ∈ B
  · obtain ⟨hgate, hQR, hlim⟩ := h₁ h
    have H := tendsto_probability_map_of_sequential_join hQR (fun n => hJ n w) (hJ' w) hlim
    change Tendsto (fun n => (Q n w i).map (Fₙ n w)) atTop (𝓝 ((R w i).map (Fend w)))
    rw [show Fend w = J' w by funext z; simp [Fend, h]]
    apply H.congr'
    filter_upwards [hgate] with n hn
    rw [show Fₙ n w = J n w by funext z; simp [Fₙ, hn]]
  · obtain ⟨hgate, hlim⟩ := h₀ h
    have H := continuous_diracProba.continuousAt.tendsto.comp hlim
    change Tendsto (fun n => (Q n w i).map (Fₙ n w)) atTop (𝓝 ((R w i).map (Fend w)))
    rw [show Fend w = fun _ => Y w by funext z; simp [Fend, h], probability_map_const]
    apply H.congr'
    filter_upwards [hgate] with n hn
    rw [show Fₙ n w = fun _ => X n w by funext z; simp [Fₙ, hn], probability_map_const]
    rfl

open T68R

abbrev RestartPathPair (D : ℕ) :=
  CadlagPath (cutoffAddresses D → ℝ) × CadlagPath (cutoffAddresses D → ℝ)

@[expose] noncomputable def siblingPair
    {E : Type*} [MeasurableSpace E] (Q O : Bool → ProbabilityMeasure E) (i : Option Bool) :
    ProbabilityMeasure (E × E) :=
  (if i = some false then O false else Q false).prod
    (if i = some true then O true else Q true)

set_option maxHeartbeats 600000 in
/-- One moving-depth successor provided the matched parent histories
carry the discrete and continuous weights and tested mixtures. -/
theorem tendsto_weighted_binary_join_at_random_cutoff
    {W : Type*} [MeasurableSpace W] (ρ : Measure W) (θ : ℝ) (D : ℕ)
    (Q O : ℕ → ℕ → ProbabilityMeasure (CadlagPath (cutoffAddresses D → ℝ)))
    (R L : ℝ → ProbabilityMeasure (CadlagPath (cutoffAddresses D → ℝ)))
    {S : Set ℝ}
    (hQ : ∀ (u v : ℕ → ℕ) {b : ℝ}, b ∈ S → Tendsto u atTop atTop →
      Tendsto (fun n => (v n : ℝ) / u n) atTop (𝓝 b) →
      Tendsto (fun n => Q (u n) (v n)) atTop (𝓝 (R b)))
    (hO : ∀ (u v : ℕ → ℕ) {b : ℝ}, b ∈ S → Tendsto u atTop atTop →
      Tendsto (fun n => (v n : ℝ) / u n) atTop (𝓝 b) →
      Tendsto (fun n => O (u n) (v n)) atTop (𝓝 (L b)))
    (hAC : ∀ b ∈ S, (L b : Measure (CadlagPath (cutoffAddresses D → ℝ))) ≪ (R b : Measure (CadlagPath (cutoffAddresses D → ℝ))))
    {p : Bool → ℕ → W → ℕ} {K : ℕ → W → ℕ} {b : Bool → W → ℝ}
    (hp : ∀ i n, Measurable (p i n)) (hK : ∀ n, Measurable (K n))
    {P : ℕ → W → StoppedRestartParent} {P' : W → StoppedRestartParent}
    (hP : ∀ n, Measurable (P n))
    {X : ℕ → W → CadlagPath (cutoffAddresses (D + 1) → ℝ)}
    {Y : W → CadlagPath (cutoffAddresses (D + 1) → ℝ)}
    (hX : ∀ n, Measurable (X n))
    (A : ℕ → Set W) (hA : ∀ n, MeasurableSet (A n))
    (hactive : ∀ᵐ w ∂ρ, (P' w).1 = true →
      (∀ᶠ n in atTop, w ∈ A n) ∧ Tendsto (fun n => P n w) atTop (𝓝 (P' w)) ∧
      (∀ i, b i w ∈ S ∧ Tendsto (fun n => p i n w) atTop atTop ∧
        Tendsto (fun n => (K n w : ℝ) / p i n w) atTop (𝓝 (b i w))) ∧
      0 < (P' w).2.1 ∧ (∀ i, 0 < (P' w).2.2.1 i) ∧
      (∃ m > (0 : ℝ),
        (∀ t < (P' w).2.1, m ≤ (P' w).2.2.2 t) ∧
        (∀ t ≥ (P' w).2.1, (P' w).2.2.2 t = 0) ∧
        (∀ᶠ n in atTop, ∀ t < (P n w).2.1, m ≤ (P n w).2.2.2 t) ∧
        (∀ᶠ n in atTop, (P n w).2.2.2 (P n w).2.1 = 0)) ∧
      (∀ᵐ z ∂((R (b false w)).prod (R (b true w)) : Measure (RestartPathPair D)),
        ∀ (i j : cutoffAddresses D) t, (P' w).2.1 < t →
          drop (fun r => fromBirthPath (P' w).2.1
            (restartAgePath θ D (P' w, z.1, z.2) false) r i) t = 0 ∨
          drop (fun r => fromBirthPath (P' w).2.1
            (restartAgePath θ D (P' w, z.1, z.2) true) r j) t = 0))
    (hinactive : ∀ᵐ w ∂ρ, (P' w).1 = false →
      (∀ᶠ n in atTop, w ∉ A n) ∧ Tendsto (fun n => X n w) atTop (𝓝 (Y w)))
    (d : ℕ → W → Option Bool → ℝ≥0∞) (e : W → Option Bool → ℝ≥0∞)
    (hd : ∀ n i, AEMeasurable (fun w => d n w i) ρ)
    (hw : ∀ i, ∀ᵐ w ∂ρ, e w i ≤ liminf (fun n => d n w i) atTop) :
    let Q' (n : ℕ) (w : W) := siblingPair
      (fun i => Q (p i n w) (K n w)) (fun i => O (p i n w) (K n w))
    let R' (w : W) := siblingPair (fun i => R (b i w)) (fun i => L (b i w))
    let Fₙ (n : ℕ) (w : W) (z : RestartPathPair D) :=
      if w ∈ A n then joinedRestartPath θ D (P n w, z.1, z.2) else X n w
    let Fend (w : W) (z : RestartPathPair D) :=
      if (P' w).1 = true then joinedRestartPath θ D (P' w, z.1, z.2) else Y w
    ∀ {U : ℕ → ProbabilityMeasure (CadlagPath (cutoffAddresses (D + 1) → ℝ))}
      {V : ProbabilityMeasure (CadlagPath (cutoffAddresses (D + 1) → ℝ))},
      (∀ n T, MeasurableSet T →
        (∑ i, ∫⁻ w, d n w i * ((Q' n w i).map (Fₙ n w) : Measure (CadlagPath (cutoffAddresses (D + 1) → ℝ))) T ∂ρ) ≤ (U n : Measure (CadlagPath (cutoffAddresses (D + 1) → ℝ))) T) →
      (∀ T, MeasurableSet T →
        (V : Measure (CadlagPath (cutoffAddresses (D + 1) → ℝ))) T = ∑ i, ∫⁻ w, e w i * ((R' w i).map (Fend w) : Measure (CadlagPath (cutoffAddresses (D + 1) → ℝ))) T ∂ρ) →
      Tendsto U atTop (𝓝 V) := by
  intro Q' R' Fₙ Fend U V hU hV
  let B : Set W := {w | (P' w).1 = true}
  let J (n : ℕ) (w : W) (z : RestartPathPair D) := joinedRestartPath θ D (P n w, z.1, z.2)
  let J' (w : W) (z : RestartPathPair D) := joinedRestartPath θ D (P' w, z.1, z.2)
  have hJ (n : ℕ) : Measurable (fun a : W × RestartPathPair D => J n a.1 a.2) :=
    (measurable_joinedRestartPath θ D).comp (((hP n).comp measurable_fst).prodMk measurable_snd)
  have hJ' (w : W) : Measurable (J' w) :=
    (measurable_joinedRestartPath θ D).comp (measurable_const.prodMk measurable_id)
  have hInactive : ∀ᵐ w ∂ρ, w ∉ B →
      (∀ᶠ n in atTop, w ∉ A n) ∧ Tendsto (fun n => X n w) atTop (𝓝 (Y w)) := by
    filter_upwards [hinactive] with w hw hn
    cases hflag : (P' w).1
    · exact hw hflag
    · exact (hn hflag).elim
  have hJm (n : ℕ) : Measurable (fun a : W × RestartPathPair D => Fₙ n a.1 a.2) :=
    (hJ n).ite (measurable_fst (hA n)) ((hX n).comp measurable_fst)
  let _ : PseudoMetricSpace (CadlagPath (cutoffAddresses (D + 1) → ℝ)) :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
  refine tendsto_weighted_restart_mixture_with_gated_joins ρ d e Q' R' A B J J' X Y hd hw ?_
    hInactive (fun n w => (hJ n).comp (measurable_const.prodMk measurable_id)) hJ' ?_ hU
    (fun T hT => by
      rw [hV T hT]
      refine Finset.sum_congr rfl fun i _ => lintegral_congr fun w => ?_
      refine congrArg (fun k : RestartPathPair D → CadlagPath (cutoffAddresses (D + 1) → ℝ) =>
        e w i * ((R' w i).map k : Measure (CadlagPath (cutoffAddresses (D + 1) → ℝ))) T) ?_
      funext z
      dsimp only [Fend, J']
      split_ifs <;> first | rfl | contradiction)
  · intro i
    filter_upwards [hactive] with w hw hB
    obtain ⟨hgate, hPlim, hpar, hs, hx, ⟨m, hm, hlive, hstop, hlive', hstop'⟩, hsep⟩ := hw hB
    have hc (j : Bool) : Tendsto (fun n => if i = some j then O (p j n w) (K n w) else Q (p j n w) (K n w))
        atTop (𝓝 (if i = some j then L (b j w) else R (b j w))) := by
      by_cases hj : i = some j
      · simp only [hj, ite_true]
        exact hO _ _ (hpar j).1 (hpar j).2.1 (hpar j).2.2
      · simp only [hj, ite_false]
        exact hQ _ _ (hpar j).1 (hpar j).2.1 (hpar j).2.2
    refine ⟨hgate, ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      ((hc false).prodMk_nhds (hc true)), ?_⟩
    have hac (j : Bool) :
        ((if i = some j then L (b j w) else R (b j w)) : Measure (CadlagPath (cutoffAddresses D → ℝ))) ≪ (R (b j w) : Measure (CadlagPath (cutoffAddresses D → ℝ))) := by
      split_ifs
      · exact hAC _ (hpar j).1
      · exact Measure.AbsolutelyContinuous.rfl
    have hprod : (R' w i : Measure _) ≪ ((R (b false w)).prod (R (b true w)) : Measure (RestartPathPair D)) :=
      by
        have hcast (j : Bool) : ((if i = some j then L (b j w) else R (b j w)) :
            ProbabilityMeasure (CadlagPath (cutoffAddresses D → ℝ))).toMeasure =
            if i = some j then (L (b j w) : Measure _) else R (b j w) := by
          split_ifs <;> rfl
        simp only [R', siblingPair, ProbabilityMeasure.toMeasure_prod, hcast]
        exact (hac false).prod (hac true)
    filter_upwards [hprod.ae_le hsep] with z hz u hu
    exact tendsto_joinedRestartPath_of_split θ D (hPlim.prodMk_nhds hu) hB hs hx hm
      hlive hstop hlive' hstop' hz
  · intro n i
    apply Measure.measurable_of_measurable_coe
    intro T hT
    have H (w : W) : ((Q' n w i).map (Fₙ n w) : Measure (CadlagPath (cutoffAddresses (D + 1) → ℝ))) T =
        (Q' n w i : Measure _) {z | Fₙ n w z ∈ T} := by
      have hFn : Measurable (Fₙ n w) :=
        (hJm n).comp (measurable_const.prodMk measurable_id)
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hFn hT]
      rfl
    change Measurable (fun w => ((Q' n w i).map (Fₙ n w) : Measure
      (CadlagPath (cutoffAddresses (D + 1) → ℝ))) T)
    simp_rw [H]
    let obs (w : W × (ℕ × ℕ × ℕ)) :=
      (siblingPair (fun b => Q (if b then w.2.2.1 else w.2.1) w.2.2.2)
        (fun b => O (if b then w.2.2.1 else w.2.1) w.2.2.2) i : Measure _) {z | Fₙ n w.1 z ∈ T}
    have hObs : Measurable obs := by
      apply measurable_from_prod_countable_left
      intro v
      let M := (siblingPair (fun b => Q (if b then v.2.1 else v.1) v.2.2)
        (fun b => O (if b then v.2.1 else v.1) v.2.2) i : Measure (RestartPathPair D))
      change Measurable (fun w => M {z | Fₙ n w z ∈ T})
      exact measurable_measure_prodMk_left (ν := M) ((hJm n) hT)
    exact hObs.comp
      (measurable_id.prodMk ((hp false n).prodMk ((hp true n).prodMk (hK n))))

/-- The area-tilted binary-depth restart law is absolutely continuous
with respect to its ordinary counterpart. -/
theorem jointLaw_areaTilted_absolutelyContinuous
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure (Ω × (ℕ → ℕ))} [IsProbabilityMeasure P]
    {x q : ℝ} {Ar : Ω → Measure (ℕ → ℕ)} (hP : IsAreaTiltedLaw x μ q Ar P)
    {D : ℕ} {Y : Ω → ℝ≥0 → cutoffAddresses D → ℝ}
    (hY : AEPath μ Y) :
    (jointLaw P (fun z => Y z.1) (fun _ => ()) : Measure (T68P.BinaryDepthObservation D)) ≪
      (jointLaw μ Y (fun _ => ()) : Measure (T68P.BinaryDepthObservation D)) := by
  let F := pairPath Y (fun _ => ())
  have hF : AEMeasurable F μ := hY.aemeasurable_pairPath aemeasurable_const
  have hmap : P.map Prod.fst ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk fun S hS hS₀ => ?_
    rw [Measure.map_apply measurable_fst hS,
      show Prod.fst ⁻¹' S = S ×ˢ (univ : Set (ℕ → ℕ)) by ext; simp,
      hP S hS univ MeasurableSet.univ, Measure.restrict_eq_zero.mpr hS₀, lintegral_zero_measure, mul_zero]
  rw [toMeasure_jointLaw, toMeasure_jointLaw]
  change P.map (F ∘ Prod.fst) ≪ μ.map F
  rw [← AEMeasurable.map_map_of_aemeasurable (hF.mono_ac hmap) measurable_fst.aemeasurable]
  refine Measure.AbsolutelyContinuous.mk fun S hS hz => ?_
  rw [Measure.map_apply_of_aemeasurable hF hS] at hz
  rw [Measure.map_apply_of_aemeasurable (hF.mono_ac hmap) hS]
  exact hmap hz

/-- The area-weighted fresh array kernel has the same binary path law
as the original area-tilted cell observation at a regular cutoff. -/
theorem unitRestartObservationLaw_areaTilted_eq_jointLaw
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) {θ q b : ℝ} (speed : ℝ≥0) (D : ℕ)
    {Ar : Ω → Measure (ℕ → ℕ)}
    (hAr : ∀ᵐ w ∂μ, IsAreaMeasure (1 - θ) 1 (ξ w) (ζ w) q (Ar w))
    {P : Measure (Ω × (ℕ → ℕ))} [IsProbabilityMeasure P] (hP : IsAreaTiltedLaw 1 μ q Ar P)
    (hgood : ∀ᵐ A ∂μ.map (N6.drivingArray hξ), RawUnitGood (1 - θ) b A) :
    let A := N6.drivingArray hξ ∘ Prod.fst
    let N := P.map A
    letI : IsProbabilityMeasure N := ⟨by
      change P.map A univ = 1
      rw [Measure.map_apply ((N6.measurable_drivingArray hξ).comp measurable_fst) MeasurableSet.univ,
        preimage_univ, measure_univ]⟩
    unitRestartObservationLaw θ speed D N b =
      jointLaw P (fun z t (a : cutoffAddresses D) =>
        cellBinaryReadout (1 - θ) 1 b (ξ z.1) (ζ z.1) (speed * t) a.val) (fun _ => ()) := by
  intro A N
  have hA : Measurable A := (N6.measurable_drivingArray hξ).comp measurable_fst
  have hacc : N ≪ μ.map (N6.drivingArray hξ) := by
    change P.map (N6.drivingArray hξ ∘ Prod.fst) ≪ _
    rw [map_areaTilted_drivingArray_eq_density hξ hAr hP]
    exact withDensity_absolutelyContinuous _ _
  let F (z : N6.DrivingArray) := (movingUnitTreePath (1 - θ) speed D (z, b), ())
  have hF : Measurable F := ((measurable_movingUnitTreePath _ speed D).comp
    (measurable_id.prodMk measurable_const)).prodMk measurable_const
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_jointLaw]
  change N.map F = _
  rw [show N = P.map A from rfl, Measure.map_map hF hA]
  apply Measure.map_congr
  have hGoodP := ae_of_ae_map hA.aemeasurable (hacc.ae_le hgood)
  filter_upwards [hGoodP] with z hG
  apply Prod.ext
  · change movingUnitTreePath (1 - θ) speed D (A z, b) = CadlagPath.ofFun _
    rw [movingUnitTreePath, dite_eq_left hG]
    exact (CadlagPath.ofFun_coe (regularUnitTreePath (1 - θ) speed D ⟨(A z, b), hG⟩)).symm
  · rfl

end GrowthFragmentationMartingales.T68P
