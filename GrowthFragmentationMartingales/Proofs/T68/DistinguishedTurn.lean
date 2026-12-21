/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.FocusedTurnTransfer
public import GrowthFragmentationMartingales.Proofs.T68.OrdinaryEndpoint

public section

open Filter MeasureTheory ProbabilityTheory Set PlanarMapsGrowthFragmentations
open GrowthFragmentationMartingales.P63
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68

private noncomputable def fairStepMeasure (q : ℕ → NNReal) (γ : ℝ) : Measure (ℤ × Bool) :=
  Measure.sum fun z : ℤ × Bool => ENNReal.ofReal (stepLaw q γ z.1 / 2) • Measure.dirac z

private theorem fairStepMeasure_apply (q : ℕ → NNReal) (γ : ℝ) (z : ℤ × Bool) :
    fairStepMeasure q γ {z} = ENNReal.ofReal (stepLaw q γ z.1 / 2) := by
  rw [fairStepMeasure, Measure.sum_apply _ (measurableSet_singleton _)]
  rw [tsum_eq_single z]
  · simp
  · intro y hy
    simp [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton z), hy]

private theorem fairStepMeasure_prob {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (hθ : 1 < θ) :
    IsProbabilityMeasure (fairStepMeasure q γ) := by
  have H := stepLaw_normalized_centered hq hθ
  constructor
  rw [fairStepMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [ENNReal.tsum_prod']
  calc
    _ = ∑' k : ℤ, ENNReal.ofReal (stepLaw q γ k) := by
      apply tsum_congr
      intro k
      simp only [tsum_fintype, Fintype.sum_bool]
      rw [← ENNReal.ofReal_add (by linarith [H.1 k]) (by linarith [H.1 k]), add_halves]
    _ = 1 := by rw [← ENNReal.ofReal_tsum_of_nonneg H.1 H.2.1.summable, H.2.1.tsum_eq, ENNReal.ofReal_one]

private theorem exists_fairReference_window {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (hθ : 1 < θ) :
    let η := fairStepMeasure q γ
    let μ : Measure (ℕ → ℤ × Bool) := Measure.infinitePi (fun _ : ℕ => η)
    let Z (i : ℕ) (x : ℕ → ℤ × Bool) := x i
    (∀ i, Measurable (Z i)) ∧ iIndepFun Z μ ∧ (∀ i, IdentDistrib (Z i) (Z 0) μ μ) ∧
    (∀ (k : ℤ) (b : Bool), (μ.map (Z 0)).real {(k, b)} = stepLaw q γ k / 2) ∧
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      Tendsto (fun p => μ (referenceTurnPrefix Z p ⁻¹' (turnWindow (δ p) p)ᶜ)) atTop (𝓝 0) ∧
      ∀ p : ℕ, ∀ w : TurnPrefix p, w ∈ turnWindow (δ p) p →
        μ (referenceTurnPrefix Z p ⁻¹' {w}) =
          ∏ i : Fin (2*p), ENNReal.ofReal ((prefixLetter w i.val).rate q γ) := by
  classical
  dsimp only
  let η := fairStepMeasure q γ
  let : IsProbabilityMeasure η := fairStepMeasure_prob hq hθ
  let μ : Measure (ℕ → ℤ × Bool) := Measure.infinitePi (fun _ : ℕ => η)
  let Z (i : ℕ) (x : ℕ → ℤ × Bool) := x i
  have hm (i : ℕ) : Measurable (Z i) := measurable_pi_apply i
  have hi : iIndepFun Z μ := iIndepFun_infinitePi (fun _ : ℕ => measurable_id)
  have he (i : ℕ) : μ.map (Z i) = η := Measure.infinitePi_map_eval _ i
  have hid (i : ℕ) : IdentDistrib (Z i) (Z 0) μ μ :=
    ⟨(hm i).aemeasurable, (hm 0).aemeasurable, (he i).trans (he 0).symm⟩
  have hnon := (stepLaw_normalized_centered hq hθ).1
  have ha (i : ℕ) (k : ℤ) (b : Bool) :
      μ (Z i ⁻¹' {(k, b)}) = ENNReal.ofReal (stepLaw q γ k / 2) := by
    rw [← Measure.map_apply (hm i) (measurableSet_singleton _), he i, fairStepMeasure_apply]
  have hLaw (k : ℤ) (b : Bool) : (μ.map (Z 0)).real {(k, b)} = stepLaw q γ k / 2 := by
    rw [measureReal_def, he, fairStepMeasure_apply, ENNReal.toReal_ofReal (by linarith [hnon k])]
  obtain ⟨hint, hcenter⟩ := reference_increment_moments hq hθ (hm 0) hLaw
  let bad (p : ℕ) (d : ℝ) := μ (referenceTurnPrefix Z p ⁻¹' (turnWindow d p)ᶜ)
  obtain ⟨δ, hδ, hw⟩ := exists_shrinking_window bad (by
    intro p a b hab
    apply measure_mono
    intro x hx hh
    exact hx ⟨hh.1, hh.2.1, hh.2.2.1, fun i hi => (hh.2.2.2 i hi).trans hab⟩)
    (fun _ _ => prob_le_one)
    (fun _ hd => tendsto_reference_window Z hint (fun _ _ h => hi.indepFun h) hid hcenter hm hd)
  have hmass (p : ℕ) (w : TurnPrefix p) (h : w ∈ turnWindow (δ p) p) :
      μ (referenceTurnPrefix Z p ⁻¹' {w}) =
        ∏ i : Fin (2*p), ENNReal.ofReal ((prefixLetter w i.val).rate q γ) := by
    rw [← reference_prefix_mass Z hm hi hnon ha (fun i : Fin (2*p) => prefixLetter w i.val)]
    congr 1
    ext x
    change (referenceTurnPrefix Z p x = w) ↔ _
    simp only [funext_iff, referenceTurnPrefix]
    exact forall_congr' fun i => by rw [prefixLetter_observed h i, Option.some.injEq]
  exact ⟨hm, hi, hid, hLaw, δ, hδ, hw, hmass⟩

/-- The categorical one-turn clock under the distinguished infinite and
pointed peeling laws, using clockwise peeling focused on the largest hole.
The localization uses genuine watched words and their terminal-mark
cylinders under the two map laws. -/
theorem tendsto_distinguished_prefix_turn_and_window {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    (ν : ℕ → Measure BMap) (hν : ∀ p > 0, IsInfiniteBoltzmann q p (ν p))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    let A := largestLayerAlgorithm
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      Tendsto (fun p => ν p {u | ε ≤ edist
      ((prefixTurnTime (orientedPrefix A u (EdgePeelingAlgorithm.pickInfinite u.toRootedMap) (2*p)) : ℝ) / p)
      (2 / aq q γ)}) atTop (𝓝 0) ∧
    Tendsto (fun p => pointedBoltzmannLaw q p {u | ε ≤ edist
      ((prefixTurnTime (orientedPrefix A u.map (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt)
        (2*p)) : ℝ) / p) (2 / aq q γ)}) atTop (𝓝 0) ∧
      Tendsto (fun p => ν p
        ((fun u => orientedPrefix A u (EdgePeelingAlgorithm.pickInfinite u.toRootedMap) (2*p)) ⁻¹'
          (turnWindow (δ p) p)ᶜ)) atTop (𝓝 0) ∧
      Tendsto (fun p => pointedBoltzmannLaw q p
        ((fun u => orientedPrefix A u.map (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt)
          (2*p)) ⁻¹' (turnWindow (δ p) p)ᶜ)) atTop (𝓝 0) := by
  classical
  dsimp only
  let η := fairStepMeasure q γ
  let : IsProbabilityMeasure η := fairStepMeasure_prob hq hθ
  let Z (i : ℕ) (x : ℕ → ℤ × Bool) := x i
  obtain ⟨hm, hi, hid, hLaw, δ, hδ, hw, hmass⟩ := exists_fairReference_window hq hθ
  let νInf (p : ℕ) := ν (max p 1)
  let νpt (p : ℕ) := pointedBoltzmannLaw q (max p 1)
  let : ∀ p, IsProbabilityMeasure (νInf p) := fun p => (hν _ (by omega)).1
  let : ∀ p, IsProbabilityMeasure (νpt p) :=
    fun p => N12.pointedBoltzmannLaw_prob q (by omega)
      (partWpt_pos hq (by omega)) (partWpt_ne_top hq (by omega) |>.lt_top)
  let A := largestLayerAlgorithm
  let watchInf (p : ℕ) (u : BMap) :=
    orientedPrefix A u (EdgePeelingAlgorithm.pickInfinite u.toRootedMap) (2*p)
  let watchpt (p : ℕ) (u : PMap) :=
    orientedPrefix A u.map (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt) (2*p)
  have hmass' (p : ℕ) (w : TurnPrefix p) (h : w ∈ turnWindow (δ p) p) :=
    watched_prefix_core_mass hq hθ h.1 (2*p) (prefixPerimeter w) (prefixLetter w)
      (prefixPerimeter_zero w) h.2.2.1 (fun _ hi => prefixPerimeter_succ h hi)
  have replace (p : ℕ) (w : TurnPrefix p) (h : w ∈ turnWindow (δ p) p) :
      (fun i : Fin (2*p) => some (prefixLetter w i.val)) = w :=
    funext fun i => (prefixLetter_observed h i).symm
  have Hinf := tendsto_watchedTurn_of_atom_cores hq hθ Z hm (fun _ _ h => hi.indepFun h) hid hLaw
      νInf watchInf δ hδ hw hUp (fun _ h => tendsto_hUp_endpoint_ratio h) (by
      intro p w h
      have hh : max p 1 = p := by have := h.1; omega
      obtain ⟨S, hS, hsub, hmassS⟩ := (hmass' p w h).1 (ν p) (hν p h.1)
      refine ⟨S, by simpa only [νInf, hh] using hS, ?_, ?_⟩
      · intro u hu
        have hobs := hsub hu
        change orientedPrefix A u (EdgePeelingAlgorithm.pickInfinite u.toRootedMap) (2*p) = _ at hobs
        rw [replace p w h] at hobs
        exact hobs
      · rw [show νInf p = ν p from congrArg ν hh, hmassS, hmass p w h, mul_comm]) hε
  have Hpt := tendsto_watchedTurn_of_atom_cores hq hθ Z hm (fun _ _ h => hi.indepFun h) hid hLaw
      νpt watchpt δ hδ hw hDown (fun _ h => tendsto_hDown_endpoint_ratio h) (by
      intro p w h
      have hh : max p 1 = p := by have := h.1; omega
      refine ⟨watchpt p ⁻¹' {w}, (by trivial : MeasurableSet _).nullMeasurableSet, subset_rfl, ?_⟩
      rw [show νpt p = pointedBoltzmannLaw q p from congrArg (pointedBoltzmannLaw q) hh,
        hmass p w h, mul_comm]
      have H := (hmass' p w h).2
      have hset : watchpt p ⁻¹' {w} = {u | watchpt p u = w} := rfl
      rw [hset]
      simpa only [watchpt, replace p w h] using H) hε
  have hh : ∀ᶠ p : ℕ in atTop, max p 1 = p :=
    (eventually_gt_atTop (0 : ℕ)).mono (fun p hp => by omega)
  refine ⟨δ, hδ, Hinf.1.congr' ?_, Hpt.1.congr' ?_, Hinf.2.congr' ?_, Hpt.2.congr' ?_⟩
  all_goals
    filter_upwards [hh] with p hp
    simp only [νInf, νpt, watchInf, watchpt, hp, A]

/-- The categorical turn clock estimate under the two focused marked laws. -/
theorem tendsto_distinguished_prefix_turn {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    (ν : ℕ → Measure BMap) (hν : ∀ p > 0, IsInfiniteBoltzmann q p (ν p))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    let A := largestLayerAlgorithm
    Tendsto (fun p => ν p {u | ε ≤ edist
      ((prefixTurnTime (orientedPrefix A u (EdgePeelingAlgorithm.pickInfinite u.toRootedMap) (2*p)) : ℝ) / p)
      (2 / aq q γ)}) atTop (𝓝 0) ∧
    Tendsto (fun p => pointedBoltzmannLaw q p {u | ε ≤ edist
      ((prefixTurnTime (orientedPrefix A u.map (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt)
        (2*p)) : ℝ) / p) (2 / aq q γ)}) atTop (𝓝 0) := by
  obtain ⟨_, _, hi, hp, _, _⟩ := tendsto_distinguished_prefix_turn_and_window hq hθ ν hν hε
  exact ⟨hi, hp⟩

/-- The locally largest ordinary prefix has the same clock limit and
stays in a shrinking perimeter window. -/
theorem tendsto_ordinary_prefix_turn_and_window {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    let watch (p : ℕ) (u : BMap) :=
      orientedPrefix largestLayerAlgorithm u EdgePeelingAlgorithm.pickLargest (2*p)
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      Tendsto (fun p => boltzmannLaw q p {u | ε ≤ edist
        ((prefixTurnTime (watch p u) : ℝ) / p) (2 / aq q γ)}) atTop (𝓝 0) ∧
      Tendsto (fun p => boltzmannLaw q p (watch p ⁻¹' (turnWindow (δ p) p)ᶜ))
        atTop (𝓝 0) := by
  classical
  dsimp only
  let η := fairStepMeasure q γ
  let : IsProbabilityMeasure η := fairStepMeasure_prob hq hθ
  let Z (i : ℕ) (x : ℕ → ℤ × Bool) := x i
  obtain ⟨hm, hi, hid, hLaw, δ, hδ, hw, hmass⟩ := exists_fairReference_window hq hθ
  let ν (p : ℕ) := boltzmannLaw q (max p 1)
  let : ∀ p, IsProbabilityMeasure (ν p) := fun p =>
    N12.boltzmannLaw_prob q (by omega) (partWfull_pos hq (by omega))
      (partWfull_ne_top hq (by omega) |>.lt_top)
  let watch (p : ℕ) (u : BMap) :=
    orientedPrefix largestLayerAlgorithm u EdgePeelingAlgorithm.pickLargest (2*p)
  have H := tendsto_watchedTurn_of_atom_cores hq hθ Z hm (fun _ _ h => hi.indepFun h) hid hLaw
      ν watch δ hδ hw (ordinaryWeight q γ)
      (fun _ h => tendsto_partWfull_endpoint_ratio hq h) (by
      intro p w h
      have hh : max p 1 = p := by have := h.1; omega
      let S := geometricWordEvent largestLayerAlgorithm p (2*p) (prefixPerimeter w) (prefixLetter w)
      have hinc := fun i hi => prefixPerimeter_succ h (i := i) hi
      obtain ⟨m, hm, hp, hletters, _⟩ := exists_realized_word h.1 (2*p) (prefixPerimeter w)
        (prefixLetter w) (prefixPerimeter_zero w) h.2.2.1 hinc
      let : Finite m.Dart := hm
      have hS : MeasurableSet S := by
        change MeasurableSet (geometricWordEvent largestLayerAlgorithm p (2*p)
          (prefixPerimeter w) (prefixLetter w))
        rw [geometricWordEvent_eq_cylinder largestLayerAlgorithm _ _ hp hletters]
        obtain ⟨r, hr⟩ := exploreEvent_ball_invariant largestLayerAlgorithm m (2*p)
        exact measurableSet_of_ball_invariant r hr
      refine ⟨S, hS.nullMeasurableSet, ?_, ?_⟩
      · intro u hu
        change watch p u = w
        exact (geometricWordEvent_watched_largest h.1 _ _ (prefixPerimeter_zero w)
          h.2.2.1 hinc hu).trans (funext fun i => (prefixLetter_observed h i).symm)
      · rw [show ν p = boltzmannLaw q p from congrArg (boltzmannLaw q) hh, hmass p w h, mul_comm]
        exact (measure_geometricWordEvent hq hθ h.1 _ _ _ (prefixPerimeter_zero w) h.2.2.1 hinc).ge) hε
  have hh : ∀ᶠ p : ℕ in atTop, max p 1 = p :=
    (eventually_gt_atTop (0 : ℕ)).mono (fun p hp => by omega)
  refine ⟨δ, hδ, H.1.congr' ?_, H.2.congr' ?_⟩
  all_goals
    filter_upwards [hh] with p hp
    simp only [ν, watch, hp]

end GrowthFragmentationMartingales.T68
