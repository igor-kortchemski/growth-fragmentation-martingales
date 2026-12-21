/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.PathTransfer
public import GrowthFragmentationMartingales.Proofs.T68.ReferenceLaw

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68

instance : MeasurableSpace (Option OrientedStep) := ⊤
instance : MeasurableSingletonClass (Option OrientedStep) := ⟨fun _ => trivial⟩

/-- A complete clock for the initial turn uses at most twice the starting
half-perimeter many oriented observations. -/
abbrev TurnPrefix (p : ℕ) := Fin (2 * p) → Option OrientedStep

@[expose] def referenceTurnPrefix {Ω : Type*} (Z : ℕ → Ω → ℤ × Bool) (p : ℕ) (w : Ω) :
    TurnPrefix p :=
  fun i => some (OrientedStep.ofReference (Z i w))

@[expose] def OrientedStep.consumption (s : OrientedStep) : ℝ :=
  match s with
  | .discovery _ => 1
  | .gluing j b => orientedConsumption (Int.negSucc j) b

theorem OrientedStep.one_le_consumption (s : OrientedStep) : 1 ≤ s.consumption := by
  cases s with
  | discovery => exact le_rfl
  | gluing j b => exact one_le_orientedConsumption _ _

theorem ofReference_increment (z : ℤ × Bool) :
    (OrientedStep.ofReference z).increment = z.1 := by
  obtain ⟨k, b⟩ := z
  cases k with
  | ofNat k => simp [OrientedStep.ofReference, OrientedStep.increment]
  | negSucc k =>
    have h : (-1 - Int.negSucc k).toNat = k := by omega
    simp [OrientedStep.ofReference, OrientedStep.increment, h]

private theorem ofReference_consumption (z : ℤ × Bool) :
    (OrientedStep.ofReference z).consumption = orientedConsumption z.1 z.2 := by
  obtain ⟨k, b⟩ := z
  cases k with
  | ofNat k => simp [OrientedStep.ofReference, OrientedStep.consumption, orientedConsumption]
  | negSucc k =>
    have h : (-1 - Int.negSucc k).toNat = k := by omega
    simp [OrientedStep.ofReference, OrientedStep.consumption, h]

@[expose] def prefixLetter {p : ℕ} (word : TurnPrefix p) (j : ℕ) : OrientedStep :=
  if h : j < 2 * p then (word ⟨j, h⟩).getD (.discovery 0) else .discovery 0

/-- Extend a stopped prefix with zero increments. This extension has no effect
on the clock once the turn has ended. -/
@[expose] noncomputable def prefixTurnTime {p : ℕ} (word : TurnPrefix p) : ℕ :=
  turnTime p (partialSum fun i => ((prefixLetter word i).increment : ℝ))
    (fun i => (prefixLetter word i).consumption) (fun _ => OrientedStep.one_le_consumption _)

theorem reference_prefixLetter {Ω : Type*} (Z : ℕ → Ω → ℤ × Bool) (p : ℕ) (w : Ω)
    (j : ℕ) (hj : j < 2 * p) :
    prefixLetter (referenceTurnPrefix Z p w) j = OrientedStep.ofReference (Z j w) := by
  simp [prefixLetter, hj, referenceTurnPrefix]

/-- The categorical prefix retains every quantity used by the reference
one-turn clock, even though it forgets the irrelevant bits at discoveries. -/
theorem prefixTurnTime_reference {Ω : Type*} (Z : ℕ → Ω → ℤ × Bool) (p : ℕ) (w : Ω) :
    prefixTurnTime (referenceTurnPrefix Z p w) =
      turnTime p (partialSum fun i => ((Z i w).1 : ℝ))
        (fun i => orientedConsumption (Z i w).1 (Z i w).2) (fun _ => one_le_orientedConsumption _ _) := by
  let A (i : ℕ) := prefixLetter (referenceTurnPrefix Z p w) i
  let s := partialSum fun i => ((A i).increment : ℝ)
  let c (i : ℕ) := (A i).consumption
  let s' := partialSum fun i => ((Z i w).1 : ℝ)
  let c' (i : ℕ) := orientedConsumption (Z i w).1 (Z i w).2
  have hs (j : ℕ) (hj : j ≤ 2 * p) : s j = s' j :=
    Finset.sum_congr rfl fun i hi => by
      change ((A i).increment : ℝ) = _
      rw [show A i = OrientedStep.ofReference (Z i w) from
        reference_prefixLetter Z p w i ((Finset.mem_range.mp hi).trans_le hj),
        ofReference_increment]
  have hc (j : ℕ) (hj : j < 2 * p) : c j = c' j := by
    change (A j).consumption = _
    rw [show A j = OrientedStep.ofReference (Z j w) from reference_prefixLetter Z p w j hj,
      ofReference_consumption]
  have he (j : ℕ) (hj : j ≤ 2 * p) :
      turnRemainder p s c j = turnRemainder p s' c' j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [turnRemainder, turnRemainder, hs _ hj, ih (Nat.le_of_succ_le hj), hc _ hj]
  let hC : ∀ i, 1 ≤ c i := fun _ => OrientedStep.one_le_consumption _
  let hC' : ∀ i, 1 ≤ c' i := fun _ => one_le_orientedConsumption _ _
  let t := turnTime p s c hC
  let t' := turnTime p s' c' hC'
  have ht : t ≤ 2 * p := turnTime_le _ _ _ _
  have ht' : t' ≤ 2 * p := turnTime_le _ _ _ _
  have hz : turnRemainder p s c t = 0 := turnTime_spec _ _ _ _
  have hz' : turnRemainder p s' c' t' = 0 := turnTime_spec _ _ _ _
  change t = t'
  exact le_antisymm (turnTime_le_of_remainder_eq_zero _ _ _ _ ((he _ ht').trans hz'))
    (turnTime_le_of_remainder_eq_zero _ _ _ _ ((he _ ht).symm.trans hz))

/-- The reference clock and localized singleton comparison imply convergence
of the clock under the projected law. In a map application the remaining
hypotheses are the reference-window probability and the map singleton bounds. -/
theorem tendsto_prefixTurn_of_localized_atoms {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : ℕ → Ω → ℤ × Bool) (hm : ∀ i, Measurable (Z i))
    (hind : Pairwise fun i j => IndepFun (Z i) (Z j) μ)
    (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hLaw : ∀ k b, (μ.map (Z 0)).real {(k, b)} = stepLaw q γ k / 2)
    (ν : ∀ p : ℕ, Measure (TurnPrefix p)) [∀ p, IsProbabilityMeasure (ν p)]
    (win : ∀ p, Set (TurnPrefix p))
    (hw : Tendsto (fun p => μ ((referenceTurnPrefix Z p) ⁻¹' (win p)ᶜ)) atTop (𝓝 0))
    (lower : ℕ → ℝ≥0∞) (hlower : Tendsto lower atTop (𝓝 1))
    (hatom : ∀ p w, w ∈ win p → lower p * μ ((referenceTurnPrefix Z p) ⁻¹' {w}) ≤ ν p {w})
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun p => ν p {w | ε ≤ edist ((prefixTurnTime w : ℝ) / p) (2 / aq q γ)})
      atTop (𝓝 0) := by
  have hp (p : ℕ) : Measurable (referenceTurnPrefix Z p) :=
    measurable_pi_iff.mpr fun i => (measurable_of_countable (fun z =>
      some (OrientedStep.ofReference z))).comp (hm i)
  let ρ (p : ℕ) := μ.map (referenceTurnPrefix Z p)
  let : ∀ p, IsProbabilityMeasure (ρ p) :=
    fun p => (Measure.isProbabilityMeasure_map_iff (hp p).aemeasurable).2 inferInstance
  have hmap (p : ℕ) (s : Set (TurnPrefix p)) :
      ρ p s = μ (referenceTurnPrefix Z p ⁻¹' s) :=
    Measure.map_apply (hp p) s.to_countable.measurableSet
  let bad (p : ℕ) := {w : TurnPrefix p | ε ≤ edist ((prefixTurnTime w : ℝ) / p) (2 / aq q γ)}
  have hb : Tendsto (fun p => ρ p (bad p)) atTop (𝓝 0) := by
    simp only [hmap, bad, preimage_ofPred_eq, prefixTurnTime_reference]
    exact tendstoInMeasure_referenceTurn_of_weightClass hq hθ Z hm hind hid hLaw ε hε
  let : ∀ p : ℕ, Countable (TurnPrefix p) := fun _ => inferInstance
  let : ∀ p : ℕ, MeasurableSpace (TurnPrefix p) := fun _ => inferInstance
  let : ∀ p : ℕ, MeasurableSingletonClass (TurnPrefix p) := fun _ => inferInstance
  exact tendsto_bad_of_prefix_singletons ρ ν win bad (by simpa only [hmap] using hw) hb
    lower hlower (by simpa only [hmap] using hatom)

/-- Combine the reference clock with the endpoint-ratio localization. The
singleton hypothesis has the form shared by the ordinary, infinite-mark
and pointed path laws, with their corresponding perimeter weight. -/
theorem tendsto_prefixTurn_of_endpoint_atoms {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : ℕ → Ω → ℤ × Bool) (hm : ∀ i, Measurable (Z i))
    (hind : Pairwise fun i j => IndepFun (Z i) (Z j) μ)
    (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hLaw : ∀ k b, (μ.map (Z 0)).real {(k, b)} = stepLaw q γ k / 2)
    (ν : ∀ p : ℕ, Measure (TurnPrefix p)) [∀ p, IsProbabilityMeasure (ν p)]
    (win : ∀ p, Set (TurnPrefix p)) (endpoint : ∀ p, TurnPrefix p → ℕ)
    (hw : Tendsto (fun p => μ ((referenceTurnPrefix Z p) ⁻¹' (win p)ᶜ)) atTop (𝓝 0))
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hend : ∀ p w, w ∈ win p → |(endpoint p w : ℝ) / p - 1| ≤ δ p)
    (W : ℕ → ℝ)
    (hW : ∀ k : ℕ → ℕ, Tendsto (fun p : ℕ => (k p : ℝ) / p) atTop (𝓝 1) →
      Tendsto (fun p : ℕ => W (k p) / W p) atTop (𝓝 1))
    (hatom : ∀ p w, w ∈ win p →
      ENNReal.ofReal (W (endpoint p w) / W p) * μ ((referenceTurnPrefix Z p) ⁻¹' {w}) ≤ ν p {w})
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun p => ν p {w | ε ≤ edist ((prefixTurnTime w : ℝ) / p) (2 / aq q γ)})
      atTop (𝓝 0) := by
  obtain ⟨lower, hlower, hl⟩ := exists_lower_endpoint_ratio W hW δ hδ
  apply tendsto_prefixTurn_of_localized_atoms hq hθ Z hm hind hid hLaw ν win hw lower hlower _ hε
  intro p w hw'
  exact (by gcongr; exact hl p (endpoint p w) (hend p w hw') :
    lower p * μ ((referenceTurnPrefix Z p) ⁻¹' {w}) ≤
      ENNReal.ofReal (W (endpoint p w) / W p) * μ ((referenceTurnPrefix Z p) ⁻¹' {w})).trans
      (hatom p w hw')

end GrowthFragmentationMartingales.T68
