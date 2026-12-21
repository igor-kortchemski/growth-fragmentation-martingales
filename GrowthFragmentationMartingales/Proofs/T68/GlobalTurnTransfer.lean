/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P64.Volume
public import GrowthFragmentationMartingales.Proofs.T68.LayerChoiceReplay
public import GrowthFragmentationMartingales.Proofs.T68.GlobalTurn
public import GrowthFragmentationMartingales.Proofs.T68.DistinguishedTurn
public import GrowthFragmentationMartingales.Proofs.T68.WatchedExactMass

public section

open Filter MeasureTheory Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Topology Classical

namespace GrowthFragmentationMartingales.T68

/-- First completion of the root turn in watched-step time. -/
@[expose] noncomputable def rootTurnTime (m : BMap)
    (pick : List (List m.Dart) → Option (List m.Dart)) : ℕ :=
  if h : ∃ t, watchedRemaining m pick 0 t = 0 then Nat.find h else 0

/-- A localized focused word gives the actual first global turn time. -/
theorem rootTurnTime_eq_of_focused_window {m : BMap} (hm : HasFiniteApproximants m)
    {p : ℕ} (hper : m.perimeter = 2*p)
    (pick : List (List m.Dart) → Option (List m.Dart))
    (hmem : ∀ l c, pick l = some c → c ∈ l)
    {δ : ℝ} (hw : orientedPrefix largestLayerAlgorithm m pick (2*p) ∈ turnWindow δ p) :
    rootTurnTime m pick = prefixTurnTime (orientedPrefix largestLayerAlgorithm m pick (2*p)) := by
  let w := orientedPrefix largestLayerAlgorithm m pick (2*p)
  have he : w = fun i => some (prefixLetter w i.val) := funext (prefixLetter_observed hw)
  have H := global_watched_prefix_eq_of_focused hm hw.1 (prefixPerimeter w) (prefixLetter w)
    hper (prefixPerimeter_zero w) hw.2.2.1 (fun _ hi => prefixPerimeter_succ hw hi) pick hmem he
  have H' : ∀ i : Fin (2*p), orientedObservation layerAlgorithm m pick i.val = w i := by
    intro i
    exact (congrFun H i).trans (congrFun he i).symm
  have hright (a : m.Dart) (ha : a ∈ m.boundary) : boundarySideHeight m a = 0 :=
    (faceHeight_eq_zero _ _).mpr ((boundary_mem (perimeter_pos m) _).mp ha)
  have hb : m.boundary.length = 2*p := (length_boundary _).trans hper
  obtain ⟨hz, hbefore⟩ := global_turn_eq_prefix_first_zero hm pick hmem (k := 0) (r := 0)
    (c := m.boundary) rfl hb hright hw (by simpa only [zero_add] using H')
  simp only [zero_add] at hz hbefore
  have hn : ∃ t, watchedRemaining m pick 0 t = 0 := ⟨_, hz⟩
  rw [rootTurnTime, dite_eq_left hn]
  exact le_antisymm (Nat.find_min' hn hz) (le_of_not_gt fun h => hbefore _ h (Nat.find_spec hn))

/-- The window and the prefix-clock estimate transfer to the true root
turn on maps whose law has the stated perimeter and approximation support. -/
theorem tendsto_rootTurn_of_focused {U : Type*} [MeasurableSpace U] (ν : ℕ → Measure U)
    (m : U → BMap) (pick : (u : U) → List (List (m u).Dart) → Option (List (m u).Dart))
    (hmem : ∀ u l c, pick u l = some c → c ∈ l)
    (hmap : ∀ p > 0, ∀ᵐ u ∂ν p, HasFiniteApproximants (m u) ∧ (m u).perimeter = 2*p)
    (δ : ℕ → ℝ)
    (hw : Tendsto (fun p => ν p {u |
      orientedPrefix largestLayerAlgorithm (m u) (pick u) (2*p) ∉ turnWindow (δ p) p}) atTop (𝓝 0))
    {ε : ℝ≥0∞} {speed : ℝ}
    (ht : Tendsto (fun p => ν p {u | ε ≤ edist
      ((prefixTurnTime (orientedPrefix largestLayerAlgorithm (m u) (pick u) (2*p)) : ℝ) / p)
        speed}) atTop (𝓝 0)) :
    Tendsto (fun p => ν p {u | ε ≤ edist ((rootTurnTime (m u) (pick u) : ℝ) / p) speed})
      atTop (𝓝 0) := by
  have H := hw.add ht
  rw [add_zero] at H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with p hp
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hmap p hp] with u hu hbad
  by_cases hw' : orientedPrefix largestLayerAlgorithm (m u) (pick u) (2*p) ∈ turnWindow (δ p) p
  · right
    have H := rootTurnTime_eq_of_focused_window hu.1 hu.2 (pick u) (hmem u) hw'
    change ε ≤ edist ((rootTurnTime (m u) (pick u) : ℝ) / p) speed at hbad
    rwa [H] at hbad
  · exact Or.inl hw'

/-- The distinguished actual global root turn takes
`2p / aq` steps to first order under both marked laws. -/
theorem tendsto_global_rootTurn {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    (ν : ℕ → Measure BMap) (hν : ∀ p > 0, IsInfiniteBoltzmann q p (ν p))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun p => ν p {u | ε ≤ edist
      ((rootTurnTime u (EdgePeelingAlgorithm.pickInfinite u.toRootedMap) : ℝ) / p)
        (2 / aq q γ)}) atTop (𝓝 0) ∧
    Tendsto (fun p => pointedBoltzmannLaw q p {u | ε ≤ edist
      ((rootTurnTime u.map (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt) : ℝ) / p)
        (2 / aq q γ)}) atTop (𝓝 0) := by
  obtain ⟨δ, _, hInf, hPt, hwInf, hwPt⟩ :=
    tendsto_distinguished_prefix_turn_and_window hq hθ ν hν hε
  constructor
  · apply tendsto_rootTurn_of_focused ν id (fun u => EdgePeelingAlgorithm.pickInfinite u.toRootedMap)
      (fun _ _ _ => List.mem_of_find?_eq_some) _ δ hwInf hInf
    intro p hp
    obtain ⟨v, hfin, hper, _, _⟩ := exists_realized_word hp 0 (fun _ => p)
      (fun _ => .discovery 0) rfl (fun _ _ => by omega) (by simp)
    let : Finite v.Dart := hfin
    filter_upwards [ae_hasFiniteApproximants (hν p hp),
      ae_infiniteBoltzmann_perimeter hq hper (hν p hp)] with u h₁ h₂
    exact ⟨h₁, h₂⟩
  · apply tendsto_rootTurn_of_focused (pointedBoltzmannLaw q) PMap.map
      (fun u => EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt)
      (fun _ _ _ => List.mem_of_find?_eq_some) _ δ hwPt hPt
    intro p _
    filter_upwards [ae_pointedBoltzmann_finiteDart q p, ae_pointedBoltzmann_perimeter q p] with u hu hp
    let : Finite u.map.Dart := hu
    exact ⟨finite_hasFiniteApproximants u.map, hp⟩

/-- The locally largest actual global root turn takes `2p / aq`
watched steps to first order under the ordinary Boltzmann law. -/
theorem tendsto_ordinary_global_rootTurn {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (hθ : 1 < θ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun p => boltzmannLaw q p {u | ε ≤ edist
      ((rootTurnTime u EdgePeelingAlgorithm.pickLargest : ℝ) / p) (2 / aq q γ)})
      atTop (𝓝 0) := by
  obtain ⟨δ, _, ht, hw⟩ := tendsto_ordinary_prefix_turn_and_window hq hθ hε
  apply tendsto_rootTurn_of_focused (boltzmannLaw q) id
    (fun _ => EdgePeelingAlgorithm.pickLargest)
    (fun _ _ _ => List.mem_of_find?_eq_some) _ δ hw ht
  intro p _
  filter_upwards [P64.ae_finiteDart_perimeter_boltzmannLaw q p] with u hu
  let : Finite u.Dart := hu.1
  exact ⟨finite_hasFiniteApproximants u, hu.2⟩

end GrowthFragmentationMartingales.T68
