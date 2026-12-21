/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.GlobalTurnTransfer
public import GrowthFragmentationMartingales.Proofs.T68.RestartLaw
public import GrowthFragmentationMartingales.Proofs.T68.CutTurn

public section

open Filter MeasureTheory Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Topology Classical

namespace GrowthFragmentationMartingales.T68

/-- A measurable test on a fresh ordinary filling certifies both the
localized word and its root-turn estimate. The tests have vanishing
failure probability as the filling perimeter grows. -/
theorem exists_ordinary_localized_turn_test {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (hθ : 1 < θ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (B : ℕ → Set BMap) (δ : ℕ → ℝ), (∀ p, MeasurableSet (B p)) ∧
      Tendsto (fun p => boltzmannLaw q p (B p)ᶜ) atTop (𝓝 0) ∧
      Tendsto δ atTop (𝓝 0) ∧
      ∀ p u, u ∈ B p → HasFiniteApproximants u →
        orientedPrefix largestLayerAlgorithm u EdgePeelingAlgorithm.pickLargest (2*p) ∈ turnWindow (δ p) p ∧
        edist ((rootTurnTime u EdgePeelingAlgorithm.pickLargest : ℝ) / p) (2 / aq q γ) < ε := by
  obtain ⟨δ, hδ, ht, hw⟩ := tendsto_ordinary_prefix_turn_and_window hq hθ hε
  let G (p : ℕ) := {w : TurnPrefix p | w ∈ turnWindow (δ p) p ∧
    edist ((prefixTurnTime w : ℝ) / p) (2 / aq q γ) < ε}
  let E (p : ℕ) (w : G p) := geometricWordEvent largestLayerAlgorithm p (2*p)
    (prefixPerimeter w.val) (prefixLetter w.val)
  let B (p : ℕ) := ⋃ w : G p, E p w
  have hm (p : ℕ) (w : G p) : MeasurableSet (E p w) := by
    have H := w.property.1
    obtain ⟨m, hm, hp, hletters, _⟩ := exists_realized_word H.1 (2*p) (prefixPerimeter w.val)
      (prefixLetter w.val) (prefixPerimeter_zero _) H.2.2.1 (fun _ hi => prefixPerimeter_succ H hi)
    let : Finite m.Dart := hm
    change MeasurableSet (geometricWordEvent largestLayerAlgorithm p (2*p) _ _)
    rw [geometricWordEvent_eq_cylinder largestLayerAlgorithm _ _ hp hletters]
    obtain ⟨r, hr⟩ := exploreEvent_ball_invariant largestLayerAlgorithm m (2*p)
    exact measurableSet_of_ball_invariant r hr
  refine ⟨B, δ, fun p => MeasurableSet.iUnion (hm p), ?_, hδ, ?_⟩
  · have H := ht.add hw
    rw [add_zero] at H
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ => bot_le) ?_
    intro p
    refine (measure_mono_ae ?_).trans (measure_union_le _ _)
    filter_upwards [P64.ae_finiteDart_perimeter_boltzmannLaw q p] with u hu hb
    let pick := @EdgePeelingAlgorithm.pickLargest u.Dart
    let w := orientedPrefix largestLayerAlgorithm u pick (2*p)
    by_contra hn
    have hwin : w ∈ turnWindow (δ p) p := by
      by_contra h
      exact hn (Or.inr h)
    have htime : edist ((prefixTurnTime w : ℝ) / p) (2 / aq q γ) < ε :=
      lt_of_not_ge (fun h => hn (Or.inl h))
    let : Finite u.Dart := hu.1
    have hgeo := (geometricWordEvent_of_watched (finite_hasFiniteApproximants u) hwin.1
      (prefixPerimeter w) (prefixLetter w) hu.2 (prefixPerimeter_zero w) hwin.2.2.1
      (fun _ hi => prefixPerimeter_succ hwin hi) pick (fun _ _ => List.mem_of_find?_eq_some)
      (funext (prefixLetter_observed hwin))).1
    exact hb (mem_iUnion.mpr ⟨⟨w, hwin, htime⟩, hgeo⟩)
  · intro p u hu hf
    obtain ⟨w, hgeo⟩ := mem_iUnion.mp hu
    have hwin := w.property.1
    have hobs : orientedPrefix largestLayerAlgorithm u EdgePeelingAlgorithm.pickLargest (2*p) =
        w.val :=
      (geometricWordEvent_watched_largest hwin.1 _ _ (prefixPerimeter_zero _) hwin.2.2.1
        (fun _ hi => prefixPerimeter_succ hwin hi) hgeo).trans
        (funext fun i => (prefixLetter_observed hwin i).symm)
    have ht := rootTurnTime_eq_of_focused_window hf hgeo.1 EdgePeelingAlgorithm.pickLargest
      (fun _ _ => List.mem_of_find?_eq_some) (by rwa [hobs])
    refine ⟨by rwa [hobs], ?_⟩
    rw [ht, hobs]
    exact w.property.2

/-- A measurable test on a fresh ordinary filling certifies its root-turn estimate. -/
theorem exists_ordinary_turn_test {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (hθ : 1 < θ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B : ℕ → Set BMap, (∀ p, MeasurableSet (B p)) ∧
      Tendsto (fun p => boltzmannLaw q p (B p)ᶜ) atTop (𝓝 0) ∧
      ∀ p u, u ∈ B p → HasFiniteApproximants u →
        edist ((rootTurnTime u EdgePeelingAlgorithm.pickLargest : ℝ) / p) (2 / aq q γ) < ε := by
  obtain ⟨B, _, hm, hlim, _, htest⟩ := exists_ordinary_localized_turn_test hq hθ hε
  exact ⟨B, hm, hlim, fun p u h hu => (htest p u h hu).2⟩

/-- For any fixed history, the joint mass of that history and failure of
the ordinary restart test is bounded by the history mass times a uniformly
small factor once the selected filling has sufficiently large perimeter. -/
theorem exists_uniform_ordinary_restart_turn_test {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (hθ : 1 < θ) {ε ρ : ℝ≥0∞} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ (B : ℕ → Set BMap) (K : ℕ),
      (∀ p u, u ∈ B p → HasFiniteApproximants u →
        edist ((rootTurnTime u EdgePeelingAlgorithm.pickLargest : ℝ) / p) (2 / aq q γ) < ε) ∧
      ∀ (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart] {ℓ : ℕ}
        (hp : m.perimeter = 2*ℓ) (n : ℕ) (j : Fin (A.explore m n).holes.length),
        let k := (A.explore m n).holes[j].length / 2
        K ≤ k →
        boltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u n) ∧
          ∀ c, (A.explore u n).holes[j.val]? = some c →
            ∃ v ∈ (B k)ᶜ, IsFilling c v.toRootedMap} ≤
          boltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u n)} * ρ := by
  obtain ⟨B, hm, hb, hturn⟩ := exists_ordinary_turn_test hq hθ hε
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hb.eventually_lt_const hρ)
  refine ⟨B, K, hturn, ?_⟩
  intro A m _ ℓ hp n j k hk
  rw [measure_ordinary_restart hq A hp n j (hm k).compl]
  gcongr
  exact (hK k hk).le

/-- The fixed-history restart identity also holds for a test of the
canonical cut itself. The filling relation and canonical cut determine
the same isomorphism class on the finite Boltzmann support. -/
theorem measure_ordinary_restart_cut {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart] {ℓ : ℕ}
    (hp : m.perimeter = 2*ℓ) (n : ℕ) (j : Fin (A.explore m n).holes.length)
    {B : Set BMap} (hB : MeasurableSet B) :
    boltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u n) ∧
        ∀ d, (A.explore u n).holes[j.val]? = some d →
          ∃ (H : CutGeometry (A.explore u n)) (hd : d ∈ (A.explore u n).holes),
            H.filling hd ∈ B} =
      boltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u n)} *
        boltzmannLaw q ((A.explore m n).holes[j].length / 2) B := by
  rw [← measure_ordinary_restart hq A hp n j hB]
  apply measure_congr
  filter_upwards [P64.ae_finiteDart_perimeter_boltzmannLaw q ℓ] with u hu
  let : Finite u.Dart := hu.1
  apply propext
  constructor
  · intro ⟨hs, hc⟩
    exact ⟨hs, fun d hd => by
      obtain ⟨H, hm, htest⟩ := hc d hd
      exact ⟨H.filling hm, htest, H.isFilling hm⟩⟩
  · intro ⟨hs, hc⟩
    let H := explore_cutGeometry A n hs (finite_hasFiniteApproximants u)
    refine ⟨hs, fun d hd => ?_⟩
    obtain ⟨v, hv, hfill⟩ := hc d hd
    have hm := List.mem_of_getElem? hd
    let : Finite (H.filling hm).Dart := inferInstanceAs (Finite (cutDartSet u.toRootedMap d))
    have hiso := filling_unique (H.frontier.valid.nonempty d hm) (H.isFilling hm) hfill
    exact ⟨H, hm, (measurable_finiteIsoInvariant hB (inferInstance : Finite (H.filling hm).Dart) hiso).mpr hv⟩

/-- The good filling tests certify the length of the ambient watched turn
at a uniform-height restart. The bad test has vanishing ordinary mass. -/
theorem exists_ordinary_ambient_localized_turn_test {q : ℕ → NNReal} {c₀ γ θ : ℝ}
    (hq : IsWeightClass q c₀ γ θ) (hθ : 1 < θ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (B : ℕ → Set BMap) (δ : ℕ → ℝ), (∀ p, MeasurableSet (B p)) ∧
      Tendsto δ atTop (𝓝 0) ∧
      Tendsto (fun p => boltzmannLaw q p (B p)ᶜ) atTop (𝓝 0) ∧
      ∀ {m : BMap} [Finite m.Dart] {e : WithHoles m.toRootedMap}
        (H : CutGeometry e) {c : List m.Dart} (hc : c ∈ e.holes) {r k t p : ℕ},
        (∀ a ∈ c, boundarySideHeight m a = r) → c.length = 2*p →
        layerAlgorithm.distSeq m EdgePeelingAlgorithm.pickLargest k = (t, some c) →
        H.filling hc ∈ B p →
        ∃ n : ℕ, watchedRemaining m EdgePeelingAlgorithm.pickLargest r (k+n) = 0 ∧
          (∀ i < n, watchedRemaining m EdgePeelingAlgorithm.pickLargest r (k+i) ≠ 0) ∧
          edist ((n : ℝ) / p) (2 / aq q γ) < ε ∧
          ∀ i ≤ n, |(layerAlgorithm.perimLargest m (k+i) : ℝ) / p - 1| ≤ δ p := by
  obtain ⟨B, δ, hmeas, hlim, hδ, hgood⟩ := exists_ordinary_localized_turn_test hq hθ hε
  refine ⟨B, δ, hmeas, hδ, hlim, ?_⟩
  intro m _ e H c hc r k t p hh hlen hstart hmem
  let u := H.filling hc
  let : Finite u.Dart := inferInstanceAs (Finite (cutDartSet m.toRootedMap c))
  have hu := finite_hasFiniteApproximants u
  obtain ⟨hwin, herr⟩ := hgood p u hmem hu
  obtain ⟨hzero, hpos⟩ := cut_ordinary_turn_restart H hc hh hlen hstart hwin
  have he := rootTurnTime_eq_of_focused_window hu ((H.filling_perimeter hc).trans hlen)
    EdgePeelingAlgorithm.pickLargest (fun _ _ => List.mem_of_find?_eq_some) hwin
  have hobs := cut_ordinary_prefix_replay H hc hh hlen hstart hwin
  have H := watchedPerimeter_eq_of_focused_window (finite_hasFiniteApproximants m)
    EdgePeelingAlgorithm.pickLargest (fun _ _ => List.mem_of_find?_eq_some)
    (congrArg Prod.snd hstart) hlen hwin hobs
  refine ⟨_, hzero, hpos, he ▸ herr, ?_⟩
  intro i hi
  have hle : i ≤ 2*p := hi.trans (turnTime_le _ _ _ _)
  rw [EdgePeelingAlgorithm.perimLargest, H i hle]
  exact hwin.2.2.2 i hle

/-- The good filling tests certify the length of the ambient watched turn
at a uniform-height restart. The bad test has vanishing ordinary mass. -/
theorem exists_ordinary_ambient_turn_test {q : ℕ → NNReal} {c₀ γ θ : ℝ}
    (hq : IsWeightClass q c₀ γ θ) (hθ : 1 < θ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B : ℕ → Set BMap, (∀ p, MeasurableSet (B p)) ∧
      Tendsto (fun p => boltzmannLaw q p (B p)ᶜ) atTop (𝓝 0) ∧
      ∀ {m : BMap} [Finite m.Dart] {e : WithHoles m.toRootedMap}
        (H : CutGeometry e) {c : List m.Dart} (hc : c ∈ e.holes) {r k t p : ℕ},
        (∀ a ∈ c, boundarySideHeight m a = r) → c.length = 2*p →
        layerAlgorithm.distSeq m EdgePeelingAlgorithm.pickLargest k = (t, some c) →
        H.filling hc ∈ B p →
        ∃ n : ℕ, watchedRemaining m EdgePeelingAlgorithm.pickLargest r (k+n) = 0 ∧
          (∀ i < n, watchedRemaining m EdgePeelingAlgorithm.pickLargest r (k+i) ≠ 0) ∧
          edist ((n : ℝ) / p) (2 / aq q γ) < ε := by
  obtain ⟨B, _, hm, _, hl, ht⟩ := exists_ordinary_ambient_localized_turn_test hq hθ hε
  refine ⟨B, hm, hl, ?_⟩
  intro m _ e H c hc r k t p hh hl hs hb
  obtain ⟨n,hzero,hbefore,hgood,_⟩ := ht H hc hh hl hs hb
  exact ⟨n,hzero,hbefore,hgood⟩

end GrowthFragmentationMartingales.T68
