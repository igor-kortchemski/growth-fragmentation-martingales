/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.MarkedLayerStop
public import GrowthFragmentationMartingales.Proofs.T68.MarkedCut

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68

theorem mark_of_live_watch {A : EdgePeelingAlgorithm} {u : BMap}
    {mark : List u.Dart → Prop} (hroot : mark u.boundary) (k : ℕ) {n : ℕ} {d : List u.Dart}
    (hs : A.distSeq u (fun l => l.find? (fun b => decide (mark b))) k = (n, some d)) :
    mark d := by
  let pick := fun l : List (List u.Dart) => l.find? (fun b => decide (mark b))
  change A.distSeq u pick k = (n, some d) at hs
  induction k generalizing n d with
  | zero =>
    have he := Option.some.inj (Prod.mk.inj hs).2
    exact he ▸ hroot
  | succ k ih =>
    rw [EdgePeelingAlgorithm.distSeq] at hs
    rcases he : A.distSeq u pick k with ⟨t,_ | b⟩
    · simp [he, EdgePeelingAlgorithm.distStep] at hs
    · rw [he, EdgePeelingAlgorithm.distStep] at hs
      split at hs
      · split at hs
        · exact of_decide_eq_true (List.find?_some (p := fun b => decide (mark b)) (Prod.mk.inj hs).2)
        · simp at hs
      · exact Option.some.inj (Prod.mk.inj hs).2 ▸ ih he

/-- Uniform failure bound at the successive actual infinite branch layer
starts, including both the turn duration and the within-turn perimeter. -/
theorem exists_measure_infinite_mesh_turn_error_le
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    (U : ℕ → Measure BMap) (hU : ∀ p ≥ 1, IsInfiniteBoltzmann q p (U p))
    {ε ρ : ℝ≥0∞} (hε : 0 < ε) (hρ : 0 < ρ) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, 0 < K ∧ ∀ {ℓ : ℕ}, 0 < ℓ → ∀ r : ℕ,
      U ℓ {u |
        let pick := EdgePeelingAlgorithm.pickInfinite u.toRootedMap
        let k := layerWatchStart u pick r
        let p := layerAlgorithm.distHalfPerim u pick k
        K ≤ p ∧ (ε ≤ edist ((layerTurnDuration u pick r k : ℝ) / p) (2 / aq q γ) ∨
          ∃ i ≤ layerTurnDuration u pick r k,
            η < |(layerAlgorithm.distHalfPerim u pick (k+i) : ℝ) / p - 1|)} ≤ ρ := by
  obtain ⟨δ,hδ,ht,_,hw,_⟩ := tendsto_distinguished_prefix_turn_and_window hq hθ U hU hε
  let W (p : ℕ) (u : BMap) := orientedPrefix largestLayerAlgorithm u
    (EdgePeelingAlgorithm.pickInfinite u.toRootedMap) (2*p)
  let Bad (p : ℕ) := {u | ε ≤ edist ((prefixTurnTime (W p u) : ℝ) / p) (2 / aq q γ) ∨
    W p u ∉ turnWindow (δ p) p}
  have hb : Tendsto (fun p => U p (Bad p)) atTop (𝓝 0) := by
    have H := ht.add hw
    rw [add_zero] at H
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ => bot_le)
      (fun p => measure_union_le _ _)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp
    ((hb.eventually_lt_const hρ).and (hδ.eventually_lt_const hη))
  let K := J+1
  let B (p : ℕ) := if K ≤ p then toMeasurable (U p) (Bad p) else ∅
  have hB (p : ℕ) : MeasurableSet (B p) := by
    by_cases h : K ≤ p
    · simpa only [B, ite_eq_left h] using measurableSet_toMeasurable (U p) (Bad p)
    · simp [B,h]
  have hbound (p : ℕ) : U p (B p) ≤ ρ := by
    by_cases h : K ≤ p
    · rw [show B p = toMeasurable (U p) (Bad p) from ite_eq_left h,measure_toMeasurable]
      exact (hJ p ((Nat.le_succ J).trans h)).1.le
    · simp [B,h]
  refine ⟨K,Nat.succ_pos _,?_⟩
  intro ℓ hℓ r
  let A := layerAlgorithm
  let S (u : BMap) (n j : ℕ) := MarkedLayerStop (fun d => (u.inside d).Infinite) r n j ∧
    K ≤ slotHalfPerim A u n j
  have H := measure_infinite_stopped_cut_le hq U hU A S InfiniteLayerSupport
    (isMarkedHistoryStop_infiniteLayerAbove r K) hℓ (ae_infiniteLayerSupport hq hℓ (hU ℓ hℓ))
    B hB (fun p _ => hbound p)
  refine (measure_mono_ae ?_).trans (H.trans ?_)
  · filter_upwards [ae_infiniteLayerSupport hq hℓ (hU ℓ hℓ)] with u hu
    let pick := EdgePeelingAlgorithm.pickInfinite u.toRootedMap
    let k := layerWatchStart u pick r
    let p := A.distHalfPerim u pick k
    intro hbad
    change K ≤ p ∧ (ε ≤ edist ((layerTurnDuration u pick r k : ℝ) / p) (2 / aq q γ) ∨
      ∃ i ≤ layerTurnDuration u pick r k, η < |(A.distHalfPerim u pick (k+i) : ℝ) / p - 1|) at hbad
    cases hs : A.distSeq u pick k with
    | mk n opt =>
      cases opt with
      | none =>
        have hp : p = 0 := by
          unfold p EdgePeelingAlgorithm.distHalfPerim
          simp only [hs, Option.map_none, Option.getD_none, Nat.zero_div]
        exact (Nat.not_succ_le_zero J (hp ▸ hbad.1)).elim
      | some d =>
        have hmem := distSeq_mem_at_start A u pick (fun _ _ => List.mem_of_find?_eq_some) k hs
        obtain ⟨j,hj,hjd⟩ := List.getElem_of_mem hmem
        have hget : (A.explore u n).holes[j]? = some d := by rw [List.getElem?_eq_getElem hj,hjd]
        let T := P66.infiniteFrontierMark A hu.1 hu.2 n
        have hroot : (u.inside u.boundary).Infinite := by
          have he : T.hole 0 = u.boundary := List.mem_singleton.mp (T.mem 0 (Nat.zero_le n))
          exact he ▸ T.marked 0 (Nat.zero_le n)
        have hmark : (u.inside d).Infinite := mark_of_live_watch hroot k hs
        have hT := T.unique n le_rfl _ hmem hmark
        have hstop := markedLayerStop_of_layerWatchStart hu.1 T (hT ▸ hget) (hT ▸ hs)
        have hp : slotHalfPerim A u n j = p := by
          unfold slotHalfPerim p EdgePeelingAlgorithm.distHalfPerim
          rw [hget,hs]
        refine ⟨n,j,⟨hu,hj,fun v hv => Option.some.inj (hget.symm.trans hv) ▸ hmark⟩,
          ⟨hstop,hp.symm ▸ hbad.1⟩,fun v hv => ?_⟩
        have he := Option.some.inj (hv.symm.trans hget)
        subst v
        obtain ⟨m,hm,hmh⟩ := exists_finite_explore_same A u hu.1 n
        let : Finite m.Dart := hm
        let G := explore_cutGeometry A n hmh hu.1
        let v := G.filling hmem
        have hp' : p = d.length / 2 := by
          unfold p EdgePeelingAlgorithm.distHalfPerim
          rw [hs]
          rfl
        have hlen : d.length = 2*p := by
          obtain ⟨a,ha⟩ := G.even d hmem
          omega
        have hh := (layerWatchStart_spec hu.1 pick (fun _ _ => List.mem_of_find?_eq_some) r).1 d
          (congrArg Prod.snd hs)
        refine ⟨v,?_,G.isFilling hmem⟩
        rw [hp, show B p = toMeasurable (U p) (Bad p) from ite_eq_left hbad.1]
        apply subset_toMeasurable
        by_contra! hgood
        change ¬ (ε ≤ edist ((prefixTurnTime (W p v) : ℝ) / p) (2 / aq q γ) ∨
          W p v ∉ turnWindow (δ p) p) at hgood
        have hwin : W p v ∈ turnWindow (δ p) p := by
          by_contra h
          exact hgood (Or.inr h)
        have herr := lt_of_not_ge (fun h => hgood (Or.inl h))
        obtain ⟨hz,hpos,hwindow⟩ := cut_marked_turn_restart_and_window hu.1 hmem G hh hlen
          (fun b => (v.inside b).Infinite) (fun b => (u.inside b).Infinite)
          (fun F H hincl _ ha hb => cut_infinite_mark_iff G hmem F H hincl ha hb) hs hwin
        have ht : layerTurnDuration u pick r k = prefixTurnTime (W p v) :=
          layerTurnDuration_eq hz hpos
        rcases hbad.2 with he | ⟨i,hi,he⟩
        · rw [ht] at he
          exact (not_le_of_gt herr) he
        · rw [ht] at hi
          exact (not_lt_of_ge ((hwindow i hi).trans (hJ p ((Nat.le_succ J).trans hbad.1)).2.le)) he
  · let : IsProbabilityMeasure (U ℓ) := (hU ℓ hℓ).1
    have h : U ℓ {u | ∃ n j, (InfiniteLayerSupport u ∧ infiniteSlot A u n j) ∧ S u n j} ≤ 1 :=
      prob_le_one
    exact (mul_le_mul_left h ρ).trans_eq (one_mul _)

end GrowthFragmentationMartingales.T68
