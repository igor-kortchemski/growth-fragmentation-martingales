/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.PointedTurnTest
public import GrowthFragmentationMartingales.Proofs.P66.PointedWatch

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68

/-- Uniform failure bound at the successive actual pointed branch layer
starts, including both the turn duration and the within-turn perimeter. -/
theorem exists_measure_pointed_mesh_turn_error_le
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {ε ρ : ℝ≥0∞} (hε : 0 < ε) (hρ : 0 < ρ) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, 0 < K ∧ ∀ {ℓ : ℕ}, 0 < ℓ → ∀ r : ℕ,
      pointedBoltzmannLaw q ℓ {u |
        let pick := EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt
        let k := layerWatchStart u.map pick r
        let p := layerAlgorithm.distHalfPerim u.map pick k
        K ≤ p ∧ (ε ≤ edist ((layerTurnDuration u.map pick r k : ℝ) / p) (2 / aq q γ) ∨
          ∃ i ≤ layerTurnDuration u.map pick r k,
            η < |(layerAlgorithm.distHalfPerim u.map pick (k+i) : ℝ) / p - 1|)} ≤ ρ := by
  obtain ⟨B,δ,hB,hlim,hδ,hgood⟩ := exists_pointed_localized_turn_test hq hθ hε
  obtain ⟨J,hJ⟩ := eventually_atTop.mp
    ((hlim.eventually_lt_const hρ).and (hδ.eventually_lt_const hη))
  let K := J+1
  let Bad (p : ℕ) := if K ≤ p then (B p)ᶜ else ∅
  have hBad (p : ℕ) : PMap.IsIsoInvariant (Bad p) := by
    intro u v huv
    by_cases h : K ≤ p
    · simp only [Bad,ite_eq_left h,mem_compl_iff]
      exact not_congr (hB p u v huv)
    · simp [Bad,h]
  have hbound (p : ℕ) : pointedBoltzmannLaw q p (Bad p) ≤ ρ := by
    by_cases h : K ≤ p
    · rw [show Bad p = (B p)ᶜ from ite_eq_left h]
      exact (hJ p ((Nat.le_succ J).trans h)).1.le
    · simp [Bad,h]
  refine ⟨K,Nat.succ_pos _,?_⟩
  intro ℓ hℓ r
  let A := layerAlgorithm
  let S (u : PMap) (n j : ℕ) := MarkedLayerStop (fun d => u.pt ∈ fillingVertices d) r n j ∧
    K ≤ slotHalfPerim A u.map n j
  have H := measure_pointed_stopped_cut_le hq A S (fun u => Finite u.map.Dart)
    (isMarkedHistoryStop_pointedLayerAbove r K) ℓ (ae_pointedBoltzmann_finiteDart q ℓ)
    Bad hBad (fun p _ => hbound p)
  refine (measure_mono_ae ?_).trans (H.trans ?_)
  · filter_upwards [ae_pointedBoltzmann_finiteDart q ℓ] with u hu
    let : Finite u.map.Dart := hu
    have happ := finite_hasFiniteApproximants u.map
    let pick := EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt
    let k := layerWatchStart u.map pick r
    let p := A.distHalfPerim u.map pick k
    intro hbad
    change K ≤ p ∧ (ε ≤ edist ((layerTurnDuration u.map pick r k : ℝ) / p) (2 / aq q γ) ∨
      ∃ i ≤ layerTurnDuration u.map pick r k, η < |(A.distHalfPerim u.map pick (k+i) : ℝ) / p - 1|) at hbad
    cases hs : A.distSeq u.map pick k with
    | mk n opt =>
      cases opt with
      | none =>
        have hp : p = 0 := by
          unfold p EdgePeelingAlgorithm.distHalfPerim
          simp only [hs, Option.map_none, Option.getD_none, Nat.zero_div]
        exact (Nat.not_succ_le_zero J (hp ▸ hbad.1)).elim
      | some d =>
        have hmem := distSeq_mem_at_start A u.map pick (fun _ _ => List.mem_of_find?_eq_some) k hs
        obtain ⟨j,hj,hjd⟩ := List.getElem_of_mem hmem
        have hget : (A.explore u.map n).holes[j]? = some d := by rw [List.getElem?_eq_getElem hj,hjd]
        have hmark := P66.point_mem_of_distSeq_some layerAlgorithm_exhaustive u k hs
        let T := P66.pointedFrontierMark A u hmem hmark
        have hT := T.unique n le_rfl _ hmem hmark
        have hstop := markedLayerStop_of_layerWatchStart happ T (hT ▸ hget) (hT ▸ hs)
        have hp : slotHalfPerim A u.map n j = p := by
          unfold slotHalfPerim p EdgePeelingAlgorithm.distHalfPerim
          rw [hget,hs]
        refine ⟨n,j,⟨hu,hj,(pointedInHole_univ_iff A hget).mpr hmark⟩,
          ⟨hstop,hp.symm ▸ hbad.1⟩,fun v hv => ?_⟩
        have he := Option.some.inj (hv.symm.trans hget)
        subst v
        let G := explore_cutGeometry A n (same_refl (A.explore u.map n)) happ
        let v := G.filling hmem
        have hg := cut_fillingVia G hmem
        have hx : ∃ a : v.Dart,
            (v.leftFace a ≠ v.externalFace ∨ a ∈ v.boundary) ∧ u.map.origin (G.incl hmem a) = u.pt := by
          rcases hmark with ⟨d',hd',hd | hd⟩
          · rw [← hg.1] at hd
            obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
            exact ⟨a,Or.inr ha,hd'⟩
          · obtain ⟨a,ha,rfl⟩ := hg.2.1.surjOn hd
            exact ⟨a,Or.inl ha,hd'⟩
        obtain ⟨a,ha,ha'⟩ := hx
        let vpt : PMap := ⟨v,v.origin a⟩
        have hp' : p = d.length / 2 := by
          unfold p EdgePeelingAlgorithm.distHalfPerim
          rw [hs]
          rfl
        have hlen : d.length = 2*p := by
          obtain ⟨a,ha⟩ := G.even d hmem
          omega
        have hh := (layerWatchStart_spec happ pick (fun _ _ => List.mem_of_find?_eq_some) r).1 d
          (congrArg Prod.snd hs)
        refine ⟨hmark,vpt,?_,G.incl hmem,hg,a,ha,rfl,ha'⟩
        rw [hp,show Bad p = (B p)ᶜ from ite_eq_left hbad.1]
        intro hgood'
        obtain ⟨hw,herr⟩ := hgood p vpt hgood'
        have hs' : A.distSeq u.map
            (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap (u.map.origin (G.incl hmem a))) k =
            (n,some d) := by rwa [ha']
        obtain ⟨hz,hpos,hwindow⟩ := cut_marked_turn_restart_and_window happ hmem G hh hlen
          (fun b => v.origin a ∈ fillingVertices b)
          (fun b => u.map.origin (G.incl hmem a) ∈ fillingVertices b)
          (fun F H hincl _ hb hd => cut_pointed_mark_iff G hmem F H hincl hb hd a) hs' hw
        let w := orientedPrefix largestLayerAlgorithm v
          (EdgePeelingAlgorithm.pickPointed v.toRootedMap (v.origin a)) (2*p)
        have ht : layerTurnDuration u.map pick r k = prefixTurnTime w := by
          have H := layerTurnDuration_eq hz hpos
          rwa [ha'] at H
        rcases hbad.2 with he | ⟨i,hi,he⟩
        · rw [ht] at he
          exact (not_le_of_gt herr) he
        · rw [ht] at hi
          have H := hwindow i hi
          change |(A.distHalfPerim u.map (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap
            (u.map.origin (G.incl hmem a))) (k+i) : ℝ) / p - 1| ≤ δ p at H
          rw [ha'] at H
          exact (not_lt_of_ge (H.trans (hJ p ((Nat.le_succ J).trans hbad.1)).2.le)) he
  · let : IsProbabilityMeasure (pointedBoltzmannLaw q ℓ) :=
      N12.pointedBoltzmannLaw_prob q hℓ (partWpt_pos hq hℓ) (partWpt_ne_top hq hℓ).lt_top
    have h : pointedBoltzmannLaw q ℓ {u | ∃ n j, (Finite u.map.Dart ∧ pointedSlot A u n j) ∧ S u n j} ≤ 1 :=
      prob_le_one
    exact (mul_le_mul_left h ρ).trans_eq (one_mul _)

end GrowthFragmentationMartingales.T68
