/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.ContinuationCover
public import GrowthFragmentationMartingales.Proofs.T68.OrdinaryRestartTurn

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68

/-- A stopping slot is selected from the observed history, with at most
one stopping time and slot on each map. -/
structure IsHistoryStop (A : EdgePeelingAlgorithm) (S : BMap → ℕ → ℕ → Prop) : Prop where
  invariant : ∀ {m u : BMap} {n j : ℕ},
    (A.explore m n).Same (A.explore u n) → (S m n j ↔ S u n j)
  unique : ∀ {u : BMap} {n j n' j' : ℕ}, S u n j → S u n' j' → n = n' ∧ j = j'
  present : ∀ {u : BMap} {n j : ℕ}, S u n j → j < (A.explore u n).holes.length

/-- A countable stopped-cylinder cover transfers a uniform bound on
ordinary filling tests to the cut at the random stopping slot. -/
theorem measure_ordinary_stopped_cut_le {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (S : BMap → ℕ → ℕ → Prop) (hS : IsHistoryStop A S)
    (ℓ : ℕ) (B : ℕ → Set BMap) (hB : ∀ p, MeasurableSet (B p)) {ρ : ℝ≥0∞}
    (hbound : ∀ (v : BMap) (n : ℕ) (j : Fin (A.explore v n).holes.length),
      Finite v.Dart → v.perimeter = 2*ℓ → S v n j.val →
        boltzmannLaw q ((A.explore v n).holes[j].length / 2)
          (B ((A.explore v n).holes[j].length / 2)) ≤ ρ) :
    boltzmannLaw q ℓ {u | ∃ n j, S u n j ∧
        ∀ d, (A.explore u n).holes[j]? = some d →
          ∃ (H : CutGeometry (A.explore u n)) (hd : d ∈ (A.explore u n).holes),
            H.filling hd ∈ B (d.length / 2)} ≤
      boltzmannLaw q ℓ {u | ∃ n j, S u n j} * ρ := by
  let Bad : Set BMap := {u | ∃ n j, S u n j ∧
    ∀ d, (A.explore u n).holes[j]? = some d →
      ∃ (H : CutGeometry (A.explore u n)) (hd : d ∈ (A.explore u n).holes),
        H.filling hd ∈ B (d.length / 2)}
  change boltzmannLaw q ℓ Bad ≤ _
  let v (x : allMapClasses ℓ) := Quotient.out x.val
  let J := {a : (ℕ × ℕ) × allMapClasses ℓ // S (v a.2) a.1.1 a.1.2}
  let : Countable (allMapClasses ℓ) := countable_allMapClasses ℓ
  let E (a : J) := {u : BMap | (A.explore (v a.val.2) a.val.1.1).Same (A.explore u a.val.1.1)}
  have hv (x : allMapClasses ℓ) : Finite (v x).Dart := allMapClasses_out_finite x
  have hp (x : allMapClasses ℓ) : (v x).perimeter = 2*ℓ := by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp x.property
    exact (P61.mapClass_out_constraints (⟨x.val, hk⟩ : mapClasses ℓ k)).2.1
  have valid (u : BMap) (n : ℕ) :=
    valid_of_edgeReachable (perimeter_pos u) (explore_reachable A u n)
  refine P66.measure_le_mul_of_continuation_cover E (fun a => ?_) (fun a b => ?_) ?_ ?_ (fun a => ?_)
  · let : Finite (v a.val.2).Dart := hv _
    obtain ⟨r, hr⟩ := exploreEvent_ball_invariant A (v a.val.2) a.val.1.1
    exact (measurableSet_of_ball_invariant r hr).nullMeasurableSet
  · by_cases hd : Disjoint (E a) (E b)
    · exact Or.inr hd
    · obtain ⟨u, ha, hb⟩ := not_disjoint_iff.mp hd
      have h := hS.unique ((hS.invariant ha).mp a.property) ((hS.invariant hb).mp b.property)
      obtain ⟨⟨⟨n, j⟩, x⟩, hx⟩ := a
      obtain ⟨⟨⟨n', j'⟩, y⟩, hy⟩ := b
      change n = n' ∧ j = j' at h
      obtain ⟨rfl, _⟩ := h
      change (A.explore (v x) n).Same (A.explore u n) at ha
      change (A.explore (v y) n).Same (A.explore u n) at hb
      left
      ext w
      exact ⟨fun hw => same_trans (valid _ n)
        (same_trans (valid _ n) hb (same_symm (valid _ n) (valid _ n) ha)) hw,
        fun hw => same_trans (valid _ n)
        (same_trans (valid _ n) ha (same_symm (valid _ n) (valid _ n) hb)) hw⟩
  · intro a u hu
    exact ⟨_, _, (hS.invariant hu).mp a.property⟩
  · filter_upwards [P64.ae_exists_positive_class q ℓ, P64.ae_finiteDart_perimeter_boltzmannLaw q ℓ]
      with u ⟨x, _, hIso⟩ hu ⟨n, j, hs, _⟩
    let : Finite u.Dart := hu.1
    let : Finite (v x).Dart := hv x
    have H := explore_same_of_finiteIso A hIso n
    exact mem_iUnion.mpr ⟨⟨((n,j),x), (hS.invariant H).mpr hs⟩, H⟩
  · let m := v a.val.2
    let n := a.val.1.1
    let j : Fin (A.explore m n).holes.length := ⟨a.val.1.2, hS.present a.property⟩
    let p := (A.explore m n).holes[j].length / 2
    let : Finite m.Dart := hv _
    let F := {u | (A.explore m n).Same (A.explore u n) ∧
      ∀ d, (A.explore u n).holes[j.val]? = some d →
        ∃ (H : CutGeometry (A.explore u n)) (hd : d ∈ (A.explore u n).holes), H.filling hd ∈ B p}
    have hsub : Bad ∩ E a ⊆ F := by
      intro u ⟨⟨n', j', hstop, htest⟩, hhist⟩
      obtain ⟨hn, hj⟩ := hS.unique hstop ((hS.invariant hhist).mp a.property)
      change n' = n at hn
      change j' = j.val at hj
      subst n'
      subst j'
      refine ⟨hhist, fun d hd => ?_⟩
      obtain ⟨H, hm, htest⟩ := htest d hd
      obtain ⟨f, hf⟩ := hhist
      have hmap : (A.explore u n).holes[j.val]? =
          some ((A.explore m n).holes[j].map (across f)) := by
        rw [hf.holes, List.getElem?_map, List.getElem?_eq_getElem j.isLt, Option.map_some]
        rfl
      have he := Option.some.inj (hd.symm.trans hmap)
      refine ⟨H, hm, ?_⟩
      have hlen : d.length / 2 = p := by simp [he, p]
      rwa [hlen] at htest
    refine (measure_mono hsub).trans ?_
    rw [show boltzmannLaw q ℓ F = boltzmannLaw q ℓ (E a) * boltzmannLaw q p (B p) from
      measure_ordinary_restart_cut hq A (hp _) n j (hB p)]
    gcongr
    exact hbound m n j (hv _) (hp _) a.property

/-- The locally largest watch first reaches height `r` at a uniform
cycle in this slot. Earlier watched cycles still have a lower side. -/
@[expose] def OrdinaryLayerStop (r : ℕ) (u : BMap) (n j : ℕ) : Prop :=
  ∃ (k : ℕ) (c : List u.Dart),
    layerAlgorithm.distSeq u EdgePeelingAlgorithm.pickLargest k = (n, some c) ∧
    (layerAlgorithm.explore u n).holes[j]? = some c ∧
    (∀ a ∈ c, exploredHeight (layerAlgorithm.explore u n) (u.edge a) = r) ∧
    ∀ i < k, ∃ (t : ℕ) (b : List u.Dart) (a : u.Dart),
      layerAlgorithm.distSeq u EdgePeelingAlgorithm.pickLargest i = (t, some b) ∧
      a ∈ b ∧ exploredHeight (layerAlgorithm.explore u t) (u.edge a) < (r : WithTop ℕ)

private theorem ordinaryLayerStop_transfer {v u : BMap} [Finite v.Dart] {r n j : ℕ}
    (h : (layerAlgorithm.explore v n).Same (layerAlgorithm.explore u n))
    (hs : OrdinaryLayerStop r v n j) : OrdinaryLayerStop r u n j := by
  let A := layerAlgorithm
  let pick := @EdgePeelingAlgorithm.pickLargest
  obtain ⟨f, hf⟩ := h
  let g := across f
  obtain ⟨k, c, hc, hget, hheight, hbefore⟩ := hs
  have H (i : ℕ) {t : ℕ} {b : List v.Dart}
      (ht : t ≤ n) (he : A.distSeq v pick i = (t,some b)) :
      A.distSeq u pick i = (t,some (b.map g)) :=
    P66.distSeq_map_of_history_iso A layerAlgorithm_exhaustive pick pick
      (fun h => List.mem_of_find?_eq_some h) hf (P66.pickLargest_map g) i he ht
  have hheight_map {i t : ℕ} {b : List v.Dart}
      (ht : t ≤ n) (he : A.distSeq v pick i = (t,some b)) (a : v.Dart) (ha : a ∈ b) :
      exploredHeight (A.explore u t) (u.edge (g a)) = exploredHeight (A.explore v t) (v.edge a) := by
    have hv := valid_of_edgeReachable (perimeter_pos v) (explore_reachable A v t)
    have hb := distSeq_mem_at_start A v pick (fun _ _ => List.mem_of_find?_eq_some) i he
    exact exploredHeight_across (finite_history_prefix_iso A ht hf) hv (hv.right_side b hb a ha)
  refine ⟨k, c.map g, H k le_rfl hc, ?_, ?_, ?_⟩
  · rw [hf.holes, List.getElem?_map, hget, Option.map_some]
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact (hheight_map le_rfl hc b hb).trans (hheight b hb)
  · intro i hi
    obtain ⟨t, b, d, he, hd, hlow⟩ := hbefore i hi
    have ht := P66.distSeq_time_monotone A layerAlgorithm_exhaustive v pick
      (fun h => List.mem_of_find?_eq_some h) hi.le
    change (layerAlgorithm.distSeq v EdgePeelingAlgorithm.pickLargest i).1 ≤
      (layerAlgorithm.distSeq v EdgePeelingAlgorithm.pickLargest k).1 at ht
    rw [he, hc] at ht
    exact ⟨t, b.map g, g d, H i ht he, List.mem_map_of_mem hd,
      (hheight_map ht he d hd).symm ▸ hlow⟩

theorem slot_unique_of_frontier {m : BMap} {e : WithHoles m.toRootedMap}
    (F : Frontier e) {c : List m.Dart} {i j : ℕ}
    (hi : e.holes[i]? = some c) (hj : e.holes[j]? = some c) : i = j := by
  obtain ⟨hi', he⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj', hf⟩ := List.getElem?_eq_some_iff.mp hj
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil c (F.valid.nonempty _ (List.mem_of_getElem? hi))
  have H := List.pairwise_iff_getElem.mp (List.nodup_flatten.mp F.nodup).2
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (List.disjoint_left.mp (H i j hi' hj' h) (he.symm ▸ hd) (hf.symm ▸ hd))
  · exact h
  · exact False.elim (List.disjoint_left.mp (H j i hj' hi' h) (hf.symm ▸ hd) (he.symm ▸ hd))

/-- The first uniform layer start, extended to all completions of the
finite stopped histories. The extension avoids imposing support
conditions on the abstract stopping-slot interface. -/
@[expose] def OrdinaryStoppedLayer (r : ℕ) (u : BMap) (n j : ℕ) : Prop :=
  ∃ v : BMap, Finite v.Dart ∧ OrdinaryLayerStop r v n j ∧
    (layerAlgorithm.explore v n).Same (layerAlgorithm.explore u n)

theorem isHistoryStop_ordinaryStoppedLayer (r : ℕ) : IsHistoryStop layerAlgorithm (OrdinaryStoppedLayer r) := by
  let A := layerAlgorithm
  have valid (u : BMap) (n : ℕ) :=
    valid_of_edgeReachable (perimeter_pos u) (explore_reachable A u n)
  constructor
  · intro m u n j h
    exact ⟨fun ⟨v,hv,hs,hvm⟩ => ⟨v,hv,hs,same_trans (valid v n) hvm h⟩,
      fun ⟨v,hv,hs,hvu⟩ => ⟨v,hv,hs,same_trans (valid v n) hvu
        (same_symm (valid m n) (valid u n) h)⟩⟩
  · intro u n j n' j' h h'
    obtain ⟨v, hv, hs, hsu⟩ := h
    obtain ⟨v', hv', hs', hsu'⟩ := h'
    let : Finite v.Dart := hv
    let : Finite v'.Dart := hv'
    obtain ⟨k, c, hc, hget, hh, hbefore⟩ := ordinaryLayerStop_transfer hsu hs
    obtain ⟨k', c', hc', hget', hh', hbefore'⟩ := ordinaryLayerStop_transfer hsu' hs'
    have hnot {i i' n : ℕ} {c : List u.Dart}
        (hc : A.distSeq u EdgePeelingAlgorithm.pickLargest i = (n, some c))
        (hh : ∀ a ∈ c, exploredHeight (A.explore u n) (u.edge a) = r)
        (hp : ∀ k < i', ∃ (t : ℕ) (b : List u.Dart) (a : u.Dart),
          A.distSeq u EdgePeelingAlgorithm.pickLargest k = (t, some b) ∧
            a ∈ b ∧ exploredHeight (A.explore u t) (u.edge a) < (r : WithTop ℕ)) :
        ¬ i < i' := by
      intro hi
      obtain ⟨t,b,a,he,ha,hlt⟩ := hp i hi
      obtain ⟨rfl, h⟩ := Prod.mk.inj (hc.symm.trans he)
      have := hh a ((Option.some.inj h).symm ▸ ha)
      rw [this] at hlt
      exact (lt_irrefl _) hlt
    have hk : k = k' := le_antisymm (le_of_not_gt (hnot hc' hh' hbefore))
      (le_of_not_gt (hnot hc hh hbefore'))
    subst k'
    obtain ⟨rfl, hcc⟩ := Prod.mk.inj (hc.symm.trans hc')
    have he : c = c' := Option.some.inj hcc
    subst c'
    obtain ⟨f, hf⟩ := hsu
    have hr := explore_reachable A v n
    have F := frontier_of_same hf (frontier_of_reachable (perimeter_pos v) hr)
      (valid u n) (frontier_chain_of_reachable hr)
    exact ⟨rfl, slot_unique_of_frontier F hget hget'⟩
  · intro u n j hs
    obtain ⟨v, hv, hs, h⟩ := hs
    let : Finite v.Dart := hv
    obtain ⟨_,_,_,hj,_,_⟩ := ordinaryLayerStop_transfer h hs
    exact (List.getElem?_eq_some_iff.mp hj).1

theorem ordinaryStoppedLayer_iff {u : BMap} [Finite u.Dart] {r n j : ℕ} :
    OrdinaryStoppedLayer r u n j ↔ OrdinaryLayerStop r u n j := by
  constructor
  · rintro ⟨v,hv,hs,h⟩
    let : Finite v.Dart := hv
    exact ordinaryLayerStop_transfer h hs
  · intro h
    exact ⟨u, inferInstance, h, explore_same_of_finiteIso layerAlgorithm (by exact ⟨Equiv.refl _, rfl, fun _ => ⟨rfl,rfl⟩⟩) n⟩

/-- The lower perimeter cutoff is part of the observed stopping history. -/
@[expose] def OrdinaryStoppedLayerAbove (r K : ℕ) (u : BMap) (n j : ℕ) : Prop :=
  OrdinaryStoppedLayer r u n j ∧
    ∀ c, (layerAlgorithm.explore u n).holes[j]? = some c → K ≤ c.length / 2

theorem isHistoryStop_ordinaryStoppedLayerAbove (r K : ℕ) :
    IsHistoryStop layerAlgorithm (OrdinaryStoppedLayerAbove r K) := by
  let A := layerAlgorithm
  let H := isHistoryStop_ordinaryStoppedLayer r
  refine ⟨?_, fun h h' => H.unique h.1 h'.1, fun h => H.present h.1⟩
  intro u v n j hu
  have move {u v : BMap} (h : (A.explore u n).Same (A.explore v n))
      (hs : OrdinaryStoppedLayerAbove r K u n j) : OrdinaryStoppedLayerAbove r K v n j := by
    refine ⟨(H.invariant h).mp hs.1, ?_⟩
    intro d hd
    obtain ⟨f, hf⟩ := h
    rw [hf.holes, List.getElem?_map] at hd
    obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp hd
    exact he ▸ (by simpa only [List.length_map] using hs.2 b hb :
      K ≤ (b.map (across f)).length / 2)
  exact ⟨move hu, move (same_symm
    (valid_of_edgeReachable (perimeter_pos u) (explore_reachable A u n))
    (valid_of_edgeReachable (perimeter_pos v) (explore_reachable A v n)) hu)⟩

/-- At the first uniform start of a given ordinary layer, the probability of
failure of the ambient turn-length test is bounded uniformly in the initial
half-perimeter and layer, provided the stopping cycle is sufficiently large. -/
theorem exists_measure_ordinary_stopped_turn_failure_le
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {ε ρ : ℝ≥0∞} (hε : 0 < ε) (hρ : 0 < ρ) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, ∀ ℓ r : ℕ,
      let pick := @EdgePeelingAlgorithm.pickLargest
      boltzmannLaw q ℓ {u | ∃ (n j k : ℕ) (b : List u.Dart),
        OrdinaryStoppedLayerAbove r K u n j ∧
        layerAlgorithm.distSeq u pick k = (n, some b) ∧
        (layerAlgorithm.explore u n).holes[j]? = some b ∧
        (∀ i < k, ∃ (s : ℕ) (c : List u.Dart) (a : u.Dart),
          layerAlgorithm.distSeq u pick i = (s, some c) ∧
          a ∈ c ∧ exploredHeight (layerAlgorithm.explore u s) (u.edge a) < (r : WithTop ℕ)) ∧
        ¬ ∃ d : ℕ, watchedRemaining u pick r (k+d) = 0 ∧
          (∀ i < d, watchedRemaining u pick r (k+i) ≠ 0) ∧
          edist ((d : ℝ) / (b.length / 2 : ℕ)) (2 / aq q γ) < ε ∧
          ∀ i ≤ d, |(layerAlgorithm.perimLargest u (k+i) : ℝ) / (b.length / 2 : ℕ) - 1| ≤ η} ≤
      boltzmannLaw q ℓ {u | ∃ n j, OrdinaryStoppedLayerAbove r K u n j} * ρ := by
  obtain ⟨B,δ,hB,hδ,hlim,hgood⟩ := exists_ordinary_ambient_localized_turn_test hq hθ hε
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.mp
    ((hlim.eventually_lt_const hρ).and (hδ.eventually_lt_const hη))
  refine ⟨K, fun ℓ r => ?_⟩
  let A := layerAlgorithm
  let S := OrdinaryStoppedLayerAbove r K
  have cover := measure_ordinary_stopped_cut_le hq A S (isHistoryStop_ordinaryStoppedLayerAbove r K)
    ℓ (fun p => (B p)ᶜ) (fun p => (hB p).compl) (ρ := ρ) (by
      intro v n j _ _ hs
      exact (hK _ (hs.2 _ (List.getElem?_eq_getElem j.isLt))).1.le)
  refine (measure_mono_ae ?_).trans cover
  filter_upwards [P64.ae_finiteDart_perimeter_boltzmannLaw q ℓ] with u hu
  rintro ⟨n,j,k,b,hS,hk,hget,hprev,hbad⟩
  let : Finite u.Dart := hu.1
  obtain ⟨v,hv,hs,hvu⟩ := hS.1
  let : Finite v.Dart := hv
  obtain ⟨k', b', hk', hget', he, hprev'⟩ := ordinaryLayerStop_transfer hvu hs
  have hb' : b' = b := Option.some.inj (hget'.symm.trans hget)
  subst b'
  have hkEq : k = k' := by
    rcases lt_trichotomy k k' with h | h | h
    · obtain ⟨s,c,a,hw,ha,hlow⟩ := hprev' k h
      obtain ⟨rfl,hc⟩ := Prod.mk.inj (hk.symm.trans hw)
      have := he a ((Option.some.inj hc).symm ▸ ha)
      rw [this] at hlow
      exact (lt_irrefl _) hlow |>.elim
    · exact h
    · obtain ⟨s,c,a,hw,ha,hlow⟩ := hprev k' h
      obtain ⟨rfl,hc⟩ := Prod.mk.inj (hk'.symm.trans hw)
      have := he a ((Option.some.inj hc).symm ▸ ha)
      rw [this] at hlow
      exact (lt_irrefl _) hlow |>.elim
  subst k'
  refine ⟨n,j,hS,fun d hd => ?_⟩
  have hdb := Option.some.inj (hd.symm.trans hget)
  subst d
  have hm := List.mem_of_getElem? hget
  have H := explore_cutGeometry A n hvu (finite_hasFiniteApproximants u)
  have heven := H.even b hm
  have hlen : b.length = 2 * (b.length / 2) := by obtain ⟨i,hi⟩ := heven; omega
  have hh (a : u.Dart) (ha : a ∈ b) : boundarySideHeight u a = r := by
    have H := exploredHeight_eq (layerAlgorithm_exploredPath u n _
      (H.frontier.valid.right_side b hm a ha))
    exact WithTop.coe_inj.mp (H.symm.trans (he a ha))
  refine ⟨H, hm, fun hg => hbad ?_⟩
  obtain ⟨d,hzero,hprev,herr,hwindow⟩ := hgood H hm hh hlen hk hg
  exact ⟨d,hzero,hprev,herr,fun i hi =>
    (hwindow i hi).trans (hK _ (hS.2 b hget)).2.le⟩

end GrowthFragmentationMartingales.T68
