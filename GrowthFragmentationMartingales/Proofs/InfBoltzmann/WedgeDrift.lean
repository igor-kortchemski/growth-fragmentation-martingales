/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.WedgeCounting

public section

open Function Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped Classical ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.InfBoltzmann

open P63

@[expose] noncomputable def historyMap {A : EdgePeelingAlgorithm} {n ℓ : ℕ} (e : History A n ℓ) : BMap :=
  Quotient.out (Classical.choose e.property).val

instance {A : EdgePeelingAlgorithm} {n ℓ : ℕ} (e : History A n ℓ) : Finite (historyMap e).Dart :=
  allMapClasses_out_finite _

theorem historyMap_perimeter {A : EdgePeelingAlgorithm} {n ℓ : ℕ} (e : History A n ℓ) :
    (historyMap e).perimeter = 2 * ℓ := by
  obtain ⟨N, hN⟩ := mem_iUnion.mp (Classical.choose e.property).property
  exact (P61.mapClass_out_constraints (⟨_, hN⟩ : mapClasses ℓ N)).2.1

theorem finiteHistory_historyMap {A : EdgePeelingAlgorithm} {n ℓ : ℕ} (e : History A n ℓ) :
    finiteHistory A n (historyMap e) (historyMap_perimeter e) = e := by
  exact Subtype.ext (Classical.choose_spec e.property)

theorem historyVal_antitone {A : EdgePeelingAlgorithm} {ℓ : ℕ} (x : HistoryPath A ℓ) :
    Antitone (fun n => (x.val n).val) :=
  antitone_nat_of_succ_le fun n => x.property n ▸ history_subset_parent A n ℓ (x.val (n + 1))

theorem same_historyMap_prefix {A : EdgePeelingAlgorithm} {ℓ n N : ℕ} (x : HistoryPath A ℓ) (h : n ≤ N) :
    (A.explore (historyMap (x.val n)) n).Same (A.explore (historyMap (x.val N)) n) := by
  have hh : historyMap (x.val N) ∈ (x.val N).val := by
    have H := Classical.choose_spec (x.val N).property
    exact H ▸ same_refl (A.explore (historyMap (x.val N)) N)
  have ht := historyVal_antitone x h hh
  have H := Classical.choose_spec (x.val n).property
  change historyMap (x.val N) ∈ (x.val n).val at ht
  rw [← H] at ht
  exact ht

theorem historyMap_same_of_finiteHistory {A : EdgePeelingAlgorithm} {ℓ n : ℕ}
    (e : History A n ℓ) {m : BMap} [Finite m.Dart] (hp : m.perimeter = 2 * ℓ)
    (he : e = finiteHistory A n m hp) :
    (A.explore (historyMap e) n).Same (A.explore m n) := by
  change m ∈ (finiteHistory A n (historyMap e) (historyMap_perimeter e)).val
  rw [finiteHistory_historyMap, he]
  exact same_refl _

@[expose] noncomputable def historyPriorityCount {n ℓ : ℕ} (e : History wedgeAlgorithm n ℓ) (B : ℕ) : ℕ :=
  priorityCount (wedgeAlgorithm.explore (historyMap e) n) B

theorem historyPriorityCount_finiteHistory {n ℓ : ℕ} {m : BMap} [Finite m.Dart]
    (hp : m.perimeter = 2 * ℓ) (e : History wedgeAlgorithm n ℓ)
    (he : e = finiteHistory wedgeAlgorithm n m hp) (B : ℕ) :
    historyPriorityCount e B = priorityCount (wedgeAlgorithm.explore m n) B :=
  priorityCount_eq_of_same (frontier_of_reachable (perimeter_pos _) (explore_reachable _ _ _))
    (frontier_of_reachable (perimeter_pos _) (explore_reachable _ _ _))
    (historyMap_same_of_finiteHistory e hp he) B

theorem historyPriorityCount_mono {ℓ : ℕ} (x : HistoryPath wedgeAlgorithm ℓ) (B : ℕ) :
    Monotone fun n => historyPriorityCount (x.val n) B := by
  intro n N hn
  dsimp only [historyPriorityCount]
  rw [priorityCount_eq_of_same
    (frontier_of_reachable (perimeter_pos _) (explore_reachable _ _ _))
    (frontier_of_reachable (perimeter_pos _) (explore_reachable _ _ _))
    (same_historyMap_prefix x hn) B]
  exact priorityCount_explore_mono wedgeAlgorithm hn B

private theorem candidate_not_closed {m : BMap} {e : WithHoles m.toRootedMap} {k : ℕ} {d : m.Dart}
    (hd : WedgeCandidate e k d) : ¬ ClosedPriority e k := by
  rintro ⟨v, b, hv, hb, hc⟩
  obtain ⟨w, a, hw, ha, ht⟩ := hd
  have he := Encodable.encode_injective (hv.trans hw.symm)
  subst v
  have he' := Option.some.inj (hb.symm.trans ha)
  subst b
  exact vertexTarget_not_internal ht hc

/-- At every history with an eligible priority below the cutoff, the
bounded count increases within two steps with a uniform lower bound. -/
theorem historyPriorityCount_two_steps {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (ν : Measure (HistoryPath wedgeAlgorithm ℓ))
    (hlim : ∀ n e, Tendsto (fun N => boltzmannSized q ℓ N e.val) atTop (𝓝 (ν {x | x.val n = e}))) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ (n B : ℕ) (e : History wedgeAlgorithm n ℓ),
      (∃ k ≤ B, ∃ d, WedgeCandidate (wedgeAlgorithm.explore (historyMap e) n) k d) →
      ε * ν {x | x.val n = e} ≤
        ν {x | x.val n = e ∧ historyPriorityCount e B < historyPriorityCount (x.val (n + 2)) B} := by
  obtain ⟨a, ha, hqa⟩ := exists_positive_nondigon_weight hq
  obtain ⟨δ, hδ, hdiscover⟩ := exists_discovery_child_with_mass hq (by omega : 0 < a) hqa
  let C := ENNReal.ofReal (γ / 2)
  let D := ENNReal.ofReal δ
  have hC : 0 < C := ENNReal.ofReal_pos.mpr (by have := hq.2.2.1; positivity)
  have hD : 0 < D := ENNReal.ofReal_pos.mpr hδ
  refine ⟨min C (min D (C * D)), lt_min hC (lt_min hD (pos_iff_ne_zero.mpr (mul_ne_zero hC.ne' hD.ne'))), ?_⟩
  intro n B e he
  let m := historyMap e
  have hp := historyMap_perimeter e
  have hm := frontier_of_reachable (perimeter_pos m) (explore_reachable wedgeAlgorithm m n)
  have hex : ∃ k, ∃ d, WedgeCandidate (wedgeAlgorithm.explore m n) k d := by
    obtain ⟨k, _, d, hd⟩ := he
    exact ⟨k, d, hd⟩
  let k := Nat.find hex
  obtain ⟨d, hd⟩ := Nat.find_spec hex
  have hmin : ∀ j < k, ¬ ∃ d, WedgeCandidate (wedgeAlgorithm.explore m n) j d :=
    fun _ hj => Nat.find_min hex hj
  have hk : k ≤ B := by
    obtain ⟨j, hj, dj, hdj⟩ := he
    exact (Nat.find_min' hex ⟨dj, hdj⟩).trans hj
  have hn : wedgeAlgorithm.next m (wedgeAlgorithm.explore m n) = some d :=
    nextWedge_eq_some_of_minimal hd hmin
  obtain ⟨l, hl, hdl⟩ := wedgeAlgorithm.mem_hole m _ _ hn
  obtain ⟨i, hi, hli⟩ := List.getElem_of_mem hl
  let idx : Fin (wedgeAlgorithm.explore m n).holes.length := ⟨i, hi⟩
  have hli' : (wedgeAlgorithm.explore m n).holes[idx] = l := hli
  have hdl' : d ∈ (wedgeAlgorithm.explore m n).holes[idx] := hli'.symm ▸ hdl
  have hpos := hole_halfPerimeter_pos hm hl
  have hpEq : finiteHistory wedgeAlgorithm n m hp = e := finiteHistory_historyMap e
  let G : Set (HistoryPath wedgeAlgorithm ℓ) := {x | x.val n = e ∧
    historyPriorityCount e B < historyPriorityCount (x.val (n + 2)) B}
  have hLift {g : History wedgeAlgorithm (n + 1) ℓ}
      (hg : historyParent wedgeAlgorithm n ℓ g = e)
      (hstrict : historyPriorityCount e B < historyPriorityCount g B) :
      {x : HistoryPath wedgeAlgorithm ℓ | x.val (n + 1) = g} ⊆ G := by
    intro x hx
    have he' := (x.property n).symm.trans ((congrArg (historyParent wedgeAlgorithm n ℓ) hx).trans hg)
    exact ⟨he', (hx.symm ▸ hstrict).trans_le (historyPriorityCount_mono x B (Nat.le_succ (n + 1)))⟩
  by_cases hlarge : 2 ≤ (wedgeAlgorithm.explore m n).holes[idx].length / 2
  · obtain ⟨u, hfin, hu, hparent, hclosed, hmass⟩ :=
      exists_child_closing_priority hq ν hlim hp n hd hn (i := idx) hdl' hlarge
    let : Finite u.Dart := hfin
    let g := finiteHistory wedgeAlgorithm (n + 1) u hu
    have hprefix : (wedgeAlgorithm.explore m n).Same (wedgeAlgorithm.explore u n) := by
      have hh : u ∈ (finiteHistory wedgeAlgorithm n u hu).val := same_refl _
      rw [← historyParent_finiteHistory, hparent] at hh
      exact hh
    have hf := frontier_of_reachable (perimeter_pos u) (explore_reachable wedgeAlgorithm u n)
    obtain ⟨f, hf'⟩ := hprefix
    have hcand := candidate_map hf' hm.valid hd
    have hstrict : historyPriorityCount e B < historyPriorityCount g B := by
      rw [historyPriorityCount_finiteHistory _ _ hpEq.symm,
        historyPriorityCount_finiteHistory hu g rfl, priorityCount_eq_of_same hm hf ⟨f, hf'⟩ B]
      exact priorityCount_lt_of_closed wedgeAlgorithm (Nat.le_succ n) hk
        (candidate_not_closed hcand) hclosed
    rw [hpEq] at hmass hparent
    exact ((mul_le_mul' (min_le_left _ _) le_rfl).trans hmass).trans (measure_mono (hLift hparent hstrict))
  · have hev := cutRootedMap_even_perimeter hm hl
    rw [cutRootedMap_perimeter] at hev
    obtain ⟨j, hj⟩ := hev
    have htwo : (wedgeAlgorithm.explore m n).holes[idx].length = 2 := by rw [hli'] at hlarge ⊢; omega
    obtain ⟨u, hfin, hu, f, hf, i', hnext, hmem, hlen, hnew, hdeg, hparent, hmass⟩ :=
      hdiscover ν hlim hp n hn (i := idx) hdl' htwo
    let : Finite u.Dart := hfin
    let g := finiteHistory wedgeAlgorithm (n + 1) u hu
    have hfront := frontier_of_reachable (perimeter_pos u) (explore_reachable wedgeAlgorithm u n)
    have hcu := candidate_map hf hm.valid hd
    have hcmin (j : ℕ) (hj : j < k) : ¬ ∃ b, WedgeCandidate (wedgeAlgorithm.explore u n) j b := by
      rintro ⟨b, hb⟩
      obtain ⟨f', hf'⟩ := same_symm hm.valid hfront.valid ⟨f, hf⟩
      exact hmin j hj ⟨_, candidate_map hf' hfront.valid hb⟩
    have hc0 : historyPriorityCount e B = priorityCount (wedgeAlgorithm.explore u n) B :=
      (historyPriorityCount_finiteHistory hp e hpEq.symm B).trans
        (priorityCount_eq_of_same hm hfront ⟨f, hf⟩ B)
    rw [hpEq] at hmass hparent
    by_cases hread : ∀ j < k, ReadablePriority (wedgeAlgorithm.explore u (n + 1)) j →
        ReadablePriority (wedgeAlgorithm.explore u n) j
    · have hdeg' : 2 ≤ minimalPeriod u.face (across f d) := by omega
      obtain ⟨hcand, hn'⟩ := nextWedge_after_discovery hcu hcmin hmem hnew hdeg' hread
      obtain ⟨j, hjmem, hjlen⟩ := discovery_wedge_hole hmem hnew hdeg'
      have hs : wedgeAlgorithm.explore u (n + 1) = edgePeel (wedgeAlgorithm.explore u n) (across f d) := by
        rw [EdgePeelingAlgorithm.explore, hnext]
      have hbig : 2 ≤ (edgePeel (wedgeAlgorithm.explore u n) (across f d)).holes[j].length / 2 := by
        rw [hjlen, hlen, hdeg]
        omega
      let J (s : WithHoles u.toRootedMap) : Prop := ∃ j' : Fin s.holes.length,
        u.edge (u.face (across f d)) ∈ s.holes[j'] ∧ 2 ≤ s.holes[j'].length / 2
      have hh : J (edgePeel (wedgeAlgorithm.explore u n) (across f d)) := ⟨j, hjmem, hbig⟩
      obtain ⟨j', hjmem', hbig'⟩ := show J (wedgeAlgorithm.explore u (n + 1)) from hs.symm ▸ hh
      obtain ⟨v, hvfin, hv, hvparent, hvclosed, hvmass⟩ :=
        exists_child_closing_priority hq ν hlim hu (n + 1) hcand hn' hjmem' hbig'
      let : Finite v.Dart := hvfin
      let g' := finiteHistory wedgeAlgorithm (n + 2) v hv
      have hprefix : (wedgeAlgorithm.explore u (n + 1)).Same (wedgeAlgorithm.explore v (n + 1)) := by
        have hh : v ∈ (finiteHistory wedgeAlgorithm (n + 1) v hv).val := same_refl _
        rw [← historyParent_finiteHistory, hvparent] at hh
        exact hh
      obtain ⟨f', hf'⟩ := hprefix
      have hu' := frontier_of_reachable (perimeter_pos u) (explore_reachable wedgeAlgorithm u (n + 1))
      have hv' := frontier_of_reachable (perimeter_pos v) (explore_reachable wedgeAlgorithm v (n + 1))
      have hcand' := candidate_map hf' hu'.valid hcand
      have hstrict : historyPriorityCount e B < historyPriorityCount g' B := by
        rw [hc0, historyPriorityCount_finiteHistory hv g' rfl]
        apply (priorityCount_explore_mono wedgeAlgorithm (Nat.le_succ n) B).trans_lt
        rw [priorityCount_eq_of_same hu' hv' ⟨f', hf'⟩ B]
        exact priorityCount_lt_of_closed wedgeAlgorithm (Nat.le_succ (n + 1)) hk
          (candidate_not_closed hcand') hvclosed
      calc
        _ ≤ (C * D) * ν {x | x.val n = e} :=
          mul_le_mul' ((min_le_right _ _).trans (min_le_right _ _)) le_rfl
        _ ≤ ν {x | x.val (n + 2) = g'} := by
          rw [mul_assoc]
          exact (mul_le_mul' le_rfl hmass).trans hvmass
        _ ≤ ν G := measure_mono fun x hx => by
          have hg : x.val (n + 1) = g := (x.property (n + 1)).symm.trans
            ((congrArg (historyParent wedgeAlgorithm (n + 1) ℓ) hx).trans hvparent)
          exact ⟨(x.property n).symm.trans ((congrArg (historyParent wedgeAlgorithm n ℓ) hg).trans hparent),
            hx.symm ▸ hstrict⟩
    · push Not at hread
      obtain ⟨j, hj, hyes, hno⟩ := hread
      have hstrict : historyPriorityCount e B < historyPriorityCount g B := by
        rw [hc0, historyPriorityCount_finiteHistory hu g rfl]
        exact priorityCount_lt_of_readable wedgeAlgorithm (Nat.le_succ n) (hj.le.trans hk) hno hyes
      exact ((mul_le_mul' ((min_le_right _ _).trans (min_le_left _ _)) le_rfl).trans hmass).trans
        (measure_mono (hLift hparent hstrict))

end GrowthFragmentationMartingales.InfBoltzmann
