/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.HistoryPath

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.UIPT
open PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.InfBoltzmann

open P63

/-- At time `n` the exploration has glued the radius-`r` ball and that
ball displays the faces of the radius-`s` neighborhood. -/
@[expose] def HistoryClosesWindow {A : EdgePeelingAlgorithm} {n ℓ : ℕ} (s r : ℕ)
    (e : History A n ℓ) : Prop :=
  ∃ x : allMapClasses ℓ, historyEvent A n x = e.val ∧
    (∀ d ∈ near (Quotient.out x.val).toRootedMap r, IsGlued (A.explore (Quotient.out x.val) n) d) ∧
    (∀ d ∈ near (Quotient.out x.val).toRootedMap s, FaceVisible (Quotient.out x.val).toRootedMap r d)

/-- A certified window remains certified in every later history. -/
theorem historyClosesWindow_succ {A : EdgePeelingAlgorithm} {n ℓ s r : ℕ}
    (hs : s ≤ r) {e : History A (n + 1) ℓ}
    (h : HistoryClosesWindow s r (historyParent A n ℓ e)) :
    HistoryClosesWindow s r e := by
  obtain ⟨x, hx, hg, hv⟩ := h
  let y := Classical.choose e.property
  have hy : historyEvent A (n + 1) y = e.val := Classical.choose_spec e.property
  let m := Quotient.out x.val
  let u := Quotient.out y.val
  let : Finite m.Dart := allMapClasses_out_finite x
  let : Finite u.Dart := allMapClasses_out_finite y
  have hsame : (A.explore m n).Same (A.explore u n) := by
    have hm : u ∈ (historyParent A n ℓ e).val := same_refl _
    rw [← hx] at hm
    exact hm
  have he := explore_reachable A m n
  have he' := explore_reachable A u n
  have hs' := agreeUpTo_of_glued_neighborhood he r hg hsame
  refine ⟨y, hy, fun d hd => ?_, visible_neighborhood_of_agree hs hs' hv⟩
  exact explore_isGlued_mono (perimeter_pos u) A (Nat.le_succ n) d
    (glued_neighborhood_of_same he he' hg hsame d hd)

private def closedWindowEvent (A : EdgePeelingAlgorithm) (ℓ s r n : ℕ) :
    Set (HistoryPath A ℓ) := {x | HistoryClosesWindow s r (x.val n)}

private theorem closedWindowEvent_mono (A : EdgePeelingAlgorithm) (ℓ : ℕ)
    {s r : ℕ} (hs : s ≤ r) : Monotone (closedWindowEvent A ℓ s r) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  exact historyClosesWindow_succ hs (x.property n ▸ hx)

/-- Hitting sufficiently large certified windows in the projective law
implies the finite-experiment coverage estimate. -/
theorem gluedWindowCoverage_of_history_hitting {q : ℕ → ℝ≥0}
    {A : EdgePeelingAlgorithm} {ℓ : ℕ} (ν : Measure (HistoryPath A ℓ))
    [IsProbabilityMeasure ν]
    (hlim : ∀ n e, Tendsto (fun N => boltzmannSized q ℓ N e.val) atTop (𝓝 (ν {x | x.val n = e})))
    (hhit : ∀ s (a : ℝ≥0∞), a < 1 → ∃ r ≥ s,
      a < ν {x | ∃ n, HistoryClosesWindow s r (x.val n)}) :
    GluedWindowCoverage q ℓ A := by
  classical
  intro s ε hε
  let a := ENNReal.ofReal (max 0 (1 - ε))
  have ha : a < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (max_lt (by norm_num) (by linarith))
  obtain ⟨r, hr, hm⟩ := hhit s a ha
  have hu : (⋃ n, closedWindowEvent A ℓ s r n) = {x | ∃ n, HistoryClosesWindow s r (x.val n)} := by
    ext x
    simp [closedWindowEvent]
  have ht := tendsto_measure_iUnion_atTop (μ := ν) (closedWindowEvent_mono A ℓ hr)
  rw [hu] at ht
  obtain ⟨n, hn⟩ := (ht.eventually_const_lt hm).exists
  change a < ν (closedWindowEvent A ℓ s r n) at hn
  let T := {e : History A n ℓ | HistoryClosesWindow s r e}
  let E (e : History A n ℓ) : Set (HistoryPath A ℓ) := {x | x.val n = e}
  have hh : closedWindowEvent A ℓ s r n = ⋃ e : T, E e.val := by
    ext x
    simp only [closedWindowEvent, mem_ofPred_eq, mem_iUnion, E]
    exact ⟨fun h => ⟨⟨x.val n, h⟩, rfl⟩, fun ⟨e, he⟩ => he.symm ▸ e.property⟩
  have hd : Pairwise fun i j : T => Disjoint (E i.val) (E j.val) :=
    fun i j hij => Set.disjoint_left.mpr fun _ hi hj => hij (Subtype.ext (hi.symm.trans hj))
  have hme (e : History A n ℓ) : MeasurableSet (E e) :=
    ((measurable_pi_apply n).comp measurable_subtype_coe) (measurableSet_singleton _)
  rw [hh, measure_iUnion hd (fun e => hme e.val), ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] at hn
  obtain ⟨G, hG⟩ := hn
  let F : Finset (History A n ℓ) := G.map ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨n, r, hr, F, ?_, ?_⟩
  · intro e he
    obtain ⟨f, _, rfl⟩ := Finset.mem_map.mp he
    exact f.property
  have hF : a < ∑ e ∈ F, ν (E e) := by simpa [F] using hG
  have htF := tendsto_finsetSum F (fun e _ => hlim n e)
  filter_upwards [htF.eventually_const_lt hF] with N hN
  let μ := boltzmannSized q ℓ N
  have heq : μ (historyUnion F) = ∑ e ∈ F, μ e.val :=
    measure_biUnion_finset (fun i _ j _ hij => history_pairwise_disjoint A n ℓ hij)
      (fun e _ => measurableSet_history A n ℓ e)
  have hfin : μ (historyUnion F) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono (subset_univ _)).trans
      (boltzmannSized_univ_le_one q ℓ N))
  rw [← heq] at hN
  exact (le_max_right 0 (1 - ε)).trans_lt
    ((ENNReal.ofReal_lt_iff_lt_toReal (le_max_left _ _) hfin).mp hN)

/-- The outstanding probabilistic estimate can be stated entirely for
the normalized exploration path law. -/
theorem exists_infiniteBoltzmann_of_history_hitting {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {A : EdgePeelingAlgorithm} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (ν : Measure (HistoryPath A ℓ)) [IsProbabilityMeasure ν]
    (hlim : ∀ n e, Tendsto (fun N => boltzmannSized q ℓ N e.val) atTop (𝓝 (ν {x | x.val n = e})))
    (hhit : ∀ s (a : ℝ≥0∞), a < 1 → ∃ r ≥ s,
      a < ν {x | ∃ n, HistoryClosesWindow s r (x.val n)}) :
    ∃ μ : Measure BMap, IsInfiniteBoltzmann q ℓ μ := by
  have hex : Nonempty (allMapClasses ℓ) := by
    by_contra hn
    let : IsEmpty (allMapClasses ℓ) := not_nonempty_iff.mp hn
    have hp := partWfull_pos hq hℓ
    rw [partWfull_eq_tsum q hℓ, tsum_empty] at hp
    exact (lt_irrefl _ hp)
  obtain ⟨m⟩ := hex
  let : Nonempty BMap := ⟨Quotient.out m.val⟩
  exact exists_infiniteBoltzmann_of_glued_window_coverage hq A
    (gluedWindowCoverage_of_history_hitting ν hlim hhit)

end GrowthFragmentationMartingales.InfBoltzmann
