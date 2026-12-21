/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.WedgeDrift

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped Classical ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.InfBoltzmann

open P63

@[expose] def Eligible {n ℓ : ℕ} (e : History wedgeAlgorithm n ℓ) (B : ℕ) : Prop :=
  ∃ k ≤ B, ∃ d, WedgeCandidate (wedgeAlgorithm.explore (historyMap e) n) k d

private theorem measurable_history_eval {ℓ : ℕ} (n : ℕ) :
    Measurable (fun x : HistoryPath wedgeAlgorithm ℓ => x.val n) :=
  (measurable_pi_apply n).comp measurable_subtype_coe

/-- Bounded increasing integer counts stabilize on each path. The
uniform two-step gain bound then forces the mass of eligible paths at
time n to tend to zero. -/
theorem ae_eventually_no_eligible {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (ν : Measure (HistoryPath wedgeAlgorithm ℓ)) [IsProbabilityMeasure ν]
    (hlim : ∀ n e, Tendsto (fun N => boltzmannSized q ℓ N e.val) atTop (𝓝 (ν {x | x.val n = e}))) :
    ∀ᵐ x ∂ν, ∀ B t : ℕ, ∃ n ≥ t, ¬ Eligible (x.val n) B := by
  obtain ⟨ε, hε, hstep⟩ := historyPriorityCount_two_steps hq ν hlim
  rw [ae_all_iff]
  intro B
  rw [ae_all_iff]
  intro t
  let Ω := HistoryPath wedgeAlgorithm ℓ
  let score (n : ℕ) (x : Ω) := historyPriorityCount (x.val n) B
  let gain (n : ℕ) : Set Ω := {x | score n x < score (n + 2) x}
  let bad (n : ℕ) : Set Ω := {x | Eligible (x.val n) B}
  have hmScore (n : ℕ) : Measurable (score n) :=
    (show Measurable (fun e : History wedgeAlgorithm n ℓ => historyPriorityCount e B) from
      fun _ _ => MeasurableSpace.measurableSet_top).comp (measurable_history_eval n)
  have hmGain (n : ℕ) : MeasurableSet (gain n) := measurableSet_lt (hmScore n) (hmScore (n + 2))
  have hbound (n : ℕ) : ε * ν (bad n) ≤ ν (gain n) := by
    let I := {e : History wedgeAlgorithm n ℓ // Eligible e B}
    let C (e : I) : Set Ω := {x | x.val n = e.val}
    let G (e : I) : Set Ω := {x | x.val n = e.val ∧ historyPriorityCount e.val B < score (n + 2) x}
    have hC (e : I) : MeasurableSet (C e) := (measurable_history_eval n) (measurableSet_singleton _)
    have hge (e : I) : G e = C e ∩ gain n := by
      ext x
      change (_ ∧ _) ↔ (_ ∧ score n x < score (n + 2) x)
      constructor
      · rintro ⟨hx, hh⟩
        exact ⟨hx, by simpa only [score, hx] using hh⟩
      · rintro ⟨hx, hh⟩
        change x.val n = e.val at hx
        exact ⟨hx, by simpa only [score, hx] using hh⟩
    have hd : Pairwise (fun i j => Disjoint (C i) (C j)) := by
      intro i j hij
      exact Set.disjoint_left.mpr fun x (hi : x.val n = i.val) (hj : x.val n = j.val) =>
        hij (Subtype.ext (hi.symm.trans hj))
    have hg : Pairwise (fun i j => Disjoint (G i) (G j)) := by
      intro i j hij
      exact (hd hij).mono (fun _ hx => hx.1) (fun _ hx => hx.1)
    have hbad : bad n = ⋃ e, C e := by
      ext x
      refine ⟨fun hx => mem_iUnion.mpr ⟨⟨x.val n, hx⟩, rfl⟩, ?_⟩
      intro hx
      obtain ⟨e, he⟩ := mem_iUnion.mp hx
      change x.val n = e.val at he
      change Eligible (x.val n) B
      exact he.symm ▸ e.property
    rw [hbad, measure_iUnion hd hC, ← ENNReal.tsum_mul_left]
    calc
      _ ≤ ∑' e : I, ν (G e) := ENNReal.tsum_le_tsum fun e => hstep n B e.val e.property
      _ = ν (⋃ e, G e) := (measure_iUnion hg fun e => (hge e).symm ▸ (hC e).inter (hmGain n)).symm
      _ ≤ ν (gain n) := measure_mono (iUnion_subset fun e => (hge e).symm ▸ inter_subset_right)
  let tailGain (n : ℕ) : Set Ω := ⋃ N ≥ n, gain N
  have htMeas (n : ℕ) : MeasurableSet (tailGain n) :=
    MeasurableSet.iUnion fun N => MeasurableSet.iUnion fun _ : N ≥ n => hmGain N
  have htAnti : Antitone tailGain := by
    intro n N h x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    obtain ⟨hNj, hj⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨h.trans hNj, hj⟩⟩
  have htEmpty : (⋂ n, tailGain n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    let S := (Finset.range (2 * (B + 1) + 1)).filter (fun k => ∃ n, score n x = k)
    have hmem (n : ℕ) : score n x ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (show score n x ≤ _ from priorityCount_le _ _)), n, rfl⟩
    obtain ⟨n, hn⟩ := (Finset.mem_filter.mp (Finset.max'_mem S ⟨_, hmem 0⟩)).2
    obtain ⟨j, hj⟩ := mem_iUnion.mp (mem_iInter.mp hx n)
    obtain ⟨hnj, hj⟩ := mem_iUnion.mp hj
    have hle := Finset.le_max' S _ (hmem (j + 2))
    have hm := historyPriorityCount_mono x B hnj
    exact (not_lt_of_ge (hle.trans (hn ▸ hm))) hj
  have ht : Tendsto (fun n => ν (tailGain n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, htEmpty, measure_empty] using
      (tendsto_measure_iInter_atTop (fun n => (htMeas n).nullMeasurableSet) htAnti
        ⟨0, measure_ne_top ν _⟩)
  apply ae_iff.mpr
  let fail : Set Ω := {x | ¬ ∃ n ≥ t, ¬ Eligible (x.val n) B}
  change ν fail = 0
  have hle : ∀ᶠ n in atTop, ε * ν fail ≤ ν (tailGain n) := by
    filter_upwards [eventually_ge_atTop t] with n hn
    have hs : fail ⊆ bad n := fun x hx => by
      by_contra hno
      exact hx ⟨n, hn, hno⟩
    exact ((mul_le_mul' le_rfl (measure_mono hs)).trans (hbound n)).trans
      (measure_mono fun x hx => mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨le_rfl, hx⟩⟩)
  exact (mul_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds ht hle) bot_le)).resolve_left hε.ne'

theorem readWord_append {m : BMap} (e : WithHoles m.toRootedMap) (w v : List Bool) (a : m.Dart) :
    readWord e (w ++ v) a = (readWord e w a).bind (readWord e v) := by
  induction w generalizing a with
  | nil => rfl
  | cons x w ih =>
    cases x
    · exact ih _
    · by_cases h : m.edge a ∈ e.holes.flatten
      · simp only [List.cons_append, readWord, ite_eq_left h]
        rfl
      · simpa only [List.cons_append, readWord, ite_eq_right h] using ih (m.edge a)

theorem closedPriority_history_mono {ℓ n N : ℕ} (x : HistoryPath wedgeAlgorithm ℓ) (hn : n ≤ N)
    {k : ℕ} (hk : ClosedPriority (wedgeAlgorithm.explore (historyMap (x.val n)) n) k) :
    ClosedPriority (wedgeAlgorithm.explore (historyMap (x.val N)) N) k := by
  have he := frontier_of_reachable (perimeter_pos (historyMap (x.val n))) (explore_reachable wedgeAlgorithm _ n)
  have hs := frontier_of_reachable (perimeter_pos (historyMap (x.val N))) (explore_reachable wedgeAlgorithm _ n)
  exact closedPriority_explore_mono wedgeAlgorithm hn
    (closedPriority_of_same he hs (same_historyMap_prefix x hn) hk)

theorem closedPriority_readWord {m : BMap} {e : WithHoles m.toRootedMap} {w : List Bool}
    (h : ClosedPriority e (Encodable.encode w)) :
    ∃ a : m.Dart, readWord e w (m.edge m.root) = some a ∧ m.origin a ∈ internalVertexSet e := by
  obtain ⟨v, a, hv, ha, hc⟩ := h
  have he := Encodable.encode_injective hv
  subst v
  exact ⟨a, ha, hc⟩

/-- Almost surely every finite word becomes readable and its vertex
rotation is eventually glued. -/
theorem ae_all_words_closed {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (ν : Measure (HistoryPath wedgeAlgorithm ℓ)) [IsProbabilityMeasure ν]
    (hlim : ∀ n e, Tendsto (fun N => boltzmannSized q ℓ N e.val) atTop (𝓝 (ν {x | x.val n = e}))) :
    ∀ᵐ x ∂ν, ∀ w : List Bool, ∃ n,
      ClosedPriority (wedgeAlgorithm.explore (historyMap (x.val n)) n) (Encodable.encode w) := by
  filter_upwards [ae_eventually_no_eligible hq ν hlim] with x hx
  have close (w : List Bool) (t : ℕ)
      (ht : ReadablePriority (wedgeAlgorithm.explore (historyMap (x.val t)) t) (Encodable.encode w)) :
      ∃ n, ClosedPriority (wedgeAlgorithm.explore (historyMap (x.val n)) n) (Encodable.encode w) := by
    obtain ⟨n, hn, hno⟩ := hx (Encodable.encode w) t
    let m := historyMap (x.val n)
    have hs := frontier_of_reachable (perimeter_pos m) (explore_reachable wedgeAlgorithm m n)
    have h₀ := valid_of_edgeReachable (perimeter_pos (historyMap (x.val t))) (explore_reachable wedgeAlgorithm _ t)
    have hr := readablePriority_explore_mono wedgeAlgorithm hn
      (readablePriority_of_same h₀ (same_historyMap_prefix x hn) ht)
    obtain ⟨v, a, hv, ha⟩ := hr
    refine ⟨n, v, a, hv, ha, ?_⟩
    by_contra hnc
    obtain ⟨d, hd⟩ := exists_vertexTarget hs (readWord_side hs.valid v hs.valid.root_side ha) hnc
    exact hno ⟨_, le_rfl, d, v, a, hv, ha, hd⟩
  intro w
  induction w using List.reverseRecOn with
  | nil => exact close [] 0 ⟨[], _, rfl, rfl⟩
  | append_singleton w b ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨a, ha, hc⟩ := closedPriority_readWord hn
    apply close (w ++ [b]) n
    cases b
    · exact ⟨w ++ [false], (historyMap (x.val n)).face a, rfl, by rw [readWord_append, ha]; rfl⟩
    · refine ⟨w ++ [true], (historyMap (x.val n)).edge a, rfl, ?_⟩
      rw [readWord_append, ha]
      simp only [Option.bind, readWord, ite_eq_right ((internalVertexSet_iff_glued.mp hc) a rfl).2.2]

end GrowthFragmentationMartingales.InfBoltzmann
