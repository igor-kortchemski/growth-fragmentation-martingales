/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.DiscoveryMass

public section

open Set Filter MeasureTheory Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.InfBoltzmann

open P63

private theorem index_lt_of_identify (A : EdgePeelingAlgorithm) (n : ℕ) {u : BMap} [Finite u.Dart]
    {j : ℕ} (hj : successorCode A n u = .identify j) :
    j < (A.explore u n).holes.flatten.length := by
  let e := A.explore u n
  cases hd : A.next u (A.explore u n) with
  | none => simp [successorCode, hd] at hj
  | some d =>
    by_cases hside : d ∈ (A.explore u n).sides
    · have hje : (A.explore u n).holes.flatten.idxOf (u.edge d) = j := by
        simpa [successorCode, hd, hside] using hj
      obtain ⟨c, hc, hdc⟩ := A.mem_hole u _ d hd
      have hh := frontier_of_reachable (perimeter_pos u) (explore_reachable A u n)
      rw [← hje]
      exact List.idxOf_lt_length_of_mem (List.mem_flatten.mpr ⟨c, hc, hh.opposite_mem hc hdc hside⟩)
    · simp [successorCode, hd, hside] at hj

private def smallCodes (K J : ℕ) : Set SuccessorCode :=
  {SuccessorCode.stop} ∪ (SuccessorCode.identify '' Iio K) ∪ (SuccessorCode.discover '' Iio J)

private theorem smallCodes_finite (K J : ℕ) : (smallCodes K J).Finite :=
  ((finite_singleton _).union ((finite_Iio K).image _)).union ((finite_Iio J).image _)

private theorem outside_small_is_discovery {K J : ℕ} {a : SuccessorCode}
    (h : a ∉ smallCodes K J) (hi : ∀ j, a = .identify j → j < K) :
    ∃ j, a = .discover (j + J) := by
  cases a with
  | stop => exact (h (by simp [smallCodes])).elim
  | identify j => exact (h (Or.inl (Or.inr ⟨j, hi j rfl, rfl⟩))).elim
  | discover j =>
    have hj : J ≤ j := le_of_not_gt (fun he => h (Or.inr ⟨j, he, rfl⟩))
    exact ⟨j - J, congrArg SuccessorCode.discover (Nat.sub_add_cancel hj).symm⟩

/-- For each fixed parent the mass of all but finitely many children is
uniformly small in the size-conditioned laws. -/
theorem history_child_coverage {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (n : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) (e : History A n ℓ)
    (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ F : Finset {f : History A (n + 1) ℓ // historyParent A n ℓ f = e}, ∀ᶠ N in atTop,
      boltzmannSized q ℓ N e.val ≤ (∑ f ∈ F, boltzmannSized q ℓ N f.val.val) + ε := by
  classical
  let T := {f : History A (n + 1) ℓ // historyParent A n ℓ f = e}
  let x := Classical.choose e.property
  let m := Quotient.out x.val
  let K := (A.explore m n).holes.flatten.length
  have hx : historyEvent A n x = e.val := Classical.choose_spec e.property
  let : Finite m.Dart := allMapClasses_out_finite x
  let Y (f : T) := Classical.choose f.val.property
  let U (f : T) := Quotient.out (Y f).val
  let code (f : T) := successorCode A n (U f)
  have hc : Injective code := child_code_injective A n ℓ e
  have hs (f : T) : (A.explore m n).Same (A.explore (U f) n) := by
    have he : historyEvent A n x = historyEvent A n (Y f) :=
      hx.trans (congrArg Subtype.val f.property).symm
    have hh : U f ∈ historyEvent A n (Y f) := same_refl _
    rw [← he] at hh
    exact hh
  have hidx (f : T) (j : ℕ) (hj : code f = .identify j) : j < K := by
    let : Finite (U f).Dart := allMapClasses_out_finite (Y f)
    have hlen := congrArg List.sum (same_perimeters (hs f))
    have hj' := index_lt_of_identify A n hj
    simpa only [K, List.length_flatten, hlen] using hj'
  obtain ⟨w, hw, hwpos, hbound⟩ := discovery_mass_bound hq A n hℓ (m := m)
  let W (j : ℕ) := ENNReal.ofReal (w j)
  have ht : (∑' j, W j) ≠ ∞ := by
    change (∑' j, ((w j).toNNReal : ℝ≥0∞)) ≠ ∞
    apply ENNReal.tsum_coe_ne_top_iff_summable.mpr
    apply NNReal.summable_coe.mp
    simpa only [Real.coe_toNNReal _ (hwpos _)] using hw
  obtain ⟨J, hJ⟩ := ((ENNReal.tendsto_sum_nat_add W ht).eventually_lt_const
    (show (0 : ℝ≥0∞) < ε from ENNReal.coe_pos.mpr hε)).exists
  let F : Finset T := ((smallCodes_finite K J).preimage hc.injOn).toFinset
  let R := {f : T // f ∉ F}
  have hr (f : R) : ∃ j, code f.val = .discover (j + J) := by
    apply outside_small_is_discovery _ (hidx f.val)
    intro h
    exact f.property (by simpa only [F, Set.Finite.mem_toFinset, mem_preimage] using h)
  let i (f : R) := Classical.choose (hr f)
  have hi (f : R) : code f.val = .discover (i f + J) := Classical.choose_spec (hr f)
  have hii : Injective i := by
    intro f g h
    apply Subtype.ext
    apply hc
    rw [hi, hi, h]
  refine ⟨F, ?_⟩
  filter_upwards [hbound] with N hN
  have htail : (∑' f : R, boltzmannSized q ℓ N f.val.val.val) ≤ ε := by
    calc
      _ ≤ ∑' f : R, W (i f + J) := by
        apply ENNReal.tsum_le_tsum
        intro f
        let : Finite (U f.val).Dart := allMapClasses_out_finite (Y f.val)
        obtain ⟨N', hN'⟩ := mem_iUnion.mp (Y f.val).property
        let y : mapClasses ℓ N' := ⟨(Y f.val).val, hN'⟩
        have hp : (U f.val).perimeter = 2 * ℓ := (P61.mapClass_out_constraints y).2.1
        have hf : historyEvent A (n + 1) (Y f.val) = f.val.val.val :=
          Classical.choose_spec f.val.val.property
        have hb := hN (U f.val) hp (hs f.val) _ (hi f)
        have hfinite : boltzmannSized q ℓ N f.val.val.val ≠ ∞ :=
          ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono (subset_univ _)).trans
            (boltzmannSized_univ_le_one q ℓ N))
        rw [← hf] at hfinite ⊢
        exact (ENNReal.ofReal_toReal hfinite).symm.trans_le (ENNReal.ofReal_le_ofReal hb)
      _ ≤ ∑' j, W (j + J) := ENNReal.tsum_comp_le_tsum_of_injective hii (fun j => W (j + J))
      _ ≤ ε := hJ.le
  rw [boltzmannSized_history_children A q n ℓ N e, ← ENNReal.sum_add_tsum_compl F]
  exact add_le_add_right htail _

/-- Every level of the coherent exploration histories has normalized
limits, by induction using discovery tightness. -/
theorem exists_normalized_history_limits {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∃ p : ∀ n, History A n ℓ → ℝ≥0∞, (∀ n, ∑' e, p n e = 1) ∧ ∀ n e,
      Tendsto (fun N => boltzmannSized q ℓ N e.val) atTop (𝓝 (p n e)) := by
  choose p hp using fun n => exists_history_limits hq A n ℓ
  refine ⟨p, ?_, hp⟩
  intro n
  induction n with
  | zero =>
    have he (e : History A 0 ℓ) : p 0 e = 1 :=
      tendsto_nhds_unique (hp 0 e) (tendsto_initial_history hq A e)
    simp_rw [he]
    exact initial_history_normalized hq A hℓ
  | succ n ih =>
    exact history_normalization_step (p n) (p (n + 1)) ih (hp n) (hp (n + 1))
      (history_child_coverage hq A n hℓ)

end GrowthFragmentationMartingales.InfBoltzmann
