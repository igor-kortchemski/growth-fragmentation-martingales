/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.DaughterChain

public section

open MeasureTheory Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

open T68

theorem daughterPerim_eq_of_finiteIso {m u : BMap} [Finite m.Dart] (h : m.Iso u)
    (birth slot i : ℕ) : daughterPerim u birth slot i = daughterPerim m birth slot i := by
  let : Finite u.Dart := Finite.of_equiv m.Dart h.choose
  by_cases hm : ∃ n, DaughterOwnHit m birth slot i (daughterHalfPerim m birth slot n) n
  · obtain ⟨n,hn⟩ := hm
    exact (hn.transfer (explore_same_of_finiteIso layerAlgorithm h _)).perim_eq.trans hn.perim_eq.symm
  · have hu : ¬ ∃ n, DaughterOwnHit u birth slot i (daughterHalfPerim u birth slot n) n := by
      rintro ⟨n,hn⟩
      have V (v : BMap) := valid_of_edgeReachable (perimeter_pos v)
        (explore_reachable layerAlgorithm v (birth+n))
      have ht := hn.transfer (same_symm (V m) (V u) (explore_same_of_finiteIso layerAlgorithm h _))
      exact hm ⟨n,ht.1,ht.2.1,rfl⟩
    rw [daughterPerim,dite_eq_right hu,daughterPerim,dite_eq_right hm]

theorem aemeasurable_daughterPerim {q : ℕ → ℝ≥0} (ℓ birth slot i : ℕ) :
    AEMeasurable (fun m => daughterPerim m birth slot i) (boltzmannLaw q ℓ) := by
  let rep (x : allMapClasses ℓ) := Quotient.out x.val
  let S := ⋃ x : allMapClasses ℓ, {m : BMap | (rep x).Iso m}
  let : Countable (allMapClasses ℓ) := countable_allMapClasses ℓ
  have hm (x : allMapClasses ℓ) : MeasurableSet {m : BMap | (rep x).Iso m} := by
    let : Finite (rep x).Dart := allMapClasses_out_finite x
    exact measurable_finiteIsoClass (rep x)
  let Y (m : BMap) := if m ∈ S then daughterPerim m birth slot i else 0
  have hY : Measurable Y := by
    apply measurable_to_countable' (fun k => ?_)
    let J := {x : allMapClasses ℓ // daughterPerim (rep x) birth slot i = k}
    have he : Y ⁻¹' {k} = (⋃ x : J, {m : BMap | (rep x.val).Iso m}) ∪
        if k = 0 then Sᶜ else ∅ := by
      ext m
      by_cases hs : m ∈ S
      · have hh : ∃ x : allMapClasses ℓ, (rep x).Iso m := mem_iUnion.mp hs
        constructor
        · intro hy
          obtain ⟨x, hx⟩ := hh
          let : Finite (rep x).Dart := allMapClasses_out_finite x
          have hk : daughterPerim m birth slot i = k := by simpa [Y, hs] using hy
          exact Or.inl (mem_iUnion.mpr ⟨⟨x, (daughterPerim_eq_of_finiteIso hx birth slot i).symm.trans hk⟩, hx⟩)
        · intro hy
          rcases hy with hy | hy
          · obtain ⟨x, hx⟩ := mem_iUnion.mp hy
            let : Finite (rep x.val).Dart := allMapClasses_out_finite x.val
            simpa [Y, hs] using (daughterPerim_eq_of_finiteIso hx birth slot i).trans x.property
          · by_cases hk : k = 0 <;> simp [hk, hs] at hy
      · have hn : m ∉ ⋃ x : J, {m : BMap | (rep x.val).Iso m} := by
          intro h
          obtain ⟨x, hx⟩ := mem_iUnion.mp h
          exact hs (mem_iUnion.mpr ⟨x.val, hx⟩)
        by_cases hk : k = 0 <;> simp [Y, hs, hk, hn, eq_comm]
    rw [he]
    exact (MeasurableSet.iUnion fun x : J => hm x.val).union
      (by split; exact (MeasurableSet.iUnion hm).compl; exact MeasurableSet.empty)
  exact ⟨Y, hY, (GrowthFragmentationMartingales.P64.ae_exists_positive_class q ℓ).mono
    fun m ⟨x, _, hx⟩ => (ite_eq_left (show m ∈ S from mem_iUnion.mpr ⟨x, hx⟩)).symm⟩

private theorem daughterOwnHit_pos {m : BMap} [Finite m.Dart] {birth slot i p n : ℕ}
    (h : DaughterOwnHit m birth slot i p n) : 0 < p := by
  obtain ⟨b,d,hb,_,_⟩ := h.2.1
  have H := hole_halfPerimeter_pos (frontier_of_reachable (perimeter_pos m)
    (explore_reachable layerAlgorithm m (birth+n))) (daughterAt_mem _ _ _ _ _ hb)
  have he := h.2.2
  rw [hb,Option.map_some,Option.getD_some] at he
  exact he ▸ H

private theorem daughterPerim_succ_zero {m : BMap} [Finite m.Dart] {birth slot i : ℕ}
    (h : daughterPerim m birth slot i = 0) : daughterPerim m birth slot (i+1) = 0 := by
  by_contra hn
  have hex : ∃ n, DaughterOwnHit m birth slot (i+1) (daughterHalfPerim m birth slot n) n := by
    by_contra he
    exact hn (by rw [daughterPerim,dite_eq_right he])
  obtain ⟨n,hn'⟩ := hex
  obtain ⟨j,_,hj⟩ := exists_daughterOwnHit_before (show i < daughterPeels m birth slot n by
    rw [hn'.1]; exact Nat.lt_succ_self _)
  exact (daughterOwnHit_pos hj).ne' (hj.perim_eq.symm.trans h)

private theorem exists_ownHit_of_perim_ne_zero {m : BMap} {birth slot i : ℕ}
    (h : daughterPerim m birth slot i ≠ 0) :
    ∃ n, DaughterOwnHit m birth slot i (daughterPerim m birth slot i) n := by
  have hex : ∃ n, DaughterOwnHit m birth slot i (daughterHalfPerim m birth slot n) n := by
    by_contra hn
    exact h (by rw [daughterPerim,dite_eq_right hn])
  obtain ⟨n,hn⟩ := hex
  exact ⟨n,hn.perim_eq.symm ▸ hn⟩

/-- At every finite birth history the descendant's own-clock perimeter has
the largest-cell transition, including absorption. -/
theorem measure_ordinary_daughter_prefix_le
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {m : BMap} [Finite m.Dart] (ℓ birth slot i : ℕ) (x : ℕ → ℕ) (y : ℕ) :
    let E := {u | (layerAlgorithm.explore m birth).Same (layerAlgorithm.explore u birth)}
    boltzmannLaw q ℓ {u | (u ∈ E ∧ ∀ j ≤ i, daughterPerim u birth slot j = x j) ∧
        daughterPerim u birth slot (i+1) = y} ≤
      boltzmannLaw q ℓ {u | u ∈ E ∧ ∀ j ≤ i, daughterPerim u birth slot j = x j} *
        P66.perimeterAtom .largest q γ (x i) y := by
  let A := layerAlgorithm
  let μ := boltzmannLaw q ℓ
  let S := {u | (A.explore m birth).Same (A.explore u birth) ∧
    ∀ j ≤ i, daughterPerim u birth slot j = x j}
  let B := {u | u ∈ S ∧ daughterPerim u birth slot (i+1) = y}
  change μ B ≤ μ S * _
  by_cases hp : x i = 0
  · by_cases hy : y = 0
    · simpa [P66.perimeterAtom,hp,hy] using
        (measure_mono (fun _ h => h.1 : B ⊆ S) : μ B ≤ μ S)
    · have h0 : B ≤ᵐ[μ] (∅ : Set BMap) := by
        filter_upwards [P64.ae_finiteDart_boltzmannLaw q ℓ] with u hu hb
        let : Finite u.Dart := hu
        exact (hy (hb.2.symm.trans (daughterPerim_succ_zero ((hb.1.2 i le_rfl).trans hp)))).elim
      exact (measure_mono_ae h0).trans (by rw [measure_empty]; exact zero_le)
  · have hS {v u : BMap} [Finite v.Dart] {n : ℕ} (hh : DaughterOwnHit v birth slot i (x i) n)
        (he : (A.explore v (birth+n)).Same (A.explore u (birth+n))) : v ∈ S ↔ u ∈ S := by
      obtain ⟨f,hf⟩ := he
      have hpre : (A.explore v birth).Same (A.explore u birth) :=
        ⟨f,finite_history_prefix_iso A (by omega) hf⟩
      have V (v : BMap) := valid_of_edgeReachable (perimeter_pos v) (explore_reachable A v birth)
      exact ⟨fun h => ⟨same_trans (V m) h.1 hpre,fun j hj =>
        (daughterPerim_prefix_eq_of_ownHit ⟨f,hf⟩ hh hj).symm.trans (h.2 j hj)⟩,
        fun h => ⟨same_trans (V m) h.1 (same_symm (V v) (V u) hpre),fun j hj =>
          (daughterPerim_prefix_eq_of_ownHit ⟨f,hf⟩ hh hj).trans (h.2 j hj)⟩⟩
    have H := measure_ordinary_daughter_ownHit_transition_le hq ℓ birth slot i
      (Nat.pos_of_ne_zero hp) y S hS
    have hsub : {u | u ∈ S ∧ ∃ n, DaughterOwnHit u birth slot i (x i) n} ⊆ S :=
      fun _ h => h.1
    refine (measure_mono_ae ?_).trans (H.trans (mul_le_mul' (measure_mono hsub) le_rfl))
    filter_upwards [P64.ae_finiteDart_boltzmannLaw q ℓ] with u hu hb
    let : Finite u.Dart := hu
    obtain ⟨n,hn⟩ := exists_ownHit_of_perim_ne_zero (show daughterPerim u birth slot i ≠ 0 by
      rw [hb.1.2 i le_rfl]; exact hp)
    rw [hb.1.2 i le_rfl] at hn
    exact ⟨hb.1,n,hn,(daughterPerim_succ_of_ownHit (finite_hasFiniteApproximants u) hn).symm.trans hb.2⟩

end GrowthFragmentationMartingales.T68W
