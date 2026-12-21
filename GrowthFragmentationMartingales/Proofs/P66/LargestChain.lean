/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.ContinuationCover
public import GrowthFragmentationMartingales.Proofs.P66.ChainBridge
public import GrowthFragmentationMartingales.Proofs.P64.Limit

public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.P66

/-- Under the ordinary law, the watched perimeter satisfies the kernel
bound on each continuation of a full perimeter prefix. -/
theorem perimLargest_prefix_le {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive) (ℓ i : ℕ) (x : ℕ → ℕ) (k : ℕ) :
    boltzmannLaw q ℓ {u : BMap | (∀ r ≤ i, A.perimLargest u r = x r) ∧ A.perimLargest u (i + 1) = k} ≤
      boltzmannLaw q ℓ {u : BMap | ∀ r ≤ i, A.perimLargest u r = x r} *
        perimeterAtom .largest q γ (x i) k := by
  let μ := boltzmannLaw q ℓ
  let H := {u : BMap | ∀ r ≤ i, A.perimLargest u r = x r}
  let B := {u : BMap | u ∈ H ∧ A.perimLargest u (i + 1) = k}
  change μ B ≤ μ H * _
  have hfinite := GrowthFragmentationMartingales.P64.ae_finiteDart_perimeter_boltzmannLaw q ℓ
  by_cases hp : x i = 0
  · have hzero : ∀ᵐ u ∂μ, u ∈ B → k = 0 := by
      filter_upwards [hfinite] with u hu hb
      let : Finite u.Dart := hu.1
      have hz := hb.1 i le_rfl
      rw [hp] at hz
      have hnone : (A.distSeq u EdgePeelingAlgorithm.pickLargest i).2 = none := by
        cases hh : A.distSeq u EdgePeelingAlgorithm.pickLargest i with
        | mk r o =>
          cases o with
          | none => rfl
          | some cy =>
            have hc := distSeq_some_mem_holes A u _ (fun h => List.mem_of_find?_eq_some h) i hh
            have hfront := frontier_of_reachable (perimeter_pos u) (explore_reachable A u r)
            have hpos := hole_halfPerimeter_pos hfront hc
            simp only [EdgePeelingAlgorithm.perimLargest, EdgePeelingAlgorithm.distHalfPerim, hh,
              Option.map_some, Option.getD_some] at hz
            omega
      have hnext := distSeq_none_of_le A u EdgePeelingAlgorithm.pickLargest (Nat.le_succ i) hnone
      have hn : A.perimLargest u (i + 1) = 0 := by
        simp [EdgePeelingAlgorithm.perimLargest, EdgePeelingAlgorithm.distHalfPerim, hnext]
      exact hb.2.symm.trans hn
    by_cases hk : k = 0
    · simpa [perimeterAtom, hp, hk] using (measure_mono (fun _ hw => hw.1 : B ⊆ H))
    · have he : B ≤ᵐ[μ] (∅ : Set BMap) :=
        hzero.mono fun _ h hB => (hk (h hB)).elim
      exact (measure_mono_ae he).trans (by rw [measure_empty]; exact zero_le)
  · let cls (v : allMapClasses ℓ) := Quotient.out v.val
    let J := {a : ℕ × allMapClasses ℓ // cls a.2 ∈ H ∧ Nonempty (LargestPeel A (cls a.2) i a.1)}
    let E (a : J) := {u : BMap | (A.explore (cls a.val.2) a.val.1).Same (A.explore u a.val.1)}
    let : Countable (allMapClasses ℓ) := countable_allMapClasses ℓ
    have hc (v : allMapClasses ℓ) : Finite (cls v).Dart := allMapClasses_out_finite v
    have hv (u : BMap) (j : ℕ) := valid_of_edgeReachable (perimeter_pos u) (explore_reachable A u j)
    have hsub (a : J) : E a ⊆ H := by
      intro u hu
      let : Finite (cls a.val.2).Dart := hc _
      obtain ⟨f, hf⟩ := hu
      obtain ⟨T⟩ := a.2.2
      exact fun r hr => (T.perim_prefix_eq hA hf hr).trans (a.2.1 r hr)
    refine measure_le_mul_of_continuation_cover E (fun a => ?_) (fun a b => ?_) hsub ?_ (fun a => ?_)
    · let : Finite (cls a.val.2).Dart := hc _
      exact ((A.filtration.le _) _ (GrowthFragmentationMartingales.P64.measurableSet_filtration_explore
        A (cls a.val.2) a.val.1)).nullMeasurableSet
    · by_cases hab : Disjoint (E a) (E b)
      · exact Or.inr hab
      · obtain ⟨u, h₁, h₂⟩ := not_disjoint_iff.mp hab
        let : Finite (cls a.val.2).Dart := hc _
        let : Finite (cls b.val.2).Dart := hc _
        obtain ⟨T⟩ := a.2.2
        obtain ⟨T'⟩ := b.2.2
        have htime := (T.transport hA h₁.choose_spec).time_eq (T'.transport hA h₂.choose_spec)
        obtain ⟨⟨j, v⟩, _⟩ := a
        obtain ⟨⟨j', v'⟩, _⟩ := b
        change j = j' at htime
        subst j'
        have h₁' := same_symm (hv _ j) (hv _ j) h₁
        have h₂' := same_symm (hv _ j) (hv _ j) h₂
        left
        ext w
        exact ⟨fun hw => same_trans (hv _ j) (same_trans (hv _ j) h₂ h₁') hw,
          fun hw => same_trans (hv _ j) (same_trans (hv _ j) h₁ h₂') hw⟩
    · filter_upwards [GrowthFragmentationMartingales.P64.ae_exists_positive_class q ℓ, hfinite]
        with u ⟨v, _, hIso⟩ hu hBu
      let : Finite u.Dart := hu.1
      let : Finite (cls v).Dart := hc v
      cases hi : A.distSeq u EdgePeelingAlgorithm.pickLargest i with
      | mk r o =>
        cases o with
        | none =>
          have hn : A.perimLargest u i = 0 := by
            simp [EdgePeelingAlgorithm.perimLargest, EdgePeelingAlgorithm.distHalfPerim, hi]
          exact (hp ((hBu.1 i le_rfl).symm.trans hn)).elim
        | some cy =>
          obtain ⟨j, ⟨T⟩⟩ := exists_largestPeel hA hi
          have hs := explore_same_of_finiteIso A hIso j
          have ht := same_symm (hv _ j) (hv _ j) hs
          obtain ⟨f, hf⟩ := ht
          have hmem : cls v ∈ H :=
            fun r hr => (T.perim_prefix_eq hA hf hr).trans (hBu.1 r hr)
          exact mem_iUnion.mpr ⟨⟨(j, v), hmem, ⟨T.transport hA hf⟩⟩, hs⟩
    · let : Finite (cls a.val.2).Dart := hc _
      obtain ⟨T⟩ := a.2.2
      let R := {u : BMap | (A.explore (cls a.val.2) a.val.1).Same
          (A.explore u a.val.1) ∧ ∃ o : OrderedPeel,
            o.Realizes A u a.val.1 (x i) ∧ o.keepLargest (x i) = k}
      have hs : B ∩ E a ≤ᵐ[μ] R := by
        filter_upwards [hfinite] with u hu ⟨hB, hE⟩
        let : Finite u.Dart := hu.1
        have hHist := hE
        obtain ⟨f, hf⟩ := hE
        let S := T.transport hA hf
        have hci := distSeq_some_mem_holes A u _ (fun h => List.mem_of_find?_eq_some h) i S.start_eq
        have hcj := mem_holes_of_unpeeled A u S.start_le hci S.first
        obtain ⟨o, ho⟩ := exists_orderedPeel S.next_eq hcj S.dart_mem
        have hx := hB.1 i le_rfl
        simp only [EdgePeelingAlgorithm.perimLargest, EdgePeelingAlgorithm.distHalfPerim, S.start_eq,
          Option.map_some, Option.getD_some] at hx
        rw [hx] at ho
        exact ⟨hHist, o, ho, (ho.perimLargest_succ S.start_eq S.start_le S.next_eq S.dart_mem
          S.first).symm.trans hB.2⟩
      exact (measure_mono_ae hs).trans (ordinary_largest_continuation_le hq A (Nat.pos_of_ne_zero hp))

/-- Any measurable version of the locally largest perimeter has the
proposed chain law. -/
theorem isChain_perimLargest_of_version {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive)
    {ℓ : ℕ} (hℓ : 0 < ℓ) {P : ℕ → BMap → ℕ} (hmeas : ∀ i, Measurable (P i))
    (hP : ∀ i, P i =ᵐ[boltzmannLaw q ℓ] fun m => A.perimLargest m i) :
    SelfSimilarMarkovChains.IsChain (perimeterKernel hq .largest) (Nat.succPNat ℓ)
      (fun i m => Nat.succPNat (P i m)) (boltzmannLaw q ℓ) := by
  let : IsProbabilityMeasure (boltzmannLaw q ℓ) :=
    GrowthFragmentationMartingales.P64.isProbabilityMeasure_boltzmannLaw hq hℓ
  apply isChain_of_prefix_le (fun i => (measurable_of_countable Nat.succPNat).comp (hmeas i))
  · filter_upwards [GrowthFragmentationMartingales.P64.ae_finiteDart_perimeter_boltzmannLaw q ℓ,
      hP 0] with m hm he
    change Nat.succPNat (P 0 m) = _
    rw [he]
    have h := distHalfPerim_zero A m EdgePeelingAlgorithm.pickLargest
    change Nat.succPNat (A.distHalfPerim m EdgePeelingAlgorithm.pickLargest 0) = _
    rw [h, hm.2]
    congr 1
    omega
  · intro i x y
    have hstate (k : ℕ) (n : ℕ+) : Nat.succPNat k = n ↔ k = (n : ℕ) - 1 := by
      have hn := n.pos
      constructor
      · intro he
        have hcast : k + 1 = (n : ℕ) := congrArg Subtype.val he
        omega
      · intro he
        apply Subtype.ext
        change k + 1 = (n : ℕ)
        omega
    simp only [Function.comp_apply, hstate, perimeterKernel_apply, shiftedPerimeterAtom]
    have hprefix :
        {u : BMap | ∀ r ≤ i, P r u = (x r : ℕ) - 1} =ᵐ[boltzmannLaw q ℓ]
          {u | ∀ r ≤ i, A.perimLargest u r = (x r : ℕ) - 1} := by
      filter_upwards [ae_all_iff.mpr hP] with u hu
      simp only [hu]
    have hlast :
        {u : BMap | (∀ r ≤ i, P r u = (x r : ℕ) - 1) ∧ P (i + 1) u = (y : ℕ) - 1} =ᵐ[boltzmannLaw q ℓ]
          {u | (∀ r ≤ i, A.perimLargest u r = (x r : ℕ) - 1) ∧
            A.perimLargest u (i + 1) = (y : ℕ) - 1} := by
      filter_upwards [ae_all_iff.mpr hP] with u hu
      simp only [hu]
    rw [measure_congr hprefix, measure_congr hlast]
    exact perimLargest_prefix_le hq A hA ℓ i (fun r => (x r : ℕ) - 1) ((y : ℕ) - 1)

/-- The locally largest perimeter has the proposed chain law once its
coordinates are known to be measurable. -/
theorem isChain_perimLargest_of_measurable {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (hmeas : ∀ i, Measurable (fun m => A.perimLargest m i)) :
    SelfSimilarMarkovChains.IsChain (perimeterKernel hq .largest) (Nat.succPNat ℓ)
      (fun i m => Nat.succPNat (A.perimLargest m i)) (boltzmannLaw q ℓ) :=
  isChain_perimLargest_of_version hq A hA hℓ hmeas (fun _ => Filter.EventuallyEq.rfl)

/-- The locally largest perimeter is invariant under rooted isomorphism
on finite maps. Only the history through the required watch time is used. -/
theorem perimLargest_eq_of_finiteIso {A : EdgePeelingAlgorithm} (hA : A.IsExhaustive)
    {m u : BMap} [Finite m.Dart] (h : m.Iso u) (i : ℕ) :
    A.perimLargest u i = A.perimLargest m i := by
  cases hs : A.distSeq m EdgePeelingAlgorithm.pickLargest i with
  | mk r o =>
    obtain ⟨f, hf⟩ := explore_same_of_finiteIso A h r
    have hu := distSeq_map_of_history_iso A hA _ _ (fun h => List.mem_of_find?_eq_some h) hf
      (pickLargest_map (across f)) i hs le_rfl
    unfold EdgePeelingAlgorithm.perimLargest EdgePeelingAlgorithm.distHalfPerim
    rw [hs, hu]
    cases o <;> simp

/-- Almost sure measurability on ordinary Boltzmann maps follows from
their countable support on measurable finite rooted isomorphism classes. -/
theorem aemeasurable_perimLargest {q : ℕ → ℝ≥0} {A : EdgePeelingAlgorithm}
    (hA : A.IsExhaustive) (ℓ i : ℕ) :
    AEMeasurable (fun m => A.perimLargest m i) (boltzmannLaw q ℓ) := by
  let rep (x : allMapClasses ℓ) := Quotient.out x.val
  let S := ⋃ x : allMapClasses ℓ, {m : BMap | (rep x).Iso m}
  let : Countable (allMapClasses ℓ) := countable_allMapClasses ℓ
  have hm (x : allMapClasses ℓ) : MeasurableSet {m : BMap | (rep x).Iso m} := by
    let : Finite (rep x).Dart := allMapClasses_out_finite x
    exact measurable_finiteIsoClass (rep x)
  let Y (m : BMap) := if m ∈ S then A.perimLargest m i else 0
  have hY : Measurable Y := by
    apply measurable_to_countable' (fun k => ?_)
    let J := {x : allMapClasses ℓ // A.perimLargest (rep x) i = k}
    have he : Y ⁻¹' {k} = (⋃ x : J, {m : BMap | (rep x.val).Iso m}) ∪
        if k = 0 then Sᶜ else ∅ := by
      ext m
      by_cases hs : m ∈ S
      · have hh : ∃ x : allMapClasses ℓ, (rep x).Iso m := mem_iUnion.mp hs
        constructor
        · intro hy
          obtain ⟨x, hx⟩ := hh
          let : Finite (rep x).Dart := allMapClasses_out_finite x
          have hk : A.perimLargest m i = k := by simpa [Y, hs] using hy
          exact Or.inl (mem_iUnion.mpr ⟨⟨x, (perimLargest_eq_of_finiteIso hA hx i).symm.trans hk⟩, hx⟩)
        · intro hy
          rcases hy with hy | hy
          · obtain ⟨x, hx⟩ := mem_iUnion.mp hy
            let : Finite (rep x.val).Dart := allMapClasses_out_finite x.val
            simpa [Y, hs] using (perimLargest_eq_of_finiteIso hA hx i).trans x.property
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

/-- There is a measurable process agreeing almost surely with the
locally largest perimeter and having the exact proposed transitions. -/
theorem exists_isChain_perimLargest {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∃ P : ℕ → BMap → ℕ, (∀ᵐ m ∂boltzmannLaw q ℓ, ∀ i, P i m = A.perimLargest m i) ∧
      SelfSimilarMarkovChains.IsChain (perimeterKernel hq .largest) (Nat.succPNat ℓ)
        (fun i m => Nat.succPNat (P i m)) (boltzmannLaw q ℓ) := by
  let h (i : ℕ) := aemeasurable_perimLargest (q := q) hA ℓ i
  exact ⟨fun i => (h i).mk _, ae_all_iff.mpr (fun i => (h i).ae_eq_mk.symm),
    isChain_perimLargest_of_version hq A hA hℓ (fun i => (h i).measurable_mk)
      (fun i => (h i).ae_eq_mk.symm)⟩

end GrowthFragmentationMartingales.P66
