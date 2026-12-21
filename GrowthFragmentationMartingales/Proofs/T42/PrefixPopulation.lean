/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.SwitchLabels
public import GrowthFragmentationMartingales.Proofs.T42.SwitchPopulation

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N21

open N6

/-- Zero is the relinquished mother row. Positive indices refer to earlier
daughters by their prefix ranks. Only realized labels use a row. -/
@[expose] noncomputable def prefixSideRow (s : ℝ≥0) (f : Path) (r : ℕ) : ℕ :=
  match prefixSideIndex s f r with
  | 0 => 0
  | k + 1 => if negJumpTime f k = (s : ℝ≥0∞) then 0 else k + 1

/-- Initial mass of the side population at a label in the prefix. -/
@[expose] noncomputable def prefixLabelJumpSize (s : ℝ≥0) (f : Path) (r : ℕ) : ℝ :=
  match prefixSideIndex s f r with
  | 0 => 0
  | k + 1 => prefixSideSize s f k

theorem measurable_prefixSideRow_pair (r : ℕ) :
    Measurable (fun p : ℝ≥0 × DLoc => prefixSideRow p.1 p.2.1 r) := by
  let row (p : (ℝ≥0 × DLoc) × ℕ) : ℕ :=
    match p.2 with
    | 0 => 0
    | k + 1 => if negJumpTime p.1.2.1 k = (p.1.1 : ℝ≥0∞) then 0 else k + 1
  have hrow : Measurable row := by
    apply measurable_from_prod_countable_left
    intro k
    cases k with
    | zero => exact measurable_const
    | succ k =>
      exact measurable_const.ite (measurableSet_eq_fun
        ((measurable_rankedNegJump_dloc k).1.comp measurable_snd)
        (measurable_coe_nnreal_ennreal.comp measurable_fst)) measurable_const
  exact hrow.comp (measurable_id.prodMk (measurable_prefixSideIndex_pair r))

theorem measurable_prefixSideRow {α x : ℝ} (hx : 0 < x) (r : ℕ) :
    Measurable (fun H => prefixSideRow (switchAge α x H) (switchPrefix α hx H).1 r) := by
  let f (H : ℝ≥0 × DLoc) := (switchPrefix α hx H).1
  let s := switchAge α x
  let row (p : (ℝ≥0 × DLoc) × ℕ) : ℕ :=
    match p.2 with
    | 0 => 0
    | k + 1 => if negJumpTime (f p.1) k = (s p.1 : ℝ≥0∞) then 0 else k + 1
  have hrow : Measurable row := by
    apply measurable_from_prod_countable_left
    intro k
    cases k with
    | zero => exact measurable_const
    | succ k =>
      exact measurable_const.ite (measurableSet_eq_fun
        ((measurable_rankedNegJump_dloc k).1.comp (measurable_switchPrefix α hx))
        (measurable_coe_nnreal_ennreal.comp (measurable_switchAge α x))) measurable_const
  exact hrow.comp (measurable_id.prodMk (measurable_prefixSideIndex (α := α) hx r))

theorem measurable_prefixLabelJumpSize_pair (r : ℕ) :
    Measurable (fun p : ℝ≥0 × DLoc => prefixLabelJumpSize p.1 p.2.1 r) := by
  let z (p : (ℝ≥0 × DLoc) × ℕ) : ℝ :=
    match p.2 with
    | 0 => 0
    | k + 1 => prefixSideSize p.1.1 p.1.2.1 k
  have hz : Measurable z := by
    apply measurable_from_prod_countable_left
    intro k
    cases k with
    | zero => exact measurable_const
    | succ k => exact measurable_prefixSideSize_pair k
  exact hz.comp (measurable_id.prodMk (measurable_prefixSideIndex_pair r))

theorem measurable_prefixLabelJumpSize {α x : ℝ} (hx : 0 < x) (r : ℕ) :
    Measurable (fun H => prefixLabelJumpSize (switchAge α x H) (switchPrefix α hx H).1 r) := by
  let z (p : (ℝ≥0 × DLoc) × ℕ) : ℝ :=
    match p.2 with
    | 0 => 0
    | k + 1 => prefixSideSize (switchAge α x p.1) (switchPrefix α hx p.1).1 k
  have hz : Measurable z := by
    apply measurable_from_prod_countable_left
    intro k
    cases k with
    | zero => exact measurable_const
    | succ k => exact measurable_prefixSideSize hx k
  exact hz.comp (measurable_id.prodMk (measurable_prefixSideIndex (α := α) hx r))

/-- Different realized labels use different side rows. -/
theorem injOn_prefixSideRow (s : ℝ≥0) (f : Path) :
    InjOn (prefixSideRow s f) {r | prefixSideIndex s f r ≠ 0} := by
  intro r hr l hl h
  change prefixSideIndex s f r ≠ 0 at hr
  change prefixSideIndex s f l ≠ 0 at hl
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hr
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hl
  have hj' := prefixSideIndex_eq_succ_iff.mp hj
  have hk' := prefixSideIndex_eq_succ_iff.mp hk
  unfold prefixSideRow at h
  rw [hj, hk] at h
  have he : j = k := by
    change (if negJumpTime f j = (s : ℝ≥0∞) then 0 else j + 1) =
      (if negJumpTime f k = (s : ℝ≥0∞) then 0 else k + 1) at h
    split_ifs at h with hjs hks
    · exact rank_eq_of_time_eq hj'.1 (hjs.trans hks.symm)
    · exact Nat.succ.inj h
  exact ENat.natCast_inj.mp (hj'.2.symm.trans (he ▸ hk'.2))

/-- The selected side population, with the absent case assigned the
cemetery measure. -/
@[expose] noncomputable def prefixSidePopulation (α : ℝ) (s : ℝ≥0) (f : Path)
    (r : ℕ) (D : ℕ → DrivingArray) : ℝ≥0 → Measure ℝ :=
  if prefixSideIndex s f r = 0 then 0 else
    arrayPop α (prefixLabelJumpSize s f r) (D (prefixSideRow s f r))

theorem measurable_prefixSidePopulation {α x : ℝ} (hx : 0 < x) (r : ℕ) :
    Measurable (fun p : (ℝ≥0 × DLoc) × (ℕ → DrivingArray) =>
      prefixSidePopulation α (switchAge α x p.1) (switchPrefix α hx p.1).1 r p.2) := by
  have hev : Measurable (fun p : (ℕ → DrivingArray) × ℕ => p.1 p.2) :=
    measurable_from_prod_countable_left fun k => measurable_pi_apply k
  have hd := hev.comp (measurable_snd.prodMk ((measurable_prefixSideRow (α := α) hx r).comp measurable_fst))
  have hz : Measurable (fun p : (ℝ≥0 × DLoc) × (ℕ → DrivingArray) =>
      prefixLabelJumpSize (switchAge α x p.1) (switchPrefix α hx p.1).1 r) :=
    (measurable_prefixLabelJumpSize (α := α) hx r).comp measurable_fst
  exact measurable_const.ite (measurableSet_eq_fun
    ((measurable_prefixSideIndex (α := α) hx r).comp measurable_fst) measurable_const)
    ((measurable_arrayPop α).comp (hz.prodMk hd))

theorem measurable_prefixSidePopulation_comp {A : Type*} [MeasurableSpace A]
    {α x : ℝ} (hx : 0 < x) (r : ℕ) {H : A → ℝ≥0 × DLoc} {D : A → ℕ → DrivingArray}
    (hH : Measurable H) (hD : Measurable D) :
    Measurable (fun w => prefixSidePopulation α (switchAge α x (H w))
      (switchPrefix α hx (H w)).1 r (D w)) := by
  let F (p : (ℝ≥0 × DLoc) × (ℕ → DrivingArray)) :=
    prefixSidePopulation α (switchAge α x p.1) (switchPrefix α hx p.1).1 r p.2
  have hF : Measurable F := measurable_prefixSidePopulation (α := α) hx r
  change Measurable (F ∘ fun w => (H w, D w))
  exact hF.comp (hH.prodMk hD)

/-- Split independent natural-numbered rows into the mother and daughter
coordinates. -/
theorem map_iid_headTail {E : Type*} [MeasurableSpace E] (M : Measure E) [IsProbabilityMeasure M] :
    let Q := Measure.infinitePi (fun _ : ℕ => M)
    Q.map (fun D => (D 0, fun j => D (j + 1))) = M.prod Q := by
  let Q := Measure.infinitePi (fun _ : ℕ => M)
  let A : Set ℕ := {0}
  let B : Set ℕ := range Nat.succ
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun k hk => by
    change k = 0 at hk
    subst k
    rintro ⟨j, hj⟩
    cases hj
  have hI : iIndepFun (fun k (D : ℕ → E) => D k) Q :=
    iIndepFun_infinitePi (X := fun _ e => e) (fun _ => measurable_id)
  have h := (hI.indepFun_set A B hAB (fun k => measurable_pi_apply k)).comp
    (measurable_pi_apply ⟨0, rfl⟩)
    (measurable_pi_iff.mpr fun j => measurable_pi_apply ⟨j + 1, mem_range_self j⟩)
  change Q.map (fun D => (D 0, fun j => D (j + 1))) = _
  rw [h.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    (measurable_pi_iff.mpr fun j => measurable_pi_apply (j + 1)).aemeasurable,
    Measure.infinitePi_map_eval, Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective]

/-- Independent rows give a product of the selected integrals. Unused labels
can all use the same constant row test without changing independence. -/
theorem lintegral_selectedRowProduct {I K E : Type*} [Countable I] [Countable K]
    [MeasurableSpace E]
    (M : Measure E) [IsProbabilityMeasure M] (S : Finset I) {r : I → K} {P : I → Prop}
    (hr : InjOn r {j | P j}) {F : I → E → ℝ≥0∞}
    (hF : ∀ j, Measurable (F j)) (C : I → ℝ≥0∞) :
    (∫⁻ D, ∏ j ∈ S, (open Classical in if P j then F j (D (r j)) else C j)
      ∂(Measure.infinitePi fun _ : K => M)) =
      ∏ j ∈ S, (open Classical in if P j then ∫⁻ D, F j D ∂M else C j) := by
  classical
  let Q : Measure (K → E) := Measure.infinitePi fun _ => M
  let Q' : Measure ((K ⊕ I) → E) := Measure.infinitePi fun _ => M
  let i (j : I) : K ⊕ I := if P j then .inl (r j) else .inr j
  let G (j : I) (D : E) := if P j then F j D else C j
  have hi : Function.Injective i := by
    intro j k h
    by_cases hj : P j <;> by_cases hk : P k
    · exact hr hj hk (by simpa [i, hj, hk] using h)
    · simp [i, hj, hk] at h
    · simp [i, hj, hk] at h
    · simpa [i, hj, hk] using h
  have hG (j : I) : Measurable (G j) := by
    by_cases hj : P j
    · simpa [G, hj] using hF j
    · simp [G, hj]
  let split (D : (K ⊕ I) → E) := fun j => D (Sum.inl j)
  have hsplit : Measurable split := measurable_pi_iff.mpr fun j => measurable_pi_apply (Sum.inl j)
  have hmap : Q'.map split = Q := Measure.map_infinitePi_infinitePi_of_inj Sum.inl_injective
  let T (D : K → E) := ∏ j ∈ S, if P j then F j (D (r j)) else C j
  have hT : Measurable T := S.measurable_prod fun j _ => by
    by_cases hj : P j
    · simp only [hj, ite_true]
      exact (hF j).comp (measurable_pi_apply (r j))
    · simp only [hj, ite_false]
      exact measurable_const
  have hT' (D : (K ⊕ I) → E) : T (split D) = ∏ j ∈ S, G j (D (i j)) := by
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : P j <;> simp [split, G, i, hj]
  have hInd : iIndepFun (fun j (D : (K ⊕ I) → E) => D j) Q' :=
    iIndepFun_infinitePi (X := fun _ e => e) (fun _ => measurable_id)
  have hInd' : iIndepFun (fun j (D : (K ⊕ I) → E) => G j (D (i j))) Q' :=
    (hInd.precomp hi).comp G hG
  change (∫⁻ D, T D ∂Q) = _
  rw [← hmap, lintegral_map hT hsplit, lintegral_congr hT',
    lintegral_prod_eq_prod_lintegral_of_indepFun S _ hInd'
      (fun j => (hG j).comp (measurable_pi_apply (i j)))]
  apply Finset.prod_congr rfl
  intro j _
  rw [← lintegral_map (hG j) (measurable_pi_apply (i j)), Measure.infinitePi_map_eval]
  by_cases hj : P j <;> simp [G, hj]

/-- At fixed history, the original finite label set can be used directly in
the product of side-population integrals. -/
theorem lintegral_prefixSidePopulationProduct (M : Measure DrivingArray)
    [IsProbabilityMeasure M] (α : ℝ) (s : ℝ≥0) (f : Path) (S : Finset ℕ)
    {B : ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞} (hB : ∀ j, Measurable (B j)) :
    (∫⁻ D, ∏ j ∈ S, B j (prefixSidePopulation α s f j D)
      ∂(Measure.infinitePi fun _ : ℕ => M)) =
      ∏ j ∈ S, (open Classical in if prefixSideIndex s f j = 0 then B j 0 else
        arrayPopMean α M (B j) (prefixLabelJumpSize s f j)) := by
  classical
  let P (j : ℕ) := prefixSideIndex s f j ≠ 0
  let F (j : ℕ) (D : DrivingArray) := B j (arrayPop α (prefixLabelJumpSize s f j) D)
  have hF (j : ℕ) : Measurable (F j) :=
    ((hB j).comp (measurable_arrayPop α)).comp (measurable_const.prodMk measurable_id)
  have he := lintegral_selectedRowProduct M S (P := P) (injOn_prefixSideRow s f) hF (fun j => B j 0)
  refine (lintegral_congr ?_).trans (he.trans ?_)
  · intro D
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : prefixSideIndex s f j = 0 <;> simp [prefixSidePopulation, P, F, hj]
  · apply Finset.prod_congr rfl
    intro j _
    by_cases hj : prefixSideIndex s f j = 0 <;> simp [P, F, hj, arrayPopMean]

end GrowthFragmentationMartingales.N21
