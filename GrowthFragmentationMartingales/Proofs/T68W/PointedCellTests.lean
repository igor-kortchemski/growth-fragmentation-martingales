/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.PointedCellPartition

public section

open Function Set MeasureTheory PlanarMapsGrowthFragmentations
open BGW.Skorokhod (DLoc)
open scoped NNReal ENNReal Classical

namespace GrowthFragmentationMartingales.T68W

open T68R N5 N6 N21

/-- On one continuous handoff cylinder, condition on the history in the
original tilted law. The ordinary child is in its own mass and time units. -/
theorem lintegral_cellBinaryReadout_eq_conditional_handoff
    {E : Type} [MeasurableSpace E] {μ : Measure E} {ξ : E → Path} {ζ : E → ℝ≥0∞}
    {c : Characteristics} (hξ : IsDriver c ξ ζ μ) (D₀ : DrivingArray) {θ q : ℝ}
    (x : PositiveMass) (hq : c.IsRoot q) (hq0 : 0 ≤ q)
    (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (e : ℕ → JumpCutIndex) (n D : ℕ) {speed : ℝ≥0} (hv : 0 < speed)
    {b : ℝ} (hb : 0 < b)
    {F : (ℝ≥0 × DLoc) × CadlagPath (cutoffAddresses D → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    let α := 1 - θ
    let M := (Measure.infinitePi (fun _ : Ulam => μ)).map
      (drivingArray (isCellDriving_iidTree hξ))
    letI : IsProbabilityMeasure M := by
      let : IsProbabilityMeasure μ := hξ.isProbabilityMeasure
      infer_instance
    let H (p : TaggedTree E) := (taggedRootCutData hξ α x.2 D₀ (e n) p).1.1
    let S := taggedRootCutEvent hξ α x.1 e n ∩ {p | FirstRawTagHandoff x.1 b (H p).1 (H p).2.1}
    let P := reassembledTilt hξ α x hq hneg
    let g (p : TaggedTree E) := cell α x.1 (ξ ∘ p.1) (ζ ∘ p.1) []
    let L (H : ℝ≥0 × DLoc) := unitRestartObservationLaw θ speed D M (b / switchMass x.1 H)
    (∀ᵐ p ∂P.restrict S,
      jumpPowerSum (g p) q ⊤ ≠ ⊤ ∧ IsCadlag (g p) ∧ (∀ j : ℕ, 0 < ζ (p.1 [j])) ∧
        (∀ t, (retainedBirths α x.1 b (ξ ∘ p.1) (ζ ∘ p.1) t).Finite) ∧
        RawUnitGood α (b / switchMass x.1 (H p)) (taggedRootCutData hξ α x.2 D₀ (e n) p).1.2.1) →
    (∫⁻ p in S, F (H p, CadlagPath.ofFun (fun t (a : cutoffAddresses D) =>
      cellBinaryReadout α x.1 b (ξ ∘ p.1) (ζ ∘ p.1) (speed * t) a.val)) ∂P) =
      ∫⁻ p in S, ∫⁻ z : BinaryDepthObservation D,
        F (H p, joinedHandoffPath θ D (rawHandoffParent θ speed x.2 (H p), z.1))
        ∂(L (H p) : Measure _) ∂P := by
  intro α M H S P g L hgood
  let : IsProbabilityMeasure μ := hξ.isProbabilityMeasure
  let h := isCellDriving_iidTree hξ
  let N := Measure.infinitePi (fun _ : Ulam => μ)
  let : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (N.map (drivingArray h)))
  let H₀ (w : Ulam → E) := jumpCutHistory (e n) (drivingArray h w []).1
  let U := {w : Ulam → E | firstLiveJump e n (drivingArray h w [])}
  let A := {w : ℝ≥0 × DLoc | FirstRawTagHandoff x.1 b w.1 w.2.1}
  let G (t : ℝ≥0 × DLoc) := ∫⁻ z : BinaryDepthObservation D,
    F (t, joinedHandoffPath θ D (rawHandoffParent θ speed x.2 t, z.1)) ∂(L t : Measure _)
  have hG : Measurable G := measurable_lintegral_unitHandoff θ speed D x.2 b M hF
  have hist := lintegral_taggedRawHandoff_unitMother (α := α) hξ D₀ x hq hneg e n D speed hb (hG.comp measurable_fst)
  have hactual := lintegral_cellBinaryReadout_on_selected_raw_handoff hξ D₀ x hq hq0 hneg
    e n D hv hb hF hgood
  calc
    _ = (ENNReal.ofReal (x.1 ^ q))⁻¹ *
        ∫⁻ t in A, switchBirthWeight α q x.2 t * G t ∂((N.restrict U).map H₀) := hactual
    _ = ∫⁻ p in S, G (H p) ∂P := by
      change (∫⁻ p in S, G (H p) ∂P) = (ENNReal.ofReal (x.1 ^ q))⁻¹ *
        ∫⁻ t in A, switchBirthWeight α q x.2 t * (∫⁻ _ : DrivingArray, G t ∂M)
          ∂((N.restrict U).map H₀) at hist
      simpa only [lintegral_const, measure_univ, mul_one] using hist.symm
    _ = _ := rfl

/-- The selected continuous handoff tests integrate to the actual binary
law. In the absent-code case the observation itself supplies the test. -/
theorem exists_integral_joinedHandoff_on_cell_histories
    {E : Type} [MeasurableSpace E] {μ : Measure E} {ξ : E → Path} {ζ : E → ℝ≥0∞}
    {c : Characteristics} (hξ : IsDriver c ξ ζ μ) (D₀ : DrivingArray) {θ q : ℝ}
    (x : PositiveMass) (hq : c.IsRoot q) (hq0 : 0 ≤ q)
    (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) (e : ℕ → JumpCutIndex) (D : ℕ)
    {speed : ℝ≥0} (hv : 0 < speed) {b : ℝ} (hb : 0 < b)
    {X : TaggedTree E → CadlagPath (cutoffAddresses D → ℝ)} (hX : Measurable X) :
    let α := 1 - θ
    let M := (Measure.infinitePi (fun _ : Ulam => μ)).map
      (drivingArray (isCellDriving_iidTree hξ))
    letI : IsProbabilityMeasure M := by
      let : IsProbabilityMeasure μ := hξ.isProbabilityMeasure
      infer_instance
    let H (n : ℕ) (p : TaggedTree E) := (taggedRootCutData hξ α x.2 D₀ (e n) p).1.1
    let S (n : ℕ) := taggedRootCutEvent hξ α x.1 e n ∩ {p | FirstRawTagHandoff x.1 b (H n p).1 (H n p).2.1}
    let P := reassembledTilt hξ α x hq hneg
    let Y (p : TaggedTree E) := fun t (a : cutoffAddresses D) =>
      cellBinaryReadout α x.1 b (ξ ∘ p.1) (ζ ∘ p.1) (speed * t) a.val
    let g (p : TaggedTree E) := cell α x.1 (ξ ∘ p.1) (ζ ∘ p.1) []
    let L (H : ℝ≥0 × DLoc) := unitRestartObservationLaw θ speed D M (b / switchMass x.1 H)
    (∀ᵐ p ∂P, X p = CadlagPath.ofFun (Y p)) →
    (∀ n, ∀ᵐ p ∂P.restrict (S n),
      jumpPowerSum (g p) q ⊤ ≠ ⊤ ∧ IsCadlag (g p) ∧ (∀ j : ℕ, 0 < ζ (p.1 [j])) ∧
        (∀ t, (retainedBirths α x.1 b (ξ ∘ p.1) (ζ ∘ p.1) t).Finite) ∧
        RawUnitGood α (b / switchMass x.1 (H n p)) (taggedRootCutData hξ α x.2 D₀ (e n) p).1.2.1) →
    ∃ C : TaggedTree E → Unit ⊕ (ℕ × ℕ), Measurable C ∧
      (∀ p n, (∃ j, C p = .inr (n,j)) ↔ p ∈ S n) ∧
      (∀ p, C p = .inl () ↔ ∀ n, p ∉ S n) ∧
      ∀ (F : CadlagPath (cutoffAddresses D → ℝ) → ℝ≥0∞), Measurable F →
        let G (p : TaggedTree E) := (C p).elim (fun _ => F (X p)) (fun k =>
          ∫⁻ z : BinaryDepthObservation D,
            F (joinedHandoffPath θ D (rawHandoffParent θ speed x.2 (H k.1 p), z.1))
            ∂(L (H k.1 p) : Measure _))
        Measurable G ∧ (∫⁻ p, G p ∂P) = ∫⁻ p, F (X p) ∂P := by
  intro α M H S P Y g L hY hgood
  let : IsProbabilityMeasure μ := hξ.isProbabilityMeasure
  let : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure
    ((Measure.infinitePi (fun _ : Ulam => μ)).map (drivingArray (isCellDriving_iidTree hξ))))
  obtain ⟨C,hC,hcode,hnone,_⟩ :=
    exists_measurable_rawHandoff_partition hξ D₀ (α := α) x.2 hb e (δ := 1 / 2) (by norm_num)
  have hc (p : TaggedTree E) (n : ℕ) : (∃ j, C p = .inr (n,j)) ↔ p ∈ S n :=
    ⟨fun ⟨j,hj⟩ => ((hcode p n j).1 hj).1,fun hp => ⟨_,(hcode p n _).2 ⟨hp,rfl⟩⟩⟩
  refine ⟨C,hC,hc,hnone,?_⟩
  intro F hF G
  let J (h : ℝ≥0 × DLoc) := ∫⁻ z : BinaryDepthObservation D,
    F (joinedHandoffPath θ D (rawHandoffParent θ speed x.2 h, z.1)) ∂(L h : Measure _)
  have hJ : Measurable J := measurable_lintegral_unitHandoff θ speed D x.2 b M (hF.comp measurable_snd)
  let K (z : TaggedTree E × (Unit ⊕ (ℕ × ℕ))) :=
    z.2.elim (fun _ => F (X z.1)) (fun k => J (H k.1 z.1))
  have hK : Measurable K := by
    let : MeasurableSingletonClass (Unit ⊕ (ℕ × ℕ)) :=
      ⟨fun i => measurableSet_sum_iff.mpr (by
        cases i with
        | inl z =>
          have hleft : Sum.inl ⁻¹' ({Sum.inl z} : Set (Unit ⊕ (ℕ × ℕ))) = univ := by
            ext w
            exact iff_of_true (congrArg Sum.inl (Subsingleton.elim w z)) (mem_univ w)
          have hright : Sum.inr ⁻¹' ({Sum.inl z} : Set (Unit ⊕ (ℕ × ℕ))) = ∅ := by
            ext w
            exact iff_of_false Sum.inr_ne_inl (notMem_empty w)
          rw [hleft,hright]
          exact ⟨MeasurableSet.univ,MeasurableSet.empty⟩
        | inr z =>
          have hleft : Sum.inl ⁻¹' ({Sum.inr z} : Set (Unit ⊕ (ℕ × ℕ))) = ∅ := by
            ext w
            exact iff_of_false Sum.inl_ne_inr (notMem_empty w)
          have hright : Sum.inr ⁻¹' ({Sum.inr z} : Set (Unit ⊕ (ℕ × ℕ))) = {z} := by
            ext w
            simp only [mem_preimage,mem_singleton_iff,Sum.inr.injEq]
          rw [hleft,hright]
          exact ⟨MeasurableSet.empty,measurableSet_singleton z⟩)⟩
    apply measurable_from_prod_countable_left
    intro k
    cases k with
    | inl v => exact hF.comp hX
    | inr k => exact hJ.comp (measurable_taggedRootCutData hξ α x.2 D₀ (e k.1)).fst.fst
  refine ⟨hK.comp (measurable_id.prodMk hC),?_⟩
  let U := (⋃ n, S n)ᶜ
  have hS (n : ℕ) : MeasurableSet (S n) := (measurableSet_taggedRootCutEvent hξ α x.1 e n).inter
    (((measurable_taggedRootCutData hξ α x.2 D₀ (e n)).fst.fst) (measurableSet_firstRawTagHandoff x.1 hb))
  have hU : MeasurableSet U := (MeasurableSet.iUnion hS).compl
  have hdis : Pairwise (Disjoint on S) := fun i j hij =>
    (pairwiseDisjoint_taggedRootCutEvent hξ x.2 e hij).mono inter_subset_left inter_subset_left
  have hOnS (n : ℕ) : (∫⁻ p in S n, G p ∂P) = ∫⁻ p in S n, F (X p) ∂P := by
    calc
      _ = ∫⁻ p in S n, J (H n p) ∂P := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (hS n)] with p hp
        obtain ⟨j,hj⟩ := (hc p n).2 hp
        change (C p).elim _ _ = _
        rw [hj,Sum.elim_inr]
      _ = ∫⁻ p in S n, F (CadlagPath.ofFun (Y p)) ∂P :=
        (lintegral_cellBinaryReadout_eq_conditional_handoff
          hξ D₀ x hq hq0 hneg e n D hv hb (hF.comp measurable_snd) (hgood n)).symm
      _ = _ := lintegral_congr_ae ((ae_restrict_of_ae hY).mono fun _ he => congrArg F he.symm)
  have hOnU : (∫⁻ p in U, G p ∂P) = ∫⁻ p in U, F (X p) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hU] with p hp
    have hh := (hnone p).2 (fun n hn => hp (mem_iUnion.2 ⟨n,hn⟩))
    change (C p).elim _ _ = _
    rw [hh,Sum.elim_inl]
  have hμ : P.restrict (⋃ n, S n) + P.restrict U = P :=
    Measure.restrict_add_restrict_compl (MeasurableSet.iUnion hS)
  rw [← hμ,lintegral_add_measure,lintegral_add_measure]
  rw [lintegral_iUnion hS hdis,lintegral_iUnion hS hdis,hOnU]
  exact congrArg (· + ∫⁻ p in U, F (X p) ∂P) (tsum_congr hOnS)

end GrowthFragmentationMartingales.T68W
