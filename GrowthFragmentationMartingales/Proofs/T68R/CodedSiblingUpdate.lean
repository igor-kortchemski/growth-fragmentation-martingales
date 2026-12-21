/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.ContinuationCodes

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Function

namespace GrowthFragmentationMartingales.T68R

/-- Countably many history-wise integral identities determine the joint
law of the code and the updated observation. -/
theorem measurePreserving_coded_update
    {W V C E : Type*} [MeasurableSpace W] [MeasurableSpace V]
    [MeasurableSpace C] [MeasurableSingletonClass C] [Countable C] [MeasurableSpace E]
    {μ : Measure W} {σ : Measure V} [SFinite μ] [SFinite σ]
    {H : W → C} (hH : Measurable H) {Y : W → E} (hY : Measurable Y)
    {G : W × V → E} (hG : Measurable G)
    (hrow : ∀ i (f : E → ℝ≥0∞), Measurable f →
      (∫⁻ z in (H ⁻¹' {i}) ×ˢ univ, f (G z) ∂(μ.prod σ)) =
        ∫⁻ u in H ⁻¹' {i}, f (Y u) ∂μ) :
    MeasurePreserving (fun z => (H z.1, G z)) (μ.prod σ)
      (μ.map fun u => (H u, Y u)) := by
  let A (i : C) := H ⁻¹' {i}
  let B (i : C) := A i ×ˢ (univ : Set V)
  have hA (i : C) : MeasurableSet (A i) := hH (measurableSet_singleton i)
  have hB (i : C) : MeasurableSet (B i) := (hA i).prod MeasurableSet.univ
  have hdA : Pairwise (Disjoint on A) := by
    intro i j hij
    apply disjoint_left.2
    intro u hi hj
    exact hij ((mem_singleton_iff.mp hi).symm.trans (mem_singleton_iff.mp hj))
  have hdB : Pairwise (Disjoint on B) :=
    fun i j hij => disjoint_left.2 fun z hi hj => disjoint_left.mp (hdA hij) hi.1 hj.1
  have huA : ⋃ i, A i = univ := eq_univ_of_forall fun u => mem_iUnion.2 ⟨H u, rfl⟩
  have huB : ⋃ i, B i = univ := eq_univ_of_forall fun z => mem_iUnion.2 ⟨H z.1, rfl, trivial⟩
  have hG' : Measurable (fun z : W × V => (H z.1, G z)) := (hH.comp measurable_fst).prodMk hG
  have hY' := hH.prodMk hY
  refine ⟨hG', Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map hf hG', lintegral_map hf hY']
  conv_lhs => rw [← (Measure.restrict_univ (μ := μ.prod σ)), ← huB, lintegral_iUnion hB hdB]
  conv_rhs => rw [← (Measure.restrict_univ (μ := μ)), ← huA, lintegral_iUnion hA hdA]
  congr 1
  funext i
  calc
    (∫⁻ z in B i, f (H z.1, G z) ∂(μ.prod σ)) =
        (∫⁻ z in B i, f (i, G z) ∂(μ.prod σ)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (hB i)] with z hz
      have h : H z.1 = i := mem_singleton_iff.mp hz.1
      rw [h]
    _ = ∫⁻ u in A i, f (i, Y u) ∂μ :=
      hrow i _ (hf.comp (measurable_const.prodMk measurable_id))
    _ = ∫⁻ u in A i, f (H u, Y u) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (hA i)] with u hu
      have h : H u = i := mem_singleton_iff.mp hu
      rw [h]

open GrowthFragmentationMartingales.P63 T68

/-- The parent coordinate and the two proper subtrees recover a full
marked row. The same constructor reads the seeded update. -/
@[expose] def assembleMarkedSiblingRow
    (z : ((ℕ → ℝ) × (Bool → ℕ → ℕ → Bool)) × (Bool → RetainedMarkedReadout)) :
    RetainedMarkedReadout :=
  (fun h a => match a with | [] => z.1.1 h | b :: v => (z.2 b).1 h v,
    fun a b h p => match a with | [] => z.1.2 b h p | c :: v => (z.2 c).2 v b h p)

theorem measurable_assembleMarkedSiblingRow : Measurable assembleMarkedSiblingRow := by
  refine Measurable.prodMk (Measurable.of_eval fun h => Measurable.of_eval fun a => ?_)
    (Measurable.of_eval fun a => Measurable.of_eval fun b => Measurable.of_eval fun h =>
      Measurable.of_eval fun p => ?_)
  · cases a with
    | nil =>
      exact (measurable_pi_apply h).comp (measurable_fst.comp measurable_fst)
    | cons b v =>
      exact (measurable_pi_apply v).comp ((measurable_pi_apply h).comp
        (measurable_fst.comp ((measurable_pi_apply b).comp measurable_snd)))
  · cases a with
    | nil =>
      exact (measurable_pi_apply p).comp ((measurable_pi_apply h).comp
        ((measurable_pi_apply b).comp (measurable_snd.comp measurable_fst)))
    | cons c v =>
      exact (measurable_pi_apply p).comp ((measurable_pi_apply h).comp ((measurable_pi_apply b).comp
        ((measurable_pi_apply v).comp (measurable_snd.comp ((measurable_pi_apply c).comp measurable_snd)))))

/-- Binary concatenation of the two proper subrows is the ambient
retained genealogy, with exactly its original split marks. -/
theorem assembleMarkedSiblingRow_eq_ambient (ℓ cutoff : ℕ) (a : List Bool) (u : BMap) :
    assembleMarkedSiblingRow
        (finiteMarkedParent ℓ cutoff a u, fun b => finiteRetainedMarkedReadoutAt ℓ cutoff 0 0 (a ++ [b]) u) =
      finiteRetainedMarkedReadoutAt ℓ cutoff 0 0 a u := by
  classical
  by_cases hu : Finite u.Dart
  · apply Prod.ext
    · funext h v
      cases v <;> simp [assembleMarkedSiblingRow, finiteMarkedParent, finiteRetainedMarkedReadoutAt,
        hu, retainedMarkedReadout, List.append_assoc]
    · funext v b h p
      cases v <;> simp [assembleMarkedSiblingRow, finiteMarkedParent, finiteRetainedMarkedReadoutAt,
        hu, retainedMarkedReadout, List.append_assoc]
  · apply Prod.ext
    · funext h v
      cases v <;> simp [assembleMarkedSiblingRow, finiteMarkedParent, finiteRetainedMarkedReadoutAt, hu]
    · funext v b h p
      cases v <;> simp [assembleMarkedSiblingRow, finiteMarkedParent, finiteRetainedMarkedReadoutAt, hu]

/-- Replace the two full sibling readouts at the optional common
continuation. On histories without a positive-mass code the
original readout is carried through. -/
theorem exists_measurePreserving_ordinary_coded_sibling_update
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ cutoff : ℕ} (hℓ : 0 < ℓ) {a : List Bool}
    {V : Type*} [MeasurableSpace V] {σ : Measure V} [IsProbabilityMeasure σ]
    {X : ℕ → V → RetainedMarkedReadout}
    (hX : ∀ p > 0, MeasurePreserving (X p) σ
      ((boltzmannLaw q p).map (finiteRetainedMarkedReadout ℓ cutoff))) :
    let C := FiniteStopCylinder layerAlgorithm ℓ (SiblingContinuationStop cutoff a)
    let Y (u : BMap) (b : Bool) := finiteRetainedMarkedReadoutAt ℓ cutoff 0 0 (a ++ [b]) u
    ∃ (H : BMap → Unit ⊕ C) (r : C → ℕ) (p : C → Bool → ℕ)
      (G : BMap × (Bool → V) → Bool → RetainedMarkedReadout),
      (∀ u [Finite u.Dart] (E : C), H u = Sum.inr E ↔ u ∈ E.val) ∧
      (∀ u [Finite u.Dart], u.perimeter = 2 * ℓ →
        (H u ≠ Sum.inl () ↔ ∃ n j, SiblingContinuationStop cutoff a u n j)) ∧
      MeasurePreserving
        (fun z => (H z.1, (finiteMarkedParent ℓ cutoff a z.1, G z)))
        ((boltzmannLaw q ℓ).prod (Measure.pi fun _ : Bool => σ))
        ((boltzmannLaw q ℓ).map fun u => (H u, (finiteMarkedParent ℓ cutoff a u, Y u))) ∧
      MeasurePreserving
        (fun z => assembleMarkedSiblingRow (finiteMarkedParent ℓ cutoff a z.1, G z))
        ((boltzmannLaw q ℓ).prod (Measure.pi fun _ : Bool => σ))
        ((boltzmannLaw q ℓ).map (finiteRetainedMarkedReadoutAt ℓ cutoff 0 0 a)) ∧
      (∀ E : C, boltzmannLaw q ℓ E.val ≠ 0 → (∀ b, 0 < p E b) ∧
        (∀ u [Finite u.Dart], H u = Sum.inr E → SiblingContinuationReadout cutoff a u (r E) (p E)) ∧
        ∀ u w, H u = Sum.inr E →
          G (u, w) = fun b => ambientizeMarkedReadout (r E) (X (p E b) (w b))) ∧
      (∀ u w, (∀ E : C, H u = Sum.inr E → boltzmannLaw q ℓ E.val = 0) →
        G (u, w) = Y u) := by
  classical
  intro C Y
  let μ := boltzmannLaw q ℓ
  let τ := Measure.pi fun _ : Bool => σ
  let : IsProbabilityMeasure μ := P64.isProbabilityMeasure_boltzmannLaw hq hℓ
  obtain ⟨H, hH, hcode, hstop⟩ :=
    exists_measurable_finiteStopCylinder_code
      (ℓ := ℓ) (isFiniteHistoryStop_siblingContinuationStop cutoff a)
  let : DiscreteMeasurableSpace (Unit ⊕ C) :=
    ⟨fun s => measurableSet_sum_iff.mpr ⟨trivial, trivial⟩⟩
  have hc' (E : C) : H ⁻¹' {Sum.inr E} =ᵐ[μ] E.val := by
    filter_upwards [P64.ae_finiteDart_perimeter_boltzmannLaw q ℓ] with u hu
    let : Finite u.Dart := hu.1
    exact propext (hcode u E)
  let Cpos := {E : C // μ E.val ≠ 0}
  have hw (E : Cpos) := lintegral_restarted_readouts_on_continuationCode hq E.val E.property hX
  choose r₀ p₀ hp₀ hphysical heq using hw
  let r (E : C) := if h : μ E.val ≠ 0 then r₀ ⟨E, h⟩ else 0
  let p (E : C) := if h : μ E.val ≠ 0 then p₀ ⟨E, h⟩ else fun _ => 0
  let F (i : Unit ⊕ C) (z : BMap × (Bool → V)) : Bool → RetainedMarkedReadout :=
    match i with
    | .inl _ => Y z.1
    | .inr E => if μ E.val ≠ 0 then fun b => ambientizeMarkedReadout (r E) (X (p E b) (z.2 b))
        else Y z.1
  let G (z : BMap × (Bool → V)) := F (H z.1) z
  have hY : Measurable Y := Measurable.of_eval fun b =>
    measurable_finiteRetainedMarkedReadoutAt ℓ cutoff 0 0 (a ++ [b])
  have hF (i : Unit ⊕ C) : Measurable (F i) := by
    cases i with
    | inl v => exact hY.comp measurable_fst
    | inr E =>
      by_cases h : μ E.val ≠ 0
      · simp only [F, ite_eq_left h]
        apply Measurable.of_eval
        intro b
        have hpb : 0 < p E b := by simpa only [p, dite_eq_left h] using hp₀ ⟨E, h⟩ b
        exact (measurable_ambientizeMarkedReadout (r E)).comp
          ((hX _ hpb).measurable.comp ((measurable_pi_apply b).comp measurable_snd))
      · simp only [F, ite_eq_right h]
        exact hY.comp measurable_fst
  have hG : Measurable G := by
    intro s hs
    have hu : G ⁻¹' s = ⋃ i, ((H ∘ Prod.fst) ⁻¹' {i}) ∩ F i ⁻¹' s := by
      ext z
      refine ⟨fun hz => mem_iUnion.2 ⟨H z.1, rfl, hz⟩, ?_⟩
      intro hz
      obtain ⟨i, hi, hzi⟩ := mem_iUnion.1 hz
      have hh : H z.1 = i := mem_singleton_iff.mp hi
      change F (H z.1) z ∈ s
      rw [hh]
      exact hzi
    rw [hu]
    exact MeasurableSet.iUnion fun i => ((hH.comp measurable_fst) (measurableSet_singleton i)).inter (hF i hs)
  let P := finiteMarkedParent ℓ cutoff a
  have hP : Measurable P := measurable_finiteMarkedParent ℓ cutoff a
  have hJoint : MeasurePreserving (fun z => (H z.1, (P z.1, G z))) (μ.prod τ)
      (μ.map fun u => (H u, (P u, Y u))) := by
    apply measurePreserving_coded_update hH (hP.prodMk hY) ((hP.comp measurable_fst).prodMk hG)
    intro i f hf
    let A : Set BMap := H ⁻¹' {i}
    let B : Set (BMap × (Bool → V)) := A ×ˢ univ
    have hA : MeasurableSet A := hH (measurableSet_singleton i)
    have hB : MeasurableSet B := hA.prod MeasurableSet.univ
    have hF' : Measurable (fun z : BMap × (Bool → V) => f (P z.1, F i z)) :=
      hf.comp ((hP.comp measurable_fst).prodMk (hF i))
    have hL : (∫⁻ z in B, f (P z.1, G z) ∂(μ.prod τ)) =
        ∫⁻ u, ∫⁻ w, f (P u, F i (u, w)) ∂τ ∂μ.restrict A := by
      have hGF : (fun z => f (P z.1, G z)) =ᵐ[(μ.prod τ).restrict B] fun z => f (P z.1, F i z) := by
        filter_upwards [ae_restrict_mem hB] with z hz
        have hh : H z.1 = i := mem_singleton_iff.mp hz.1
        simp only [G, hh]
      rw [lintegral_congr_ae hGF, ← Measure.restrict_prod_eq_prod_univ]
      exact lintegral_prod (fun z => f (P z.1, F i z)) hF'.aemeasurable
    change (∫⁻ z in B, f (P z.1, G z) ∂(μ.prod τ)) = ∫⁻ u in A, f (P u, Y u) ∂μ
    rw [hL]
    have hskip (h : F i = fun z => Y z.1) :
        (∫⁻ u, ∫⁻ w, f (P u, F i (u, w)) ∂τ ∂μ.restrict A) =
          ∫⁻ u in A, f (P u, Y u) ∂μ := by
      simp only [h, lintegral_const, measure_univ, mul_one]
    cases i with
    | inl v => exact hskip rfl
    | inr E =>
      by_cases h : μ E.val ≠ 0
      · have hrestrict : μ.restrict A = μ.restrict E.val := Measure.restrict_congr_set (hc' E)
        rw [hrestrict]
        obtain ⟨P₀, hP₀⟩ := exists_markedParent_of_sibling_continuationCode E
        have hP' : ∀ᵐ u ∂μ.restrict E.val, P u = P₀ := by
          filter_upwards [ae_restrict_mem E.measurableSet,
            ae_restrict_of_ae (P64.ae_finiteDart_perimeter_boltzmannLaw q ℓ)] with u hu hfinite
          let : Finite u.Dart := hfinite.1
          exact hP₀ u hu
        calc
          _ = ∫⁻ u in E.val, ∫⁻ w, f (P₀, F (Sum.inr E) (u, w)) ∂τ ∂μ := by
            apply lintegral_congr_ae
            filter_upwards [hP'] with u hu
            rw [hu]
          _ = ∫⁻ u in E.val, f (P₀, Y u) ∂μ := by
            symm
            rw [heq ⟨E, h⟩ (fun z => f (P₀, z)) (hf.comp (measurable_const.prodMk measurable_id))]
            simp only [F, ite_eq_left h, r, p, dite_eq_left h, lintegral_const, Measure.restrict_apply_univ, mul_comm]
            rfl
          _ = _ := by
            apply lintegral_congr_ae
            filter_upwards [hP'] with u hu
            rw [hu]
      · apply hskip
        simp only [F, ite_eq_right h]
  refine ⟨H, r, p, G, hcode, hstop, hJoint, ?_, ?_, ?_⟩
  · have Hmp := (Measurable.measurePreserving
        (measurable_assembleMarkedSiblingRow.comp measurable_snd) _).comp hJoint
    rw [Measure.map_map (measurable_assembleMarkedSiblingRow.comp measurable_snd)
      (hH.prodMk (hP.prodMk hY))] at Hmp
    have Hread : (assembleMarkedSiblingRow ∘ Prod.snd) ∘ (fun u => (H u, (P u, Y u))) =
        finiteRetainedMarkedReadoutAt ℓ cutoff 0 0 a :=
      funext (assembleMarkedSiblingRow_eq_ambient ℓ cutoff a)
    rwa [Hread] at Hmp
  · intro E h
    change μ E.val ≠ 0 at h
    refine ⟨fun b => ?_, fun u _ hu => ?_, fun u w hu => ?_⟩
    · simpa only [p, dite_eq_left h] using hp₀ ⟨E, h⟩ b
    · simpa only [r, p, dite_eq_left h] using hphysical ⟨E, h⟩ u ((hcode u E).mp hu)
    · simp only [G, hu, F, ite_eq_left h]
  · intro u w hz
    cases hh : H u with
    | inl v => simp only [G, hh, F]
    | inr E =>
      have he : μ E.val = 0 := hz E hh
      simp only [G, hh, F, ite_eq_right (not_ne_iff.mpr he)]

/-- On one full-measure event, all live continuation codes of the
coupled sequence have positive mass. Addresses and sample indices
can therefore be selected from the observed genealogy. -/
theorem ae_ordinary_positive_continuation_codes
    {q : ℕ → NNReal} {W : Type*} [MeasurableSpace W] {μ : Measure W}
    {ell K : ℕ → ℕ} {m : ℕ → W → BMap}
    (hm : ∀ n, MeasurePreserving (m n) μ (boltzmannLaw q (ell n)))
    (H : ∀ (n : ℕ) (a : List Bool), BMap →
      Unit ⊕ FiniteStopCylinder layerAlgorithm (ell n) (SiblingContinuationStop (K n) a))
    (hH : ∀ n a u [Finite u.Dart] E, H n a u = Sum.inr E ↔ u ∈ E.val) :
    ∀ᵐ w ∂μ, ∀ n a E, H n a (m n w) = Sum.inr E → boltzmannLaw q (ell n) E.val ≠ 0 := by
  refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun a => ae_all_iff.mpr fun E => ?_
  by_cases he : boltzmannLaw q (ell n) E.val = 0
  · have hs : ∀ᵐ u ∂boltzmannLaw q (ell n), H n a u ≠ Sum.inr E := by
      filter_upwards [P64.ae_finiteDart_perimeter_boltzmannLaw q (ell n),
        measure_eq_zero_iff_ae_notMem.mp he] with u hu hE
      let : Finite u.Dart := hu.1
      exact fun h => hE ((hH n a u E).mp h)
    exact ((hm n).quasiMeasurePreserving.ae hs).mono fun _ hn h => (hn h).elim
  · exact ae_of_all _ fun _ _ => he

/-- Changing only the mass normalization of a marked readout
preserves the original integer split marks. -/
@[expose] def scaleMarkedReadoutMass (x : ℝ) (Z : RetainedMarkedReadout) : RetainedMarkedReadout :=
  (fun h a => x * Z.1 h a, Z.2)

theorem measurable_scaleMarkedReadoutMass (x : ℝ) : Measurable (scaleMarkedReadoutMass x) := by
  refine (Measurable.of_eval fun h => Measurable.of_eval fun a => ?_).prodMk measurable_snd
  exact measurable_const.mul ((measurable_pi_apply a).comp
    ((measurable_pi_apply h).comp measurable_fst))

/-- The measured readout of a filling can be drawn in its own mass
units and then converted to those of the ambient map. -/
theorem finiteRetainedMarkedReadout_change_mass (ell cutoff p : ℕ) (hp : 0 < p) (m : BMap) :
    scaleMarkedReadoutMass ((p : ℝ) / ell) (finiteRetainedMarkedReadout p cutoff m) =
      finiteRetainedMarkedReadout ell cutoff m := by
  classical
  by_cases hm : Finite m.Dart
  · simp only [scaleMarkedReadoutMass, finiteRetainedMarkedReadout, finiteRetainedMarkedReadoutAt,
      ite_eq_left hm, retainedMarkedReadout, zero_add, List.nil_append]
    exact Prod.ext (funext fun h => funext fun a =>
      (retainedLabelAt_change_normalization hp ell cutoff h m a).symm) rfl
  · simp only [scaleMarkedReadoutMass, finiteRetainedMarkedReadout, finiteRetainedMarkedReadoutAt,
      ite_eq_right hm, Pi.zero_apply, mul_zero]
    rfl

theorem measurePreserving_scaleMarkedReadoutMass
    {q : ℕ → NNReal} {ell cutoff p : ℕ} (hp : 0 < p) :
    MeasurePreserving (scaleMarkedReadoutMass ((p : ℝ) / ell))
      ((boltzmannLaw q p).map (finiteRetainedMarkedReadout p cutoff))
      ((boltzmannLaw q p).map (finiteRetainedMarkedReadout ell cutoff)) := by
  have H := measurable_scaleMarkedReadoutMass ((p : ℝ) / ell)
  refine ⟨H, ?_⟩
  rw [Measure.map_map H (measurable_finiteRetainedMarkedReadout p cutoff),
    show (scaleMarkedReadoutMass ((p : ℝ) / ell) ∘ finiteRetainedMarkedReadout p cutoff) =
      finiteRetainedMarkedReadout ell cutoff from funext (finiteRetainedMarkedReadout_change_mass ell cutoff p hp)]

/-- Sample the ordinary siblings in their continuation units. The
ambient joint law retains the stopped parent, the converted sibling
readouts and their integer marks. -/
theorem exists_measurePreserving_ordinary_coded_sibling_update_own_units
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ cutoff : ℕ} (hℓ : 0 < ℓ) {a : List Bool}
    {V : Type*} [MeasurableSpace V] {σ : Measure V} [IsProbabilityMeasure σ]
    {X : ℕ → V → RetainedMarkedReadout}
    (hX : ∀ p > 0, MeasurePreserving (X p) σ
      ((boltzmannLaw q p).map (finiteRetainedMarkedReadout p cutoff))) :
    let C := FiniteStopCylinder layerAlgorithm ℓ (SiblingContinuationStop cutoff a)
    let Y (u : BMap) (b : Bool) := finiteRetainedMarkedReadoutAt ℓ cutoff 0 0 (a ++ [b]) u
    ∃ (H : BMap → Unit ⊕ C) (r : C → ℕ) (p : C → Bool → ℕ)
      (G : BMap × (Bool → V) → Bool → RetainedMarkedReadout),
      (∀ u [Finite u.Dart] (E : C), H u = Sum.inr E ↔ u ∈ E.val) ∧
      (∀ u [Finite u.Dart], u.perimeter = 2 * ℓ →
        (H u ≠ Sum.inl () ↔ ∃ n j, SiblingContinuationStop cutoff a u n j)) ∧
      MeasurePreserving
        (fun z => (H z.1, (finiteMarkedParent ℓ cutoff a z.1, G z)))
        ((boltzmannLaw q ℓ).prod (Measure.pi fun _ : Bool => σ))
        ((boltzmannLaw q ℓ).map fun u => (H u, (finiteMarkedParent ℓ cutoff a u, Y u))) ∧
      MeasurePreserving
        (fun z => assembleMarkedSiblingRow (finiteMarkedParent ℓ cutoff a z.1, G z))
        ((boltzmannLaw q ℓ).prod (Measure.pi fun _ : Bool => σ))
        ((boltzmannLaw q ℓ).map (finiteRetainedMarkedReadoutAt ℓ cutoff 0 0 a)) ∧
      (∀ E : C, boltzmannLaw q ℓ E.val ≠ 0 → (∀ b, 0 < p E b) ∧
        (∀ u [Finite u.Dart], H u = Sum.inr E → SiblingContinuationReadout cutoff a u (r E) (p E)) ∧
        ∀ u w, H u = Sum.inr E →
          G (u, w) = fun b => ambientizeMarkedReadout (r E)
            (scaleMarkedReadoutMass ((p E b : ℝ) / ℓ) (X (p E b) (w b)))) ∧
      (∀ u w, (∀ E : C, H u = Sum.inr E → boltzmannLaw q ℓ E.val = 0) →
        G (u, w) = Y u) := by
  exact exists_measurePreserving_ordinary_coded_sibling_update hq hℓ
    (X := fun p v => scaleMarkedReadoutMass ((p : ℝ) / ℓ) (X p v)) fun p hp =>
      (measurePreserving_scaleMarkedReadoutMass hp).comp (hX p hp)

end GrowthFragmentationMartingales.T68R
