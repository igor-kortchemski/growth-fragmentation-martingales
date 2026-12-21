/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.MarkedSiblingSeed
public import GrowthFragmentationMartingales.Proofs.T68W.PointedMovingRows
public import GrowthFragmentationMartingales.Proofs.T68R.CodedSiblingUpdate

public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open GrowthFragmentationMartingales.T68 GrowthFragmentationMartingales.T68R
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

local instance : MeasurableSingletonClass Unit := ⟨fun u => by
  have he : ({u} : Set Unit) = univ := eq_univ_of_forall (fun v => Subsingleton.elim v u)
  rw [he]
  exact MeasurableSet.univ⟩

local instance {A B : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B] : MeasurableSingletonClass (A ⊕ B) :=
  ⟨fun a => by cases a <;> simp [measurableSet_sum_iff, preimage, Set.ofPred_eq_eq_singleton]⟩

/-- The probability law of a raw continuation at the selected
half-perimeter, before shifting height or restoring the prefix. -/
noncomputable def pointedSiblingRestartLaw (q : ℕ → NNReal) (p cutoff : ℕ) (tagged : Bool) :
    Measure RetainedMarkedReadout :=
  if tagged then (pointedBoltzmannLaw q p).map (fun u => finiteRetainedMarkedReadout p cutoff u.map)
  else (boltzmannLaw q p).map (finiteRetainedMarkedReadout p cutoff)

/-- Restoring a child's prefix and then removing it recovers the
finite readout in the child's own perimeter units. -/
theorem recoverRestartObservation_own_units {l p cutoff : ℕ} (hl : 0 < l) (hp : 0 < p)
    (r : ℕ) (V : ℕ → List Bool → ℝ) (m : BMap) :
    recoverRestartObservation r ((l : ℝ) / p)
      (restoreRestartPrefix r V (finiteRetainedMarkedReadout l cutoff m)) =
      finiteRetainedMarkedReadout p cutoff m := by
  rw [recoverRestartObservation_restoreRestartPrefix, ← finiteRetainedMarkedReadout_change_mass l cutoff p hp]
  apply Prod.ext
  · funext h a
    change (l : ℝ) / p * ((p : ℝ) / l * (finiteRetainedMarkedReadout p cutoff m).1 h a) = _
    have hl' : (l : ℝ) ≠ 0 := by positivity
    have hp' : (p : ℝ) ≠ 0 := by positivity
    field_simp
  · rfl

/-- On either kind of pointed cylinder, the selected raw sibling
observations have their independent laws in their own units. The
activation layer and both perimeters come from the same history. -/
theorem measure_pointedSibling_own_units_rectangle
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {l cutoff : ℕ} (hl : 0 < l) {a : List Bool}
    (E : PointedSiblingCylinder l cutoff a ⊕ AbsorbedSiblingCylinder l cutoff a) :
    ∃ (r n : ℕ) (p : Bool → ℕ) (tagged : Bool → Bool),
      (∀ b, 0 < p b) ∧
      (∀ u ∈ E.elim Subtype.val Subtype.val, FirstSettled u.map r n) ∧
      (∀ u ∈ E.elim Subtype.val Subtype.val, ∀ b, p b = siblingContinuationHalfPerim u.map cutoff a b) ∧
      (∀ F, E = Sum.inl F → ∀ u ∈ E.elim Subtype.val Subtype.val, ∀ b,
        tagged b = true ↔ ∃ i, pointedSlot layerAlgorithm u n i ∧
          retainedSlotAddress layerAlgorithm u.map cutoff n i = some (a ++ [b])) ∧
      (∀ b F, E = Sum.inr F → tagged b = false) ∧
      ∀ (C : Bool → Set RetainedMarkedReadout), (∀ b, MeasurableSet (C b)) →
        pointedBoltzmannLaw q l {u | u ∈ E.elim Subtype.val Subtype.val ∧ ∀ b,
          recoverRestartObservation r ((l : ℝ) / p b)
            (retainedMarkedReadout l cutoff 0 0 (a ++ [b]) u.map) ∈ C b} =
        pointedBoltzmannLaw q l (E.elim Subtype.val Subtype.val) *
          ∏ b, pointedSiblingRestartLaw q (p b) cutoff (tagged b) (C b) := by
  classical
  rcases E with E | E
  · obtain ⟨p, tag, restore, r, n, V, hn, htag, hrestore, hp, _, hperim, hrect⟩ :=
      measure_pointedSibling_ambient_rectangle_with_prefix hq E
    refine ⟨r, n, p, fun b => decide (tag b), hp, hn, hperim, ?_, fun _ _ h => (Sum.inl_ne_inr h).elim, ?_⟩
    · intro _ _ u hu b
      exact (decide_eq_true_iff).trans (htag u hu b)
    · intro C hC
      let D (b : Bool) := recoverRestartObservation r ((l : ℝ) / p b) ⁻¹' C b
      change pointedBoltzmannLaw q l {u | u ∈ E.val ∧ ∀ b,
        retainedMarkedReadout l cutoff 0 0 (a ++ [b]) u.map ∈ D b} =
          pointedBoltzmannLaw q l E.val * _
      rw [hrect D (fun b => measurable_recoverRestartObservation _ _ (hC b))]
      apply congrArg (pointedBoltzmannLaw q l E.val * ·)
      apply Finset.prod_congr rfl
      intro b _
      rw [hrestore b]
      have hpre :
          (fun m => finiteRetainedMarkedReadout l cutoff m) ⁻¹'
            (restoreRestartPrefix r (V b) ⁻¹' D b) =
          (fun m => finiteRetainedMarkedReadout (p b) cutoff m) ⁻¹' C b := by
        ext m
        exact iff_of_eq (congrArg (· ∈ C b) (recoverRestartObservation_own_units hl (hp b) r (V b) m))
      have hmeas : MeasurableSet (restoreRestartPrefix r (V b) ⁻¹' D b) :=
        measurable_restoreRestartPrefix _ _ (measurable_recoverRestartObservation _ _ (hC b))
      by_cases htag : tag b
      · simp only [pointedSiblingRestartLaw, htag, decide_true, ite_true]
        have hPt (j : ℕ) : Measurable (fun u : PMap => finiteRetainedMarkedReadout j cutoff u.map) :=
          fun _ _ => trivial
        rw [Measure.map_apply (hPt l) hmeas, Measure.map_apply (hPt (p b)) (hC b)]
        exact congrArg (pointedBoltzmannLaw q (p b))
          (congrArg (PMap.map ⁻¹' ·) hpre)
      · simp only [pointedSiblingRestartLaw, htag, decide_false, Bool.false_eq_true, ite_false]
        rw [Measure.map_apply (measurable_finiteRetainedMarkedReadout l cutoff) hmeas,
          Measure.map_apply (measurable_finiteRetainedMarkedReadout (p b) cutoff) (hC b), hpre]
  · obtain ⟨p, restore, r, n, V, hn, hrestore, hp, _, hperim, hrect⟩ :=
      measure_absorbedSibling_ambient_rectangle_with_prefix hq E
    refine ⟨r, n, p, fun _ => false, hp, hn, hperim, fun _ h => (Sum.inr_ne_inl h).elim, fun _ _ _ => rfl, ?_⟩
    intro C hC
    let D (b : Bool) := recoverRestartObservation r ((l : ℝ) / p b) ⁻¹' C b
    change pointedBoltzmannLaw q l {u | u ∈ E.val ∧ ∀ b,
      retainedMarkedReadout l cutoff 0 0 (a ++ [b]) u.map ∈ D b} =
        pointedBoltzmannLaw q l E.val * _
    rw [hrect D (fun b => measurable_recoverRestartObservation _ _ (hC b))]
    apply congrArg (pointedBoltzmannLaw q l E.val * ·)
    apply Finset.prod_congr rfl
    intro b _
    rw [hrestore b]
    have hmeas : MeasurableSet (restoreRestartPrefix r (V b) ⁻¹' D b) :=
      measurable_restoreRestartPrefix _ _ (measurable_recoverRestartObservation _ _ (hC b))
    simp only [pointedSiblingRestartLaw, Bool.false_eq_true, ite_false]
    rw [Measure.map_apply (measurable_finiteRetainedMarkedReadout l cutoff) hmeas,
      Measure.map_apply (measurable_finiteRetainedMarkedReadout (p b) cutoff) (hC b)]
    apply congrArg (boltzmannLaw q (p b))
    ext m
    exact iff_of_eq (congrArg (· ∈ C b) (recoverRestartObservation_own_units hl (hp b) r (V b) m))

/-- Project the child's integer-height observation in its own units
to the càdlàg binary path used by the moving-cutoff induction. -/
noncomputable def siblingReadoutBinaryPath (θ : ℝ) (D p : ℕ) (Z : RetainedMarkedReadout) :
    CadlagPath (cutoffAddresses D → ℝ) × Unit :=
  (CadlagPath.ofFun (fun t a => Z.1 ⌊(p : ℝ) ^ (θ - 1) * (t : ℝ)⌋₊ a.val), ())

theorem measurable_siblingReadoutBinaryPath (θ : ℝ) (D p : ℕ) :
    Measurable (siblingReadoutBinaryPath θ D p) := by
  apply Measurable.prodMk _ measurable_const
  apply CadlagPath.measurableEmbedding_evalRat.measurable_comp_iff.mp
  apply Measurable.of_eval
  intro t
  apply Measurable.of_eval
  intro a
  have he (Z : RetainedMarkedReadout) : CadlagPath.evalRat
      (⇑(siblingReadoutBinaryPath θ D p Z).1) t a =
        Z.1 ⌊(p : ℝ) ^ (θ - 1) * (Real.toNNReal t : ℝ)⌋₊ a.val := by
    have hc : IsCadlag (fun t : ℝ≥0 => fun a : cutoffAddresses D =>
        Z.1 ⌊(p : ℝ) ^ (θ - 1) * (t : ℝ)⌋₊ a.val) :=
      K4Clocks.isCadlag_natFloorPath _ (Real.rpow_nonneg (Nat.cast_nonneg p) _)
        (fun h (a : cutoffAddresses D) => Z.1 h a.val)
    exact congrFun (congrFun (CadlagPath.coe_ofFun hc) (Real.toNNReal t)) a
  change Measurable (fun Z => CadlagPath.evalRat (⇑(siblingReadoutBinaryPath θ D p Z).1) t a)
  simp_rw [he]
  exact (measurable_pi_apply a.val).comp ((measurable_pi_apply
      ⌊(p : ℝ) ^ (θ - 1) * (Real.toNNReal t : ℝ)⌋₊).comp
      (measurable_fst : Measurable (Prod.fst : RetainedMarkedReadout → ℕ → List Bool → ℝ)))

private theorem siblingReadoutBinaryPath_finite {m : BMap} [Finite m.Dart] (θ : ℝ) (D p K : ℕ) :
    siblingReadoutBinaryPath θ D p (finiteRetainedMarkedReadout p K m) =
      pairPath (fun m t (a : cutoffAddresses D) => retainedLabelPathAt θ K p m t a.val) (fun _ => ()) m := by
  simp only [siblingReadoutBinaryPath, finiteRetainedMarkedReadout, finiteRetainedMarkedReadoutAt,
    ite_eq_left ‹Finite m.Dart›, retainedMarkedReadout, retainedLabelPathAt, zero_add, List.nil_append, pairPath]

/-- At each positive restart perimeter the projected raw kernel is
exactly the finite map law used in the ordinary or pointed induction. -/
theorem map_pointedSiblingRestartLaw_binaryPath
    (q : ℕ → NNReal) (θ : ℝ) (D p K : ℕ) (tagged : Bool) :
    (pointedSiblingRestartLaw q p K tagged).map (siblingReadoutBinaryPath θ D p) =
      if tagged then (pointedBoltzmannLaw q p).map
        (pairPath (fun (u : PMap) t (a : cutoffAddresses D) => retainedLabelPathAt θ K p u.map t a.val)
          (fun _ => ()))
      else (boltzmannLaw q p).map
        (pairPath (fun m t (a : cutoffAddresses D) => retainedLabelPathAt θ K p m t a.val)
          (fun _ => ())) := by
  cases tagged
  · simp only [pointedSiblingRestartLaw, Bool.false_eq_true, ite_false]
    rw [Measure.map_map (measurable_siblingReadoutBinaryPath θ D p) (measurable_finiteRetainedMarkedReadout p K)]
    apply Measure.map_congr
    filter_upwards [P64.ae_finiteDart_boltzmannLaw q p] with m hm
    let : Finite m.Dart := hm
    exact siblingReadoutBinaryPath_finite θ D p K
  · simp only [pointedSiblingRestartLaw, ite_true]
    have hread : Measurable (fun u : PMap => finiteRetainedMarkedReadout p K u.map) := fun _ _ => trivial
    rw [Measure.map_map (measurable_siblingReadoutBinaryPath θ D p) hread]
    apply Measure.map_congr
    filter_upwards [ae_pointedBoltzmann_finiteDart q p] with u hu
    let : Finite u.map.Dart := hu
    exact siblingReadoutBinaryPath_finite θ D p K

private theorem map_pair_eq_bind_of_countable_history
    {W A E : Type*} [MeasurableSpace W] [MeasurableSpace A] [MeasurableSpace E]
    [Countable A] [MeasurableSingletonClass A] {μ : Measure W} [IsFiniteMeasure μ]
    {H : W → A} (hH : Measurable H) {Y : W → Bool → E}
    (hY : ∀ b, Measurable (fun w => Y w b))
    (Q : A → Bool → Measure E) [∀ a b, IsProbabilityMeasure (Q a b)]
    (hrect : ∀ a (T : Bool → Set E), (∀ b, MeasurableSet (T b)) →
      μ {w | H w = a ∧ ∀ b, Y w b ∈ T b} = μ (H ⁻¹' {a}) * ∏ b, Q a b (T b)) :
    μ.map (fun w => (H w, Y w false, Y w true)) =
      (μ.map H).bind (fun a => (Measure.dirac a).prod ((Q a false).prod (Q a true))) := by
  let F (w : W) := (H w, Y w false, Y w true)
  let R (a : A) := (Measure.dirac a).prod ((Q a false).prod (Q a true))
  have hF : Measurable F := hH.prodMk ((hY false).prodMk (hY true))
  have hR : Measurable R := measurable_of_countable R
  change μ.map F = (μ.map H).bind R
  apply Measure.ext_prod₃
  intro S T U hS hT hU
  rw [Measure.map_apply hF (hS.prod (hT.prod hU)), Measure.bind_apply (hS.prod (hT.prod hU)) hR.aemeasurable,
    lintegral_countable']
  let C (a : A) : Set W := {w | H w = a ∧ Y w false ∈ T ∧ Y w true ∈ U}
  have hpre : F ⁻¹' (S ×ˢ T ×ˢ U) = ⋃ a : S, C a := by
    ext w
    simp only [F, C, mem_preimage, mem_prod, mem_iUnion, mem_ofPred_eq, Subtype.exists]
    exact ⟨fun h => ⟨H w, h.1, rfl, h.2⟩, fun ⟨_, ha, he, hw⟩ => ⟨he ▸ ha, hw⟩⟩
  have hc (a : S) : MeasurableSet (C a) :=
    (hH (measurableSet_singleton a.val)).inter ((hY false hT).inter (hY true hU))
  have hd : Pairwise (fun a b : S => Disjoint (C a) (C b)) := by
    intro a b hab
    refine Set.disjoint_left.mpr fun w ha hb => hab (Subtype.ext ?_)
    exact ha.1.symm.trans hb.1
  rw [hpre, measure_iUnion hd hc, tsum_subtype S (fun a => μ (C a))]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ S
  · have he := hrect a (fun b => if b then U else T) (fun b => by cases b <;> simp [hT, hU])
    have hevent : {w | H w = a ∧ ∀ b, Y w b ∈ if b then U else T} = C a := by
      ext w
      exact and_congr_right (fun _ => ⟨fun h => ⟨h false, h true⟩,
        fun ⟨h₀, h₁⟩ b => by cases b <;> assumption⟩)
    rw [Set.indicator_of_mem ha, ← hevent, he, Fintype.prod_bool, Measure.map_apply hH (measurableSet_singleton a)]
    simp only [R, Measure.prod_prod, Measure.dirac_apply' _ hS, Set.indicator_of_mem ha,
      Pi.one_apply, one_mul, Bool.false_eq_true, ite_false, ite_true]
    ac_rfl
  · rw [Set.indicator_of_notMem ha]
    simp only [R, Measure.prod_prod, Measure.dirac_apply' _ hS, Set.indicator_of_notMem ha,
      zero_mul]

/-- For a fixed retained address, the actual stopped history and both
own-unit readouts realize the conditional product law. The empty
history has two constant zero readouts. -/
theorem exists_measurePreserving_pointedSibling_own_units
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {l cutoff : ℕ} (hl : 0 < l) (a : List Bool) :
    let C := PointedSiblingCylinder l cutoff a ⊕ AbsorbedSiblingCylinder l cutoff a
    let A := Unit ⊕ C
    ∃ (H : PMap → A) (r n : C → ℕ) (p : C → Bool → ℕ) (tagged : C → Bool → Bool),
      (∀ E b, 0 < p E b) ∧ (∀ E b F, E = Sum.inr F → tagged E b = false) ∧
      (∀ E F, E = Sum.inl F → ∀ u ∈ E.elim Subtype.val Subtype.val, ∀ b,
        tagged E b = true ↔ ∃ i, pointedSlot layerAlgorithm u (n E) i ∧
          retainedSlotAddress layerAlgorithm u.map cutoff (n E) i = some (a ++ [b])) ∧
      (∀ᵐ u ∂pointedBoltzmannLaw q l,
        (∀ E : C, H u = Sum.inr E ↔ u ∈ E.elim Subtype.val Subtype.val) ∧
        (H u ≠ Sum.inl () ↔ ∃ j k, SiblingContinuationStop cutoff a u.map j k) ∧
        ∀ E, H u = Sum.inr E →
          FirstSettled u.map (r E) (n E) ∧
            ∀ b, p E b = siblingContinuationHalfPerim u.map cutoff a b) ∧
      let Y (u : PMap) (b : Bool) : RetainedMarkedReadout :=
        (H u).elim (fun _ => (0, fun _ _ _ _ => false)) fun E =>
          recoverRestartObservation (r E) ((l : ℝ) / p E b)
            (retainedMarkedReadout l cutoff 0 0 (a ++ [b]) u.map)
      let Q (z : A) (b : Bool) : Measure RetainedMarkedReadout :=
        z.elim (fun _ => Measure.dirac (0, fun _ _ _ _ => false))
          (fun E => pointedSiblingRestartLaw q (p E b) cutoff (tagged E b))
      MeasurePreserving (fun u => (H u, Y u false, Y u true)) (pointedBoltzmannLaw q l)
        (((pointedBoltzmannLaw q l).map H).bind fun z =>
          (Measure.dirac z).prod ((Q z false).prod (Q z true))) := by
  intro C A
  classical
  let μ := pointedBoltzmannLaw q l
  let : IsProbabilityMeasure μ :=
    N12.pointedBoltzmannLaw_prob q hl (P63.partWpt_pos hq hl) (P63.partWpt_ne_top hq hl).lt_top
  obtain ⟨H, hH, hc⟩ := exists_measurable_pointedSibling_selected_code q l cutoff a
  choose r n p tagged hp hn hmass hlive htag hrect using
    fun E : C => measure_pointedSibling_own_units_rectangle hq hl E
  let Y (u : PMap) (b : Bool) : RetainedMarkedReadout :=
    (H u).elim (fun _ => (0, fun _ _ _ _ => false)) fun E =>
      recoverRestartObservation (r E) ((l : ℝ) / p E b)
        (retainedMarkedReadout l cutoff 0 0 (a ++ [b]) u.map)
  let Q (z : A) (b : Bool) : Measure RetainedMarkedReadout :=
    z.elim (fun _ => Measure.dirac (0, fun _ _ _ _ => false))
      (fun E => pointedSiblingRestartLaw q (p E b) cutoff (tagged E b))
  have hY (b : Bool) : Measurable (fun u => Y u b) := fun _ _ => trivial
  have hprob (z : A) (b : Bool) : IsProbabilityMeasure (Q z b) := by
    rcases z with _ | E
    · change IsProbabilityMeasure (Measure.dirac _)
      infer_instance
    · change IsProbabilityMeasure (pointedSiblingRestartLaw q (p E b) cutoff (tagged E b))
      cases tagged E b
      · simp only [pointedSiblingRestartLaw, Bool.false_eq_true, ite_false]
        let : IsProbabilityMeasure (boltzmannLaw q (p E b)) := P64.isProbabilityMeasure_boltzmannLaw hq (hp E b)
        exact (Measure.isProbabilityMeasure_map_iff (measurable_finiteRetainedMarkedReadout _ _).aemeasurable).2
          inferInstance
      · simp only [pointedSiblingRestartLaw, ite_true]
        let : IsProbabilityMeasure (pointedBoltzmannLaw q (p E b)) :=
          N12.pointedBoltzmannLaw_prob q (hp E b) (P63.partWpt_pos hq (hp E b))
            (P63.partWpt_ne_top hq (hp E b)).lt_top
        have hread : Measurable (fun u : PMap => finiteRetainedMarkedReadout (p E b) cutoff u.map) :=
          fun _ _ => trivial
        exact (Measure.isProbabilityMeasure_map_iff hread.aemeasurable).2 inferInstance
  refine ⟨H, r, n, p, tagged, hp, htag, hlive, hc.mono (fun u hu => ⟨hu.1, hu.2, fun E he =>
    ⟨hn E u ((hu.1 E).mp he), hmass E u ((hu.1 E).mp he)⟩⟩), ?_⟩
  change MeasurePreserving (fun u => (H u, Y u false, Y u true)) μ _
  refine ⟨hH.prodMk ((hY false).prodMk (hY true)), map_pair_eq_bind_of_countable_history hH hY Q ?_⟩
  intro z T hT
  rcases z with ⟨⟩ | E
  · let z₀ : RetainedMarkedReadout := (0, fun _ _ _ _ => false)
    by_cases h : ∀ b, z₀ ∈ T b
    · have he : {w | H w = Sum.inl () ∧ ∀ b, Y w b ∈ T b} = H ⁻¹' {Sum.inl ()} := by
        ext w
        simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff]
        exact ⟨And.left, fun hw => ⟨hw, by simp only [Y, hw, Sum.elim_inl]; exact h⟩⟩
      rw [he]
      have hq₀ (b : Bool) : Q (Sum.inl ()) b (T b) = 1 := by
        change Measure.dirac z₀ (T b) = 1
        rw [Measure.dirac_apply_of_mem (h b)]
      simp only [hq₀, Finset.prod_const_one, mul_one]
    · have he : {w | H w = Sum.inl () ∧ ∀ b, Y w b ∈ T b} = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 fun w hw => h ?_
        simpa only [Y, hw.1, Sum.elim_inl] using hw.2
      obtain ⟨b, hb⟩ := not_forall.mp h
      rw [he, measure_empty, Finset.prod_eq_zero (Finset.mem_univ b)]
      · exact (mul_zero _).symm
      · change Measure.dirac z₀ (T b) = 0
        rw [Measure.dirac_apply' _ (hT b), Set.indicator_of_notMem hb]
  · have hcode : (H ⁻¹' {Sum.inr E}) =ᵐ[μ] E.elim Subtype.val Subtype.val :=
      hc.mono fun u hu => propext (hu.1 E)
    have hrow : {u | H u = Sum.inr E ∧ ∀ b, Y u b ∈ T b} =ᵐ[μ]
        {u | u ∈ E.elim Subtype.val Subtype.val ∧ ∀ b,
          recoverRestartObservation (r E) ((l : ℝ) / p E b)
            (retainedMarkedReadout l cutoff 0 0 (a ++ [b]) u.map) ∈ T b} := by
      filter_upwards [hc] with u hu
      apply propext
      simp only [← hu.1 E]
      exact and_congr_right (fun he => by simp only [Y, he, Sum.elim_inr])
    rw [measure_congr hrow, measure_congr hcode]
    exact hrect E T hT

end GrowthFragmentationMartingales.T68W
