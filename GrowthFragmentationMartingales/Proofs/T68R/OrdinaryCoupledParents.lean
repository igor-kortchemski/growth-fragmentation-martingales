/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.OrdinaryParentGeometry
public import GrowthFragmentationMartingales.Proofs.T68R.OrdinaryCellGeometry
public import GrowthFragmentationMartingales.Proofs.T68R.ConditionalSuccessor

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

open P63 T68 T68W K4InverseSampling N5 N6 N21

/-- At a certified map split the coordinate convergence from the
calibrated mesh is convergence of the stopped-parent observation. -/
theorem tendsto_stoppedRestartParent_of_readout
    {P : ℕ → StoppedRestartParent} {G : StoppedRestartParent}
    (hflag : ∀ᶠ n in atTop, (P n).1 = true) (hG : G.1 = true)
    (ht : Tendsto (fun n => (P n).2.1) atTop (𝓝 G.2.1))
    (hsize : ∀ i, Tendsto (fun n => (P n).2.2.1 i) atTop (𝓝 (G.2.2.1 i)))
    (hroot : J1Tendsto (fun n t => (P n).2.2.2 t) G.2.2.2) :
    Tendsto P atTop (𝓝 G) := by
  have H : Tendsto (fun n => (P n).1) atTop (𝓝 G.1) := by
    refine tendsto_const_nhds.congr' ?_
    exact hflag.mono fun _ h => hG.trans h.symm
  have hsize' : Tendsto (fun n => (P n).2.2.1) atTop (𝓝 G.2.2.1) :=
    tendsto_pi_nhds.mpr hsize
  exact H.prodMk_nhds (ht.prodMk_nhds (hsize'.prodMk_nhds
    (CadlagPath.tendsto_nhds_iff_j1Tendsto.mpr hroot)))

/-- The common root clock controls the whole finite-depth fallback
when the uncoded history has no surviving proper address. -/
theorem tendsto_fallback_of_inactive_parent
    (θ : ℝ) (D : ℕ) {m : ℕ → BMap} (hm : ∀ n, Finite (m n).Dart) (ℓ K : ℕ → ℕ)
    (P : StoppedRestartParent) (hP : P.1 = false)
    (hroot : J1Tendsto (fun n t => retainedLabelPathAt θ (K n) (ℓ n) (m n) t []) P.2.2.2)
    (hn : ∀ᶠ n in atTop, ∀ t a, a ≠ [] → retainedLabelPathAt θ (K n) (ℓ n) (m n) t a = 0) :
    Tendsto (fun n => sampledMarkedPath θ (ℓ n) (D + 1) (finiteRetainedMarkedReadout (ℓ n) (K n) (m n)))
      atTop (𝓝 (joinedRestartPath θ D (P, ⟨0, IsCadlag.const⟩, ⟨0, IsCadlag.const⟩))) := by
  apply CadlagPath.tendsto_nhds_iff_j1Tendsto.mpr
  let : ∀ n, Finite (m n).Dart := hm
  obtain ⟨clock, hc, hr⟩ := hroot
  have he (n : ℕ) := sampleMarkedBinary_eq_retainedLabelPathAt θ (ℓ n) (K n) (D + 1) (m n)
  change J1Tendsto (fun n => sampleMarkedBinary θ (ℓ n) (D + 1) (finiteRetainedMarkedReadout (ℓ n) (K n) (m n)))
    (joinedRestartReadout θ D (P, ⟨0, IsCadlag.const⟩, ⟨0, IsCadlag.const⟩))
  simp_rw [he]
  refine j1Tendsto_cutoffAddresses_of_no_split_on_compacts _ hc hr
    (fun n t a ha => by rw [ha]) ?_ (fun _ => hn.mono fun _ hw t _ a ha => hw t a.val ha) ?_
  · intro t a ha
    unfold joinedRestartReadout
    cases h : cutoffAddresses_succ_equiv D a with
    | none => rfl
    | some z =>
      have h' := (cutoffAddresses_succ_equiv D).symm_apply_apply a
      rw [h] at h'
      have H := cutoffAddresses_succ_equiv_symm_some_val D z.1 z.2
      exact (List.cons_ne_nil _ _ ((H.symm.trans (congrArg Subtype.val h')).trans ha)).elim
  · intro t a ha
    unfold joinedRestartReadout
    cases h : cutoffAddresses_succ_equiv D a with
    | none =>
      have h' := (cutoffAddresses_succ_equiv D).symm_apply_apply a
      rw [h] at h'
      exact (ha ((congrArg Subtype.val h').symm.trans (cutoffAddresses_succ_equiv_symm_none_val D))).elim
    | some z => simp only [hP, Bool.false_eq_true, ite_false]

/-- Every realized positive-mass stopped code is certified on the
coupling. At finite maps of the specified perimeter this certifies
every realized sibling continuation stop. -/
theorem ae_certify_realized_continuations
    {W : Type*} [MeasurableSpace W] {μ : Measure W} {q : ℕ → NNReal}
    {X : ℕ → W → BMap} {ℓ K : ℕ → ℕ}
    (hX : ∀ n, MeasurePreserving (X n) μ (boltzmannLaw q (ℓ n)))
    {A : ℕ → Set W}
    {H : ∀ n, W → Unit ⊕ FiniteStopCylinder layerAlgorithm (ℓ n) (SiblingContinuationStop (K n) [])}
    (hH : ∀ n w [Finite (X n w).Dart] E, H n w = Sum.inr E ↔ X n w ∈ E.val)
    (hA : ∀ n w, w ∈ A n ↔ ∃ z, H n w = Sum.inr z ∧ boltzmannLaw q (ℓ n) z.val ≠ 0) :
    ∀ᵐ w ∂μ, ∀ n, (∃ i j, SiblingContinuationStop (K n) [] (X n w) i j) → w ∈ A n := by
  have hmap (n : ℕ) := (hX n).quasiMeasurePreserving.ae (P64.ae_finiteDart_perimeter_boltzmannLaw q (ℓ n))
  have hpos (n : ℕ) : ∀ᵐ w ∂μ, ∀ E : FiniteStopCylinder layerAlgorithm (ℓ n) (SiblingContinuationStop (K n) []),
      X n w ∈ E.val → boltzmannLaw q (ℓ n) E.val ≠ 0 := by
    refine ae_all_iff.mpr fun E => ?_
    by_cases h : boltzmannLaw q (ℓ n) E.val = 0
    · exact ((hX n).quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.mp h)).mono
        fun _ hn he => (hn he).elim
    · exact ae_of_all _ fun _ _ => h
  filter_upwards [ae_all_iff.mpr hmap, ae_all_iff.mpr hpos] with w hw hp n h
  obtain ⟨i, j, hs⟩ := h
  let : Finite (X n w).Dart := (hw n).1
  let E : FiniteStopCylinder layerAlgorithm (ℓ n) (SiblingContinuationStop (K n) []) :=
    ⟨{u | (layerAlgorithm.explore (X n w) i).Same (layerAlgorithm.explore u i)},
      X n w, (hw n).1, i, j, (hw n).2, hs, rfl⟩
  have he : X n w ∈ E.val := same_refl _
  exact (hA n w).mpr ⟨E, (hH n w E).mpr he, hp n E he⟩

/-- The properties of the limit parent as seen by the peeling
clock. The inactive alternative includes a live undershoot. -/
def OrdinaryCellMeshParent (P : StoppedRestartParent) (F G : Path)
    (ζ : ℝ≥0∞) (clock : ℝ≥0 → ℝ≥0) (b : ℝ) : Prop :=
  (∀ t, P.2.2.2 t = if (t : ℝ≥0∞) < watchRetainedStop b b G then G t else 0) ∧
  (P.1 = true →
    ∃ s > 0, s ∈ beforeAbsorption ζ ∧ WatchRetainedSplit b b F s ∧
      (∀ r < s, ¬ WatchRetainedSplit b b F r) ∧ P.2.1 = clock s ∧ 0 < P.2.1 ∧
      P.2.2.1 = (fun i => if i then drop F s else F s) ∧
      (∀ t < P.2.1, b ≤ P.2.2.2 t) ∧ (∀ t ≥ P.2.1, P.2.2.2 t = 0)) ∧
  (P.1 = false → ∃ T, F T < b ∧ ∀ t ≤ T, ¬ WatchRetainedSplit b b F t)

/-- Assemble the successor matching on a single calibrated coupling.
The map test is derived from the certified continuation codes. -/
theorem nonempty_ordinaryParentMatch_of_calibrated_mesh
    {q : ℕ → NNReal} {c γ θ b : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) (hb : 0 < b) (D : ℕ)
    {W : Type} [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
    {ℓ K : ℕ → ℕ} (hℓ : ∀ n, 0 < ℓ n) (hℓInf : Tendsto ℓ atTop atTop)
    (hK : Tendsto (fun n => (K n : ℝ) / ℓ n) atTop (𝓝 b))
    {m : ℕ → W → BMap} (hmap : ∀ n, MeasurePreserving (m n) μ (boltzmannLaw q (ℓ n)))
    {F G : W → Path} {ζ : W → ℝ≥0∞} {clock : W → ℝ≥0 → ℝ≥0}
    {v : ℕ → ℝ≥0} (hv : ∀ n, 0 < v n) (hvInf : Tendsto v atTop atTop)
    {P : W → StoppedRestartParent} {R : ℝ → ProbabilityMeasure (BinaryDepthObservation D)}
    {S : Set ℝ} {Y : ProbabilityMeasure (BinaryDepthObservation (D + 1))}
    (hmesh : ∀ᵐ w ∂μ, (∀ n, Finite (m n w).Dart) ∧ IsCadlag (F w) ∧ RegularWatchCutoff b (F w) ∧
      ContinuousOn (clock w) (beforeAbsorption (ζ w)) ∧
      J1Tendsto (fun n => meshPath (v n) (fun j => (layerAlgorithm.perimLargest (m n w) j : ℝ) / ℓ n)) (F w) ∧
      (∀ T ∈ beforeAbsorption (ζ w), TendstoUniformlyOn (fun n => meshPath (v n) (fun j =>
        (layerWatchHeight (m n w) EdgePeelingAlgorithm.pickLargest j : ℝ≥0) /
          Real.toNNReal ((ℓ n : ℝ) ^ (θ - 1)))) (clock w) atTop (Iic T)) ∧
      J1Tendsto (fun n t => retainedLabelPathAt θ (K n) (ℓ n) (m n w) t [])
        (fun t => if (t : ℝ≥0∞) < watchRetainedStop b b (G w) then G w t else 0))
    (hwin : ∀ᵐ w ∂μ, ∀ k : ℕ, ∀ i : Bool, ∀ᶠ n in atTop, ∀ t j,
      RetainedSplitSlot layerAlgorithm (K n) [] i (m n w) (t + 1) j →
      ((k : ℝ) + 1)⁻¹ * ℓ n ≤ daughterHalfPerim (m n w) (t + 1) j 0 →
      (daughterHalfPerim (m n w) (t + 1) j 0 : ℝ) ≤ ((k : ℝ) + 1) * ℓ n →
      ¬ DaughterWindowBad (m n w) (t + 1) j (((k : ℝ) + 1)⁻¹ * ℓ n))
    (hparent : ∀ᵐ w ∂μ, OrdinaryCellMeshParent (P w) (F w) (G w) (ζ w) (clock w) b)
    (hsep : ∀ᵐ w ∂μ, (P w).1 = true →
      (∀ i, b / (P w).2.2.1 i ∈ S) ∧
      ∀ᵐ z ∂((R (b / (P w).2.2.1 false) : Measure (BinaryDepthObservation D)).prod
        (R (b / (P w).2.2.1 true) : Measure (BinaryDepthObservation D))),
        ∀ (i j : cutoffAddresses D) t, (P w).2.1 < t →
          drop (fun r => fromBirthPath (P w).2.1
            (restartAgePath θ D (P w, z.1.1, z.2.1) false) r i) t = 0 ∨
          drop (fun r => fromBirthPath (P w).2.1
            (restartAgePath θ D (P w, z.1.1, z.2.1) true) r j) t = 0)
    (hcell : ∀ (f : CadlagPath (cutoffAddresses (D + 1) → ℝ) → ℝ≥0∞), Measurable f →
      (∫⁻ z : BinaryDepthObservation (D + 1), f z.1 ∂(Y : Measure (BinaryDepthObservation (D + 1)))) =
        ∫⁻ w, ∫⁻ z : BinaryDepthObservation D × BinaryDepthObservation D,
          f (joinedRestartPath θ D (P w, z.1.1, z.2.1))
        ∂((R (b / (P w).2.2.1 false) : Measure (BinaryDepthObservation D)).prod
          (R (b / (P w).2.2.1 true) : Measure (BinaryDepthObservation D))) ∂μ) :
    Nonempty (OrdinaryParentMatch μ θ D (ordinaryBinaryDepthObservationLaw hq D) R S
      (fun n => ordinaryBinaryDepthObservationLaw hq (D + 1) (ℓ n) (K n)) Y) := by
  classical
  choose H T p A hH hT hp hA hcode hcert hphysical htest using fun n =>
    exists_ordinary_map_test_on_coupling hq D (hℓ n) (K := K n) (hmap n)
  let X (n : ℕ) (w : W) :=
    sampledMarkedPath θ (ℓ n) (D + 1) (finiteRetainedMarkedReadout (ℓ n) (K n) (m n w))
  have hX (n : ℕ) : Measurable (X n) := (measurable_sampledMarkedPath θ _ _).comp
    ((measurable_finiteRetainedMarkedReadout _ _).comp (hmap n).measurable)
  have hc := ae_certify_realized_continuations hmap hcode hcert
  have hK' : Tendsto (fun n => ((K n : ℝ) + 1) / ℓ n) atTop (𝓝 b) := by
    simpa only [add_div, add_zero, Function.comp_def] using hK.add (tendsto_one_div_atTop_nhds_zero_nat.comp hℓInf)
  have hactive : ∀ᵐ w ∂μ, (P w).1 = true →
      (∀ᶠ n in atTop, w ∈ A n) ∧
      Tendsto (fun n => T n w) atTop (𝓝 (P w)) ∧
      (∀ i, b < (P w).2.2.1 i ∧
        Tendsto (fun n => (p n i w : ℝ) / ℓ n) atTop (𝓝 ((P w).2.2.1 i))) ∧
      0 < (P w).2.1 ∧ (∀ t < (P w).2.1, b ≤ (P w).2.2.2 t) ∧
      (∀ t ≥ (P w).2.1, (P w).2.2.2 t = 0) ∧
      (∀ᶠ n in atTop, (∀ t < (T n w).2.1, b / 2 ≤ (T n w).2.2.2 t) ∧
        (T n w).2.2.2 (T n w).2.1 = 0) := by
    filter_upwards [hmesh, hwin, hparent, hc] with w h hw hP hce
    intro htrue
    obtain ⟨hm, hg, hreg, hcc, hJ, hclock, hroot⟩ := h
    let : ∀ n, Finite (m n w).Dart := hm
    obtain ⟨s, hs, hz, hsplit, hfirst, ht, htpos, hsize, hlive, hstop⟩ := hP.2.1 htrue
    obtain ⟨align, halign, hu⟩ := hJ
    obtain ⟨hC, hdate, hmass, hT⟩ := tendsto_certified_parent_of_first_watchSplit hm hℓ hℓInf hθ hv hvInf hg
      halign hcc hb hreg hK hs hz hsplit hfirst (fun n => hce n)
      (fun n hn => by
        obtain ⟨r, _, _, hflag, hdate, hsize, hrow, hroot⟩ := hphysical n w hn
        exact ⟨r, hflag, hdate, hsize, hrow, hroot⟩) hw hu hclock
    rw [← ht] at hdate
    have hmass' (i : Bool) : Tendsto (fun n => (p n i w : ℝ) / ℓ n) atTop (𝓝 ((P w).2.2.1 i)) := by
      rw [hsize]
      exact hmass i
    have hsize' (i : Bool) : Tendsto (fun n => (T n w).2.2.1 i) atTop (𝓝 ((P w).2.2.1 i)) :=
      (hmass' i).congr' (hT.mono fun _ h => (congrFun h.2.1 i).symm)
    have hroot' := j1Tendsto_of_eventually_eq_rows hroot
      (hT.mono fun _ h t => h.2.2.1 t)
    rw [← funext hP.1] at hroot'
    refine ⟨hC, tendsto_stoppedRestartParent_of_readout (hT.mono fun _ h => h.1)
      htrue hdate hsize' hroot', fun i => ⟨?_, hmass' i⟩, htpos, hlive, hstop, ?_⟩
    · rw [hsize]
      exact Bool.rec (hsplit.2 s le_rfl) hsplit.1 i
    · filter_upwards [hT, hK'.eventually_const_lt (half_lt_self hb)] with n h hn
      exact ⟨fun t ht => hn.le.trans (h.2.2.2.1 t ht), h.2.2.2.2⟩
  refine ⟨{
    perimeter := fun i n => p n i
    cutoff := fun n _ => K n
    fraction := fun i w => b / (P w).2.2.1 i
    parent := T
    limitParent := P
    fallback := X
    certified := A
    measurable_perimeter := fun i n => hp n i
    measurable_cutoff := fun _ => measurable_const
    measurable_parent := hT
    measurable_fallback := hX
    measurableSet_certified := hA
    active_match := hactive.mono fun _ h ht => ⟨(h ht).2.1, (h ht).1⟩
    inactive_match := ?_
    active_regular := ?_
    map_test := htest
    cell_test := hcell }⟩
  · filter_upwards [hmesh, hparent] with w h hP
    intro hfalse
    obtain ⟨hm, hg, hreg, _, hJ, _, hroot⟩ := h
    let : ∀ n, Finite (m n w).Dart := hm
    obtain ⟨t, hsmall, hno⟩ := hP.2.2 hfalse
    obtain ⟨align, _, hu⟩ := hJ
    have hnoc := eventually_uncertified_of_no_split hm hℓ hv
      (P := fun n => w ∈ A n) (p := fun n i => p n i w) (fun n hn => by
        obtain ⟨r, _, _, _, _, _, hrow, _⟩ := hphysical n w hn
        exact ⟨r, hrow⟩) hg (hu t) hb hreg hK hK' hno hsmall
    rw [← funext hP.1] at hroot
    exact ⟨hnoc.mono fun _ h => h.1, tendsto_fallback_of_inactive_parent θ D hm ℓ K (P w) hfalse
      hroot (hnoc.mono fun _ h => h.2 θ)⟩
  · filter_upwards [hactive, hsep] with w ha hs
    intro ht
    obtain ⟨_, _, hmass, hdate, hlive, hstop, hroot⟩ := ha ht
    obtain ⟨had, hsep⟩ := hs ht
    refine ⟨fun i => ?_, hdate, fun i => hb.trans (hmass i).1,
      ⟨b / 2, half_pos hb, fun t ht => (half_lt_self hb).le.trans (hlive t ht),
        hstop, hroot.mono fun _ h => h.1, hroot.mono fun _ h => h.2⟩, hsep⟩
    obtain ⟨hinf, hfrac, _⟩ :=
      tendsto_inherited_cutoff_at_continuation_perimeters hℓInf (hb.trans (hmass i).1) (hmass i).2 hK
    exact ⟨had i, hinf, hfrac⟩

/-- The selected cell parent has the required peeling-clock geometry
on both the split event and its complement. -/
theorem ordinaryCellMeshParent_of_raw
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (e : ℕ → JumpCutIndex) (he : Function.Surjective e)
    (θ : ℝ) {a v : ℝ≥0} (ha : 0 < a) (hv : 0 < v) {b : ℝ} (hb : 0 < b) (w : Ω) :
    let d := drivingArray hξ w []
    let g := cell (1 - θ) 1 (ξ w) (ζ w) []
    let F (t : ℝ≥0) := cellProcess (-θ) 1 (ξ w []) (ζ w []) (a * t)
    let G (t : ℝ≥0) := g (v * t)
    let Z := lampertiTotal (-θ) (ξ w []) (ζ w []) / a
    let C := calibratedHeight θ (ξ w []) a v
    IsCadlag g → IsCadlag F → RegularWatchCutoff b g → SmallBeforeAbsorption Z F →
    OrdinaryCellMeshParent (ordinaryCellParent θ v e zero_lt_one b d) F G Z C b := by
  intro d g F G Z C hg hF hreg hend
  have hG := isCadlag_mul_time hg v
  let P := ordinaryCellParent θ v e zero_lt_one b d
  cases h : ordinaryRawSplitIndex e 1 b d with
  | none =>
    have hno := (ordinaryRawSplitIndex_eq_none_iff (hξ.isDriver []) e he w zero_lt_one hb hg hreg).mp h
    have hflag : P.1 = false := by simp only [P, ordinaryCellParent, h]
    refine ⟨?_, fun ht => by rw [hflag] at ht; contradiction, fun _ => ?_⟩
    · intro t
      have hstop : ((v * t : ℝ≥0) : ℝ≥0∞) < watchRetainedStop b b g ↔
          (t : ℝ≥0∞) < watchRetainedStop b b G := by
        rw [lt_watchRetainedStop_iff hg hb, lt_watchRetainedStop_iff hG hb]
        refine and_congr ⟨fun h r hr => h _ (mul_le_mul_of_nonneg_left hr hv.le), ?_⟩ ⟨?_, ?_⟩
        · intro h r hr
          have hr' : r / v ≤ t := (div_le_iff₀ hv).mpr (by rwa [mul_comm])
          have H := h _ hr'
          change b < g (v * (r / v)) at H
          rwa [mul_comm v, div_mul_cancel₀ _ hv.ne'] at H
        · intro h r hr hs
          exact h _ (mul_le_mul_of_nonneg_left hr hv.le) ((watchRetainedSplit_mul_time hv hg r).mp hs)
        · intro h r hr hs
          exact hno r hs
      simp only [ordinaryCellParent, h]
      have hc := CadlagPath.coe_ofFun (isCadlag_mul_time (isCadlag_eraseAt hg (watchRetainedStop b b g)) v)
      have ht := congrFun hc t
      change _ = if ((v * t : ℝ≥0) : ℝ≥0∞) < watchRetainedStop b b g then G t else 0 at ht
      exact ht.trans (if_congr hstop rfl rfl)
    · obtain ⟨T, hT, _, ht⟩ := hend b hb
      refine ⟨T, (le_abs_self _).trans_lt (ht T le_rfl), ?_⟩
      intro t ht hs
      have he := calibratedHeight_watchSplit_iff (d := d) ha hv b hF hG
        t ((ENNReal.coe_le_coe.mpr ht).trans_lt hT)
      have H := (watchRetainedSplit_mul_time hv hg (C t)).mp (he.2.2.mpr hs)
      exact hno _ H
  | some n =>
    have hc := (ordinaryRawSplitIndex_eq_some_iff e 1 b d n).mp h
    obtain ⟨hs, hz, hsplit, hfirst, ht, hdate, hpos, hm, hr, hlive, hstop⟩ :=
      ordinaryCellParent_first_peel_watchSplit ha hv hb e hc hF hG
    exact ⟨hr, fun _ => ⟨_, hs, hz, hsplit, hfirst, hdate, hpos, hm, hlive, hstop⟩,
      fun hf => by change P.1 = false at hf; rw [ht] at hf; contradiction⟩

end GrowthFragmentationMartingales.T68R
