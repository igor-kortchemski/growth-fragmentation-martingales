/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.DepthZeroLaw
public import GrowthFragmentationMartingales.Proofs.T68R.MovingDepthZero
public import GrowthFragmentationMartingales.Proofs.T68R.RandomCutoffCoupling
public import GrowthFragmentationMartingales.Proofs.T68R.CellReadoutMeasurable
public import GrowthFragmentationMartingales.Proofs.T68R.CutoffSequence

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

open T68

/-- Apply the ordinary stopped-root coupling to the actual depth-zero
coordinates used by the finite-depth induction. -/
theorem tendstoInLaw_ordinary_binary_depthZero
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ+3/2)) (hm : cm.IsShiftOf cL (θ+1/2))
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} {Y : Ω → Ulam → Path} {L : Ω → Ulam → ℝ≥0∞}
    (hy : IsDriver cL (fun w => Y w []) (fun w => L w []) μ)
    {Ωp : Type} [MeasurableSpace Ωp] {μp : Measure Ωp} {yp : Ωp → Path} {ζp : Ωp → ℝ≥0∞}
    (hyp : IsDriver cp yp ζp μp)
    {Ωm : Type} [MeasurableSpace Ωm] {μm : Measure Ωm} {ym : Ωm → Path} {ζm : Ωm → ℝ≥0∞}
    (hym : IsDriver cm ym ζm μm)
    {b : ℝ} (hb : 0 < b)
    (hreg : ∀ᵐ w ∂μ, RegularWatchCutoff b
      (fun t => cellProcess (-θ) 1 (Y w []) (L w []) ((cq c θ).toNNReal*t)))
    (hstart : ∀ᵐ w ∂μ, b < cellProcess (-θ) 1 (Y w []) (L w []) 0)
    (hcell : ∀ᵐ w ∂μ, ∃ P : ℝ, 0 ≤ P ∧
      jumpPowerSum (cell (1-θ) 1 (Y w) (L w) []) P ⊤ ≠ ⊤ ∧
      IsCadlag (cell (1-θ) 1 (Y w) (L w) []) ∧
      (∀ j : ℕ, IsCadlag (Y w [j])) ∧ (∀ j : ℕ, Y w [j] 0 = 0) ∧
      (∀ j : ℕ, 0 < L w [j]) ∧ (∀ t, (retainedBirths (1-θ) 1 b (Y w) (L w) t).Finite))
    (hZ : AEPath μ (fun w t (a : cutoffAddresses 0) =>
      scaledCellBinaryReadoutAt q c γ θ Y L b w t a.val)) :
    TendstoInLaw atTop (fun n => boltzmannLaw q (n + 1))
      (fun n m t (a : cutoffAddresses 0) => retainedLabelPathAt θ (perimeterCutoff b (n + 1))
        (n + 1) m t a.val)
      μ (fun w t (a : cutoffAddresses 0) => scaledCellBinaryReadoutAt q c γ θ Y L b w t a.val) := by
  let Z (w : Ω) (t : ℝ≥0) (a : cutoffAddresses 0) := scaledCellBinaryReadoutAt q c γ θ Y L b w t a.val
  let U (l : ℕ) (u : BMap) (t : ℝ≥0) (a : cutoffAddresses 0) :=
    retainedLabelPathAt θ (perimeterCutoff b l) l u t a.val
  have hU (l : ℕ) : AEPath (boltzmannLaw q l) (U l) :=
    aePath_retainedLabelPathAt_finite
      ((P64.ae_finiteDart_perimeter_boltzmannLaw q l).mono fun m hm => by
        let : Finite m.Dart := hm.1
        exact ⟨P63.finite_hasFiniteApproximants m, hm.2⟩) θ (perimeterCutoff b l) (cutoffAddresses 0)
  apply TendstoInLawJoint.tendstoInLaw (M := Unit)
  apply tendstoInLawJoint_of_subseq (R := fun _ => ()) (S := fun _ _ => ()) (fun n => hU (n + 1)) (fun _ => aemeasurable_const)
    hZ aemeasurable_const
  intro ns hns
  let p n := ns n + 1
  obtain ⟨P, hP, hpr, k, m, hk, hmeas, hlaw, hJ⟩ :=
    T68W.exists_subseq_ordinary_cellBinary_root_of_proposition6_6 h66 hq hθ hL hp hm hy hyp hym
      p (fun n => Nat.succ_pos (ns n)) ((tendsto_add_atTop_nat 1).comp hns.tendsto_atTop)
      hb hreg hstart Y L (fun _ => ⟨rfl, rfl⟩) hcell
  let : IsProbabilityMeasure P := hP
  have hY (n : ℕ) : AEPath P (U (p (k n)) ∘ m n) := by
    have H := hU (p (k n))
    exact ⟨fun t => ((hlaw n).symm ▸ H.1 t).comp_aemeasurable (hmeas n).aemeasurable,
      ae_of_ae_map (hmeas n).aemeasurable ((hlaw n).symm ▸ H.2)⟩
  have hZP : AEPath P (Z ∘ Prod.snd) :=
    ⟨fun t => ((hpr.map_eq.symm ▸ hZ.1 t)).comp_aemeasurable hpr.measurable.aemeasurable,
      hpr.quasiMeasurePreserving.ae hZ.2⟩
  have hJ' : ∀ᵐ w ∂P, J1Tendsto (fun n => U (p (k n)) (m n w)) (Z w.2) := by
    filter_upwards [hJ] with w hw
    obtain ⟨clock, hc, hlim⟩ := hw.2.2.2
    refine ⟨clock, hc, fun T => ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hlim T) ε hε] with n hn t ht
    rw [dist_pi_lt_iff hε]
    intro a
    simpa only [U, Z, cutoffAddresses_zero_eq_nil] using hn t ht
  have H := tendstoInLawJoint_of_ae_tendsto (S := fun _ _ => ()) (R := fun _ => ())
    hY (fun _ => aemeasurable_const) hZP aemeasurable_const
    (hJ'.mono fun _ hw => ⟨hw, tendsto_const_nhds⟩)
  refine ⟨k, hk, fun n => ⟨(hU _).1, aemeasurable_const⟩, ⟨hZ.1, aemeasurable_const⟩,
    fun n => (hU _).2, hZ.2, ?_⟩
  intro F hF hbF hcF
  have hFZ : AEMeasurable (fun w => F (Z w, ())) μ :=
    hF.comp_aemeasurable (hZ.aemeasurable.prodMk aemeasurable_const)
  have hlim := H.2.2.2.2 F hF hbF hcF
  change Tendsto (fun n => ∫ w, F (U (p (k n)) (m n w), ()) ∂P) atTop
    (𝓝 (∫ w, F (Z w.2, ()) ∂P)) at hlim
  have heq : (∫ w, F (Z w.2, ()) ∂P) = ∫ w, F (Z w, ()) ∂μ := by
    rw [← hpr.map_eq, integral_map hpr.measurable.aemeasurable (hpr.map_eq.symm ▸ hFZ.aestronglyMeasurable)]
  rw [heq] at hlim
  apply hlim.congr
  intro n
  have hFYn : AEMeasurable (fun u => F (U (p (k n)) u, ())) (boltzmannLaw q (p (k n))) :=
    hF.comp_aemeasurable ((hU _).aemeasurable.prodMk aemeasurable_const)
  change (∫ w, F (U (p (k n)) (m n w), ()) ∂P) =
    ∫ u, F (U (p (k n)) u, ()) ∂boltzmannLaw q (p (k n))
  rw [← hlaw n, integral_map (hmeas n).aemeasurable ((hlaw n).symm ▸ hFYn.aestronglyMeasurable)]

/-- The admissibility and size bounds give the cell hypotheses needed
to identify the stopped ordinary root on the common coupling. -/
theorem ae_ordinary_depthZero_cell_conditions
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → Ulam → Path} {L : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving cL Y L μ) {b : ℝ} (hb : 0 < b) :
    ∀ᵐ w ∂μ, ∃ P : ℝ, 0 ≤ P ∧
      jumpPowerSum (cell (1-θ) 1 (Y w) (L w) []) P ⊤ ≠ ⊤ ∧
      IsCadlag (cell (1-θ) 1 (Y w) (L w) []) ∧
      (∀ j : ℕ, IsCadlag (Y w [j])) ∧ (∀ j : ℕ, Y w [j] 0 = 0) ∧
      (∀ j : ℕ, 0 < L w [j]) ∧ (∀ t, (retainedBirths (1-θ) 1 b (Y w) (L w) t).Finite) := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  have hhalf : 1 / 2 < θ := by linarith
  obtain ⟨c', hc', had, _⟩ := P52.exists_admissible_kappaTheta_cell ⟨hhalf, hq.2.2.2.2.1.le⟩
  have ha : cL.IsAdmissible (θ + 3 / 2) := (P66.kappaThetaCell_unique hhalf hL hc').symm ▸ had
  have hl : ∀ᵐ w ∂μ, ∀ j : ℕ, 0 < L w [j] := by
    rw [ae_all_iff]
    intro j
    apply (ae_iff_measure_eq
      (measurableSet_lt measurable_const (hξ.isDriver [j]).measurable_lifetime).nullMeasurableSet).mpr
    simpa using (hξ.isDriver [j]).lifetime_gt 0
  filter_upwards [N6.ae_cell_jumpPowerSum_ne_top hξ
    ⟨ha.2.1.le, ha.2.2.2.1⟩ ha.1 (1 - θ) 1,
    ae_unit_cellProcess_isCadlag_of_proposition6_6 h66 hq hθ hL hξ,
    ae_finite_labels_ever_above hξ (α := 1 - θ) ha zero_le_one hb, hl] with w hpow hcad hfin hl
  exact ⟨θ + 3 / 2, ha.2.1.le, hpow [], hcad [], fun j => (hξ.isDriver [j]).cadlag w,
    fun j => (hξ.isDriver [j]).zero w, hl, fun t =>
      finite_retainedBirths (hfin.subset fun u ⟨s, _, hs⟩ => ⟨s, hs.le⟩)⟩

/-- A binary depth law at a fixed limiting cutoff, robust under both
deterministic perimeter sequences and integer cutoff approximations. -/
@[expose] def OrdinaryMovingBinaryDepthLaw
    (q : ℕ → NNReal) (c γ θ b : ℝ) (D : ℕ)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : Ω → Ulam → Path) (L : Ω → Ulam → ℝ≥0∞) : Prop :=
  ∀ p K : ℕ → ℕ, (∀ n, 0 < p n) → Tendsto p atTop atTop →
    Tendsto (fun n => (K n : ℝ) / p n) atTop (𝓝 b) →
    TendstoInLaw atTop (fun n => boltzmannLaw q (p n))
      (fun n m t (a : cutoffAddresses D) => retainedLabelPathAt θ (K n) (p n) m t a.val)
      μ (fun w t (a : cutoffAddresses D) => scaledCellBinaryReadoutAt q c γ θ Y L b w t a.val)

/-- The probability law of the ordinary depth observation in its
own perimeter units. The positive representative at perimeter zero
keeps the family total when a random index is temporarily inactive. -/
@[expose] noncomputable def ordinaryBinaryDepthObservationLaw
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (D p K : ℕ) : ProbabilityMeasure (CadlagPath (cutoffAddresses D → ℝ) × Unit) := by
  let : IsProbabilityMeasure (boltzmannLaw q (max p 1)) :=
    P64.isProbabilityMeasure_boltzmannLaw hq (lt_of_lt_of_le Nat.zero_lt_one (le_max_right ..))
  exact jointLaw (boltzmannLaw q (max p 1))
    (fun m t (a : cutoffAddresses D) => retainedLabelPathAt θ K (max p 1) m t a.val)
    (fun _ => ())

/-- The diagonal depth law is convergence in the probability-law space
used for the conditional restart product. Terms with perimeter zero
do not affect a sequence tending to infinity. -/
theorem tendsto_ordinaryBinaryDepthObservationLaw
    {q : ℕ → NNReal} {c γ θ b : ℝ} (hq : IsWeightClass q c γ θ) {D : ℕ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → Ulam → Path} {L : Ω → Ulam → ℝ≥0∞}
    (h : OrdinaryMovingBinaryDepthLaw q c γ θ b D μ Y L)
    {p K : ℕ → ℕ} (hInf : Tendsto p atTop atTop)
    (hK : Tendsto (fun n => (K n : ℝ) / p n) atTop (𝓝 b)) :
    Tendsto (fun n => ordinaryBinaryDepthObservationLaw hq D (p n) (K n)) atTop
      (𝓝 (jointLaw μ
        (fun w t (a : cutoffAddresses D) => scaledCellBinaryReadoutAt q c γ θ Y L b w t a.val)
        (fun _ => ()))) := by
  let r (n : ℕ) := max (p n) 1
  have hr (n : ℕ) : 0 < r n := lt_of_lt_of_le Nat.zero_lt_one (le_max_right ..)
  have he : p =ᶠ[atTop] r := (hInf.eventually_ge_atTop 1).mono fun n hn => (max_eq_left hn).symm
  have hK' : Tendsto (fun n => (K n : ℝ) / r n) atTop (𝓝 b) :=
    hK.congr' (he.mono fun n hn => by change ((K n : ℝ) / p n) = _ / r n; rw [hn])
  let (n : ℕ) : IsProbabilityMeasure (boltzmannLaw q (r n)) :=
    P64.isProbabilityMeasure_boltzmannLaw hq (hr n)
  exact (h r K hr (hInf.congr' he) hK').tendsto_jointLaw

/-- Use the diagonal induction hypothesis for the two conditional
ordinary restart laws. The resulting single representation retains
the joint parent and sibling observations as its marginals. -/
theorem exists_coupled_ordinary_siblings_at_random_cutoff
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) {D : ℕ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → Ulam → Path} {L : Ω → Ulam → ℝ≥0∞}
    {S : Set ℝ} (hD : ∀ b ∈ S, OrdinaryMovingBinaryDepthLaw q c γ θ b D μ Y L)
    {W A : Type*} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
    [MetricSpace A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [StandardBorelSpace A]
    {P : ℕ → W → A} {P' : W → A} (hP : ∀ n, Measurable (P n)) (hP' : Measurable P')
    (hlim : ∀ᵐ w ∂ρ, Tendsto (fun n => P n w) atTop (𝓝 (P' w)))
    {p : Bool → ℕ → W → ℕ} {K : ℕ → W → ℕ} {b : Bool → W → ℝ}
    (hp : ∀ i n, Measurable (p i n)) (hK : ∀ n, Measurable (K n))
    (hparam : ∀ i, ∀ᵐ w ∂ρ, b i w ∈ S ∧ Tendsto (fun n => p i n w) atTop atTop ∧
      Tendsto (fun n => (K n w : ℝ) / p i n w) atTop (𝓝 (b i w))) :
    let E := CadlagPath (cutoffAddresses D → ℝ) × Unit
    let Q := ordinaryBinaryDepthObservationLaw hq D
    let R (cutoff : ℝ) := jointLaw μ
      (fun w t (a : cutoffAddresses D) => scaledCellBinaryReadoutAt q c γ θ Y L cutoff w t a.val)
      (fun _ => ())
    let Q' (n : ℕ) (w : W) := siblingObservationLaw (P n w)
      (Q (p false n w) (K n w)) (Q (p true n w) (K n w))
    let R' (w : W) := siblingObservationLaw (P' w) (R (b false w)) (R (b true w))
    (∀ i, Measurable (fun w => R (b i w))) →
    ∃ (U : ℕ → unitInterval → A × E × E) (V : unitInterval → A × E × E),
      (∀ n, MeasurePreserving (U n) (volume : Measure unitInterval)
        (ρ.bind fun w => (Q' n w : Measure (A × E × E)))) ∧
      MeasurePreserving V (volume : Measure unitInterval) (ρ.bind fun w => (R' w : Measure (A × E × E))) ∧
      ∀ᵐ u ∂(volume : Measure unitInterval), Tendsto (fun n => U n u) atTop (𝓝 (V u)) := by
  intro E Q R Q' R' hR
  apply exists_coupled_siblings_at_random_cutoff hP hP' hlim Q R
    (admissible := S) (p := p) (k := K) (c := b) ?_ hp hK hR hparam
  intro u v b hb hu hv
  exact tendsto_ordinaryBinaryDepthObservationLaw hq (hD b hb) hu hv

/-- The actual binary depth-zero law holds away from one countable
set of cutoffs, with the cell path hypotheses derived from Proposition
6.6 and the ordinary population mass estimate. -/
theorem exists_countable_badCutoffs_binary_moving_depthZero
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ+3/2)) (hm : cm.IsShiftOf cL (θ+1/2))
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} {Y : Ω → Ulam → Path} {L : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving cL Y L μ)
    {Ωp : Type} [MeasurableSpace Ωp] {μp : Measure Ωp} {yp : Ωp → Path} {ζp : Ωp → ℝ≥0∞}
    (hyp : IsDriver cp yp ζp μp)
    {Ωm : Type} [MeasurableSpace Ωm] {μm : Measure Ωm} {ym : Ωm → Path} {ζm : Ωm → ℝ≥0∞}
    (hym : IsDriver cm ym ζm μm) :
    ∃ B : Set ℝ, B.Countable ∧ ∀ b ∈ Ioo (0 : ℝ) 1, b ∉ B →
      OrdinaryMovingBinaryDepthLaw q c γ θ b 0 μ Y L := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let f (w : Ω) (t : ℝ≥0) := cellProcess (-θ) 1 (Y w []) (L w []) ((cq c θ).toNNReal*t)
  let X (w : Ω) (u : Ulam) := cell (1-θ) 1 (Y w) (L w) u
  have hunit := ae_unit_cellProcess_isCadlag_of_proposition6_6 h66 hq hθ hL hξ
  have hcad : ∀ᵐ w ∂μ, ∀ u, IsCadlag (X w u) := by
    filter_upwards [hunit] with w hw u
    cases u with
    | nil => exact hw []
    | cons j u =>
      apply isCadlag_cellProcess_of_unit ((hξ.isDriver (j :: u)).cadlag w) (hw (j :: u))
      unfold negJumpSize negJump
      split_ifs with h h'
      · exact sub_nonneg.mpr h'.2.le
      · exact le_rfl
      · exact le_rfl
  have hraw : ∀ᵐ w ∂μ, IsCadlag (f w) := by
    have H := (h66 q c γ θ hq cL hL cp cm hp hm layerAlgorithm layerAlgorithm_exhaustive
      Ω μ (fun w => Y w []) (fun w => L w []) (hξ.isDriver []) Ωp μp yp ζp hyp Ωm μm ym ζm hym).2.1.aePath_limit.2
    simpa only [f, Real.toNNReal_mul (P66.cq_pos hq).le, Real.toNNReal_coe] using H
  obtain ⟨B, hB, hreg⟩ := exists_countable_badWatchCutoffs (I := Ulam)
    (fun u t => (measurable_cell_age_eval hξ (1-θ) 1 u).comp
      (measurable_id.prodMk (measurable_const (a := t)))) hcad
  obtain ⟨C, hC, hregRaw⟩ := exists_countable_badWatchCutoffs (I := Unit)
    (f := fun w _ => f w)
    (fun _ _ => N6.measurable_cellProcess_eval measurable_const (N4.measurable_driverPath (hξ.isDriver []))
      (hξ.isDriver []).measurable_lifetime measurable_const _) (hraw.mono fun _ h _ => h)
  refine ⟨B ∪ C, hB.union hC, fun b hb hbc => ?_⟩
  have hregb := hreg b (fun h => hbc (Or.inl h))
  have hregRawb := (hregRaw b (fun h => hbc (Or.inr h))).mono fun _ h => h ()
  have hcell := ae_ordinary_depthZero_cell_conditions h66 hq hθ hL hξ hb.1
  have hfin : ∀ᵐ w ∂μ, ∀ t, (retainedBirths (1-θ) 1 b (Y w) (L w) t).Finite :=
    hcell.mono fun _ ⟨_, _, _, _, _, _, _, h⟩ => h
  have hAge : AEPath μ (fun w t (a : cutoffAddresses 0) =>
      cellBinaryReadout (1-θ) 1 b (Y w) (L w) t a.val) :=
    aePath_cellBinaryReadout_at_regular_cutoff hξ (1-θ) 1 b
      (by filter_upwards [hregb, hcad] with w hr hc u; exact ⟨hc u, (hr u).1⟩) hfin
      (hunit.mono fun w h => isCadlag_cellAt_of_unit zero_le_one (fun u => (hξ.isDriver u).cadlag w) h)
      (cutoffAddresses 0)
  let v := (2 * cq c θ / aq q γ).toNNReal
  have hZ : AEPath μ (fun w t (a : cutoffAddresses 0) => scaledCellBinaryReadoutAt q c γ θ Y L b w t a.val) := by
    have he (t : ℝ≥0) : (2 * cq c θ / aq q γ * (t : ℝ)).toNNReal = v * t := by
      simpa only [v, mul_comm, Real.toNNReal_coe] using (Real.toNNReal_mul (p := (t : ℝ)) (q := 2 * cq c θ / aq q γ) (NNReal.coe_nonneg t))
    refine ⟨fun t => ?_, ?_⟩
    · simpa only [scaledCellBinaryReadoutAt, he] using hAge.1 (v * t)
    · filter_upwards [hAge.2] with w hw
      simpa only [scaledCellBinaryReadoutAt, he] using isCadlag_mul_time hw v
  intro p K hpos hInf hK
  apply tendstoInLaw_ordinary_binary_depthZero_at_moving_cutoffs h66 hq hθ hL hp hm (hξ.isDriver []) hyp hym
    p K hpos hInf hb.1 hK hregRawb ?_ hcell hZ
  have hζ : ∀ᵐ w ∂μ, 0 < L w [] := by
    apply (ae_iff_measure_eq
      (measurableSet_lt measurable_const (hξ.isDriver []).measurable_lifetime).nullMeasurableSet).mpr
    simpa using (hξ.isDriver []).lifetime_gt 0
  filter_upwards [hζ] with w hw
  have H := N5.cellProcess_eventTime (α := -θ) ((hξ.isDriver []).cadlag w) zero_lt_one (s := 0)
    (by simpa only [ENNReal.coe_zero] using hw)
  rw [N5.eventTime_zero, (hξ.isDriver []).zero, Real.exp_zero, one_mul] at H
  simpa only [mul_zero, H] using hb.2

/-- The actual binary depth-zero law holds away from one countable
set of cutoffs, with the cell path hypotheses derived from Proposition
6.6 and the ordinary population mass estimate. -/
theorem exists_countable_badCutoffs_binary_depthZero
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ+3/2)) (hm : cm.IsShiftOf cL (θ+1/2))
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} {Y : Ω → Ulam → Path} {L : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving cL Y L μ)
    {Ωp : Type} [MeasurableSpace Ωp] {μp : Measure Ωp} {yp : Ωp → Path} {ζp : Ωp → ℝ≥0∞}
    (hyp : IsDriver cp yp ζp μp)
    {Ωm : Type} [MeasurableSpace Ωm] {μm : Measure Ωm} {ym : Ωm → Path} {ζm : Ωm → ℝ≥0∞}
    (hym : IsDriver cm ym ζm μm) :
    ∃ B : Set ℝ, B.Countable ∧ ∀ b ∈ Ioo (0 : ℝ) 1, b ∉ B →
      TendstoInLaw atTop (fun n => boltzmannLaw q (n + 1))
        (fun n m t (a : cutoffAddresses 0) =>
          retainedLabelPathAt θ (perimeterCutoff b (n + 1)) (n + 1) m t a.val)
        μ (fun w t (a : cutoffAddresses 0) => scaledCellBinaryReadoutAt q c γ θ Y L b w t a.val) := by
  obtain ⟨B, hB, h⟩ := exists_countable_badCutoffs_binary_moving_depthZero h66 hq hθ hL hp hm hξ hyp hym
  refine ⟨B, hB, fun b hb hnot => ?_⟩
  have H := tendsto_normalized_cutoff_thresholds (p := fun n => n + 1)
    (fun n => Nat.succ_pos n) (tendsto_add_atTop_nat 1) hb.1
  exact h b hb hnot _ _ (fun n => Nat.succ_pos n) (tendsto_add_atTop_nat 1) H.1

/-- Induct simultaneously over all admissible positive limiting
cutoffs and every deterministic approximating cutoff sequence.
The final ordinary rank approximation may use the usual floor
cutoffs as a specialization. -/
theorem exists_ordinary_binary_depth_sequence_of_moving_step
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ+3/2)) (hm : cm.IsShiftOf cL (θ+1/2))
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} {Y : Ω → Ulam → Path} {L : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving cL Y L μ)
    {Ωp : Type} [MeasurableSpace Ωp] {μp : Measure Ωp} {yp : Ωp → Path} {ζp : Ωp → ℝ≥0∞}
    (hyp : IsDriver cp yp ζp μp)
    {Ωm : Type} [MeasurableSpace Ωm] {μm : Measure Ωm} {ym : Ωm → Path} {ζm : Ωm → ℝ≥0∞}
    (hym : IsDriver cm ym ζm μm)
    (B : Set ℝ) (hB : B.Countable)
    (step : ∀ (C : Set ℝ), C.Countable → ∀ D,
      (∀ b ∈ Ioo (0 : ℝ) 1, b ∉ B ∪ C → OrdinaryMovingBinaryDepthLaw q c γ θ b D μ Y L) →
        ∀ b ∈ Ioo (0 : ℝ) 1, b ∉ B ∪ C →
          OrdinaryMovingBinaryDepthLaw q c γ θ b (D + 1) μ Y L) :
    ∃ b : ℕ → ℝ, (∀ k, 0 < b k) ∧ Tendsto b atTop (𝓝 0) ∧
      ∀ k, FiniteBinaryCutoffAtLaws q c γ θ (b k) (perimeterCutoff (b k))
        (boltzmannLaw q) μ id Y L := by
  obtain ⟨C, hC, hzero⟩ :=
    exists_countable_badCutoffs_binary_moving_depthZero h66 hq hθ hL hp hm hξ hyp hym
  have H (D : ℕ) : ∀ b ∈ Ioo (0 : ℝ) 1, b ∉ B ∪ C →
      OrdinaryMovingBinaryDepthLaw q c γ θ b D μ Y L := by
    induction D with
    | zero => exact fun b hb hn => hzero b hb (fun h => hn (Or.inr h))
    | succ D ih => exact step C hC D ih
  obtain ⟨b, hb, hlim⟩ := exists_cutoffSequence_avoiding (hB.union hC)
  refine ⟨b, fun k => (hb k).1.1, hlim, fun k => ?_⟩
  apply finiteBinaryCutoffAtLaws_intro
  intro D
  have ht := tendsto_normalized_cutoff_thresholds (p := fun n => n + 1)
    (fun n => Nat.succ_pos n) (tendsto_add_atTop_nat 1) (hb k).1.1
  exact H D (b k) (hb k).1 (hb k).2 _ _ (fun n => Nat.succ_pos n) (tendsto_add_atTop_nat 1) ht.1

/-- The diagonal induction may enlarge its countable exceptional
set at every step. One cutoff sequence then works for all depths. -/
theorem exists_ordinary_binary_depth_sequence_of_diagonal_successor
    {q : ℕ → NNReal} {c γ θ : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → Ulam → Path} {L : Ω → Ulam → ℝ≥0∞}
    (hzero : ∃ B : Set ℝ, B.Countable ∧
      ∀ b ∈ Ioo (0 : ℝ) 1, b ∉ B → OrdinaryMovingBinaryDepthLaw q c γ θ b 0 μ Y L)
    (hstep : ∀ D (B : Set ℝ), B.Countable →
      (∀ b ∈ Ioo (0 : ℝ) 1, b ∉ B → OrdinaryMovingBinaryDepthLaw q c γ θ b D μ Y L) →
      ∃ C : Set ℝ, C.Countable ∧
        ∀ b ∈ Ioo (0 : ℝ) 1, b ∉ C → OrdinaryMovingBinaryDepthLaw q c γ θ b (D + 1) μ Y L) :
    ∃ b : ℕ → ℝ, (∀ k, 0 < b k) ∧ Tendsto b atTop (𝓝 0) ∧
      ∀ k, FiniteBinaryCutoffAtLaws q c γ θ (b k) (perimeterCutoff (b k))
        (boltzmannLaw q) μ id Y L := by
  have H (D : ℕ) : ∃ B : Set ℝ, B.Countable ∧
      ∀ b ∈ Ioo (0 : ℝ) 1, b ∉ B → OrdinaryMovingBinaryDepthLaw q c γ θ b D μ Y L := by
    induction D with
    | zero => exact hzero
    | succ D ih =>
      obtain ⟨B, hB, hD⟩ := ih
      exact hstep D B hB hD
  choose B hB hD using H
  obtain ⟨b, hb, hlim⟩ := exists_cutoffSequence_avoiding (Set.countable_iUnion hB)
  refine ⟨b, fun k => (hb k).1.1, hlim, fun k => ?_⟩
  apply finiteBinaryCutoffAtLaws_intro
  intro D
  have hi := tendsto_add_atTop_nat 1
  have ht := tendsto_normalized_cutoff_thresholds (p := fun n => n + 1)
    (fun n => Nat.succ_pos n) hi (hb k).1.1
  exact hD D (b k) (hb k).1 (fun hk => (hb k).2 (mem_iUnion.mpr ⟨D, hk⟩))
    _ _ (fun n => Nat.succ_pos n) hi ht.1

/-- The diagonal successor step implies the ordinary ranked
conclusion by induction and removal of the cutoffs. -/
theorem tendstoInLaw_ordinary_ranked_of_moving_binary_depth_step
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ+3/2)) (hm : cm.IsShiftOf cL (θ+1/2))
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} {Y : Ω → Ulam → Path} {L : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving cL Y L μ)
    {Ωp : Type} [MeasurableSpace Ωp] {μp : Measure Ωp} {yp : Ωp → Path} {ζp : Ωp → ℝ≥0∞}
    (hyp : IsDriver cp yp ζp μp)
    {Ωm : Type} [MeasurableSpace Ωm] {μm : Measure Ωm} {ym : Ωm → Path} {ζm : Ωm → ℝ≥0∞}
    (hym : IsDriver cm ym ζm μm)
    (B : Set ℝ) (hB : B.Countable)
    (step : ∀ (C : Set ℝ), C.Countable → ∀ D,
      (∀ b ∈ Ioo (0 : ℝ) 1, b ∉ B ∪ C → OrdinaryMovingBinaryDepthLaw q c γ θ b D μ Y L) →
        ∀ b ∈ Ioo (0 : ℝ) 1, b ∉ B ∪ C →
          OrdinaryMovingBinaryDepthLaw q c γ θ b (D + 1) μ Y L) :
    TendstoInLaw atTop (boltzmannLaw q) (rankedBallPath θ) μ (rankedCellPath q c γ θ Y L) := by
  obtain ⟨b, hbpos, hb, h⟩ :=
    exists_ordinary_binary_depth_sequence_of_moving_step h66 hq hθ hL hp hm hξ hyp hym B hB step
  exact tendstoInLaw_ordinary_ranked_of_binary_sequence h66 hq hθ hL hξ hbpos hb h

/-- The ordinary binary laws along vanishing cutoffs from a depth-successor
step. Proposition 6.6 supplies depth zero at the selected cutoffs. -/
theorem exists_ordinary_binary_depth_sequence_of_step
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ+3/2)) (hm : cm.IsShiftOf cL (θ+1/2))
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} {Y : Ω → Ulam → Path} {L : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving cL Y L μ)
    {Ωp : Type} [MeasurableSpace Ωp] {μp : Measure Ωp} {yp : Ωp → Path} {ζp : Ωp → ℝ≥0∞}
    (hyp : IsDriver cp yp ζp μp)
    {Ωm : Type} [MeasurableSpace Ωm] {μm : Measure Ωm} {ym : Ωm → Path} {ζm : Ωm → ℝ≥0∞}
    (hym : IsDriver cm ym ζm μm)
    (B : Set ℝ) (hB : B.Countable)
    (step : ∀ b ∈ Ioo (0 : ℝ) 1, b ∉ B → ∀ D,
      TendstoInLaw atTop (fun n => boltzmannLaw q (n + 1))
        (fun n m t (a : cutoffAddresses D) =>
          retainedLabelPathAt θ (perimeterCutoff b (n + 1)) (n + 1) m t a.val)
        μ (fun w t (a : cutoffAddresses D) => scaledCellBinaryReadoutAt q c γ θ Y L b w t a.val) →
      TendstoInLaw atTop (fun n => boltzmannLaw q (n + 1))
        (fun n m t (a : cutoffAddresses (D + 1)) =>
          retainedLabelPathAt θ (perimeterCutoff b (n + 1)) (n + 1) m t a.val)
        μ (fun w t (a : cutoffAddresses (D + 1)) => scaledCellBinaryReadoutAt q c γ θ Y L b w t a.val)) :
    ∃ b : ℕ → ℝ, (∀ k, 0 < b k) ∧ Tendsto b atTop (𝓝 0) ∧
      ∀ k, FiniteBinaryCutoffAtLaws q c γ θ (b k) (perimeterCutoff (b k))
        (boltzmannLaw q) μ id Y L := by
  obtain ⟨C, hC, hzero⟩ :=
    exists_countable_badCutoffs_binary_depthZero h66 hq hθ hL hp hm hξ hyp hym
  obtain ⟨b, hb, hlim⟩ := exists_cutoffSequence_avoiding (hB.union hC)
  refine ⟨b, fun n => (hb n).1.1, hlim, fun k => ?_⟩
  apply finiteBinaryCutoffAtLaws_intro
  intro D
  induction D with
  | zero => exact hzero (b k) (hb k).1 (fun h => (hb k).2 (Or.inr h))
  | succ D ih => exact step (b k) (hb k).1 (fun h => (hb k).2 (Or.inl h)) D ih

/-- Remove both cutoffs from the ordinary law once the binary successor step is proved. -/
theorem tendstoInLaw_ordinary_ranked_of_binary_depth_step
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ+3/2)) (hm : cm.IsShiftOf cL (θ+1/2))
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} {Y : Ω → Ulam → Path} {L : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving cL Y L μ)
    {Ωp : Type} [MeasurableSpace Ωp] {μp : Measure Ωp} {yp : Ωp → Path} {ζp : Ωp → ℝ≥0∞}
    (hyp : IsDriver cp yp ζp μp)
    {Ωm : Type} [MeasurableSpace Ωm] {μm : Measure Ωm} {ym : Ωm → Path} {ζm : Ωm → ℝ≥0∞}
    (hym : IsDriver cm ym ζm μm)
    (B : Set ℝ) (hB : B.Countable)
    (step : ∀ b ∈ Ioo (0 : ℝ) 1, b ∉ B → ∀ D,
      TendstoInLaw atTop (fun n => boltzmannLaw q (n + 1))
        (fun n m t (a : cutoffAddresses D) =>
          retainedLabelPathAt θ (perimeterCutoff b (n + 1)) (n + 1) m t a.val)
        μ (fun w t (a : cutoffAddresses D) => scaledCellBinaryReadoutAt q c γ θ Y L b w t a.val) →
      TendstoInLaw atTop (fun n => boltzmannLaw q (n + 1))
        (fun n m t (a : cutoffAddresses (D + 1)) =>
          retainedLabelPathAt θ (perimeterCutoff b (n + 1)) (n + 1) m t a.val)
        μ (fun w t (a : cutoffAddresses (D + 1)) => scaledCellBinaryReadoutAt q c γ θ Y L b w t a.val)) :
    TendstoInLaw atTop (boltzmannLaw q) (rankedBallPath θ) μ (rankedCellPath q c γ θ Y L) := by
  obtain ⟨b, hbpos, hb, h⟩ :=
    exists_ordinary_binary_depth_sequence_of_step h66 hq hθ hL hp hm hξ hyp hym B hB step
  exact tendstoInLaw_ordinary_ranked_of_binary_sequence h66 hq hθ hL hξ hbpos hb h

end GrowthFragmentationMartingales.T68R
