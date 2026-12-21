/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.OrdinaryParentMatches
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedBinaryObservation
public import GrowthFragmentationMartingales.Proofs.T68R.SelectedSplitDates

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68W

open T68 T68R N21

/-- The pointed binary depth law at a fixed limiting cutoff, tested
along every deterministic approximating perimeter and cutoff sequence. -/
@[expose] def PointedMovingBinaryDepthLaw
    (q : ℕ → NNReal) (c γ θ b : ℝ) (D : ℕ)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : Ω → Ulam → Path) (L : Ω → Ulam → ℝ≥0∞) : Prop :=
  ∀ p K : ℕ → ℕ, (∀ n, 0 < p n) → Tendsto p atTop atTop →
    Tendsto (fun n => (K n : ℝ) / p n) atTop (𝓝 b) →
    TendstoInLaw atTop (fun n => pointedBoltzmannLaw q (p n))
      (fun n m t (a : cutoffAddresses D) => retainedLabelPathAt θ (K n) (p n) m.map t a.val)
      μ (fun w t (a : cutoffAddresses D) => scaledCellBinaryReadoutAt q c γ θ Y L b w t a.val)

/-- The finite pointed map in its own perimeter units, with the
positive representative at perimeter zero used for a total kernel. -/
noncomputable def pointedBinaryDepthObservationLaw
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (D p K : ℕ) : ProbabilityMeasure (CadlagPath (cutoffAddresses D → ℝ) × Unit) := by
  let hp : 0 < max p 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right ..)
  let : IsProbabilityMeasure (pointedBoltzmannLaw q (max p 1)) :=
    N12.pointedBoltzmannLaw_prob q hp (P63.partWpt_pos hq hp) (P63.partWpt_ne_top hq hp).lt_top
  exact jointLaw (pointedBoltzmannLaw q (max p 1))
    (fun m t (a : cutoffAddresses D) => retainedLabelPathAt θ K (max p 1) m.map t a.val)
    (fun _ => ())

/-- The diagonal pointed depth law yields weak convergence of the
probability kernels used in the conditional product. -/
theorem tendsto_pointedBinaryDepthObservationLaw
    {q : ℕ → NNReal} {c γ θ b : ℝ} (hq : IsWeightClass q c γ θ) {D : ℕ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → Ulam → Path} {L : Ω → Ulam → ℝ≥0∞}
    (h : PointedMovingBinaryDepthLaw q c γ θ b D μ Y L)
    {p K : ℕ → ℕ} (hInf : Tendsto p atTop atTop)
    (hK : Tendsto (fun n => (K n : ℝ) / p n) atTop (𝓝 b)) :
    Tendsto (fun n => pointedBinaryDepthObservationLaw hq D (p n) (K n)) atTop
      (𝓝 (jointLaw μ
        (fun w t (a : cutoffAddresses D) => scaledCellBinaryReadoutAt q c γ θ Y L b w t a.val)
        (fun _ => ()))) := by
  let r (n : ℕ) := max (p n) 1
  have hr (n : ℕ) : 0 < r n := lt_of_lt_of_le Nat.zero_lt_one (le_max_right ..)
  have he : p =ᶠ[atTop] r := (hInf.eventually_ge_atTop 1).mono fun n hn => (max_eq_left hn).symm
  have hK' : Tendsto (fun n => (K n : ℝ) / r n) atTop (𝓝 b) :=
    hK.congr' (he.mono fun n hn => by change ((K n : ℝ) / p n) = _ / r n; rw [hn])
  let (n : ℕ) : IsProbabilityMeasure (pointedBoltzmannLaw q (r n)) :=
    N12.pointedBoltzmannLaw_prob q (hr n) (P63.partWpt_pos hq (hr n)) (P63.partWpt_ne_top hq (hr n)).lt_top
  exact (h r K hr (hInf.congr' he) hK').tendsto_jointLaw

/-- A single measurable conditional law for the continuum child at a
random inherited cutoff. The kernel agrees with the actual càdlàg
readout at each cutoff with the stated almost-sure regularity. -/
theorem exists_binaryCellObservationKernel
    {q : ℕ → NNReal} {c γ θ : ℝ} (D : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → Ulam → Path) (L : Ω → Ulam → ℝ≥0∞)
    (hX : Measurable (fun w => cell (1 - θ) 1 (Y w) (L w))) :
    ∃ R : ℝ → ProbabilityMeasure (CadlagPath (cutoffAddresses D → ℝ) × Unit),
      Measurable R ∧ ∀ b,
      (∀ᵐ w ∂μ, (∀ u, IsCadlag (Y w u)) ∧
        (∀ u, IsCadlag (cell (1 - θ) 1 (Y w) (L w) u) ∧
          b ∉ rationalPrefixInfima (cell (1 - θ) 1 (Y w) (L w) u)) ∧
        (∀ t, (retainedBirths (1 - θ) 1 b (Y w) (L w) t).Finite) ∧
        IsCadlag (fun t (a : cutoffAddresses D) => scaledCellBinaryReadoutAt q c γ θ Y L b w t a.val)) →
      R b = jointLaw μ
        (fun w t (a : cutoffAddresses D) => scaledCellBinaryReadoutAt q c γ θ Y L b w t a.val)
        (fun _ => ()) := by
  let E := cutoffAddresses D → ℝ
  obtain ⟨F, hF, hFeq⟩ := exists_cellBinaryReadout_observation_cutoff (1 - θ)
  let eval (f : CadlagPath E) := CadlagPath.evalRat (⇑f)
  have hemb : MeasurableEmbedding eval := CadlagPath.measurableEmbedding_evalRat
  obtain ⟨decode, hdecode, hdecode_eq⟩ :=
    hemb.exists_measurable_extend (g := id) measurable_id
      (fun _ => ⟨CadlagPath.ofFun (fun _ => (0 : E))⟩)
  let S (z : ℝ × Ω) (r : ℚ) (a : cutoffAddresses D) :=
    F (z.1, cell (1 - θ) 1 (Y z.2) (L z.2))
      (Real.toNNReal (2 * cq c θ / aq q γ * (Real.toNNReal r : ℝ))) a.val
  have hS : Measurable S := Measurable.of_eval fun r => Measurable.of_eval fun a =>
    ((measurable_pi_apply a.val).comp ((measurable_pi_apply _).comp hF)).comp
      (measurable_fst.prodMk (hX.comp measurable_snd))
  let Z (z : ℝ × Ω) : CadlagPath E × Unit := (decode (S z), ())
  have hZ : Measurable Z := (hdecode.comp hS).prodMk measurable_const
  have hsection (b : ℝ) : Measurable (fun w => Z (b, w)) :=
    hZ.comp (measurable_const.prodMk measurable_id)
  let R (b : ℝ) : ProbabilityMeasure (CadlagPath E × Unit) :=
    ProbabilityMeasure.map (⟨μ, inferInstance⟩ : ProbabilityMeasure Ω) (fun w => Z (b, w))
  refine ⟨R, ?_, ?_⟩
  · apply Measurable.subtype_mk
    apply Measure.measurable_measure.mpr
    intro U hU
    change Measurable (fun b => (μ.map (fun w => Z (b, w))) U)
    simp_rw [Measure.map_apply (hsection _) hU, ← lintegral_indicator_one (hsection _ hU)]
    exact (measurable_const.indicator (hZ hU)).lintegral_prod_right'
  · intro b hgood
    apply Subtype.ext
    change μ.map (fun w => Z (b, w)) = μ.map
      (pairPath (fun w t (a : cutoffAddresses D) => scaledCellBinaryReadoutAt q c γ θ Y L b w t a.val)
        (fun _ => ()))
    apply Measure.map_congr
    filter_upwards [hgood] with w ⟨hy, hreg, hfin, hcad⟩
    change Z (b, w) = pairPath _ _ w
    have hS_eq : S (b, w) = eval
        (CadlagPath.ofFun (fun t (a : cutoffAddresses D) =>
          scaledCellBinaryReadoutAt q c γ θ Y L b w t a.val)) := by
      funext r a
      calc
        S (b, w) r a = scaledCellBinaryReadoutAt q c γ θ Y L b w (Real.toNNReal r) a.val := by
          simp only [S, hFeq b 1 (Y w) (L w) hy hreg hfin, scaledCellBinaryReadoutAt]
        _ = _ := (congrFun (congrFun (CadlagPath.coe_ofFun hcad) (Real.toNNReal r)) a).symm
    exact Prod.ext (by
      change decode (S (b, w)) = _
      rw [hS_eq]
      exact congrFun hdecode_eq _) rfl

/-- For the ordinary and area-tilted unit cell trees, the two
conditional child laws can be chosen measurably in the inherited
cutoff and agree with the physical readout off a common countable set. -/
theorem exists_binaryCellObservationKernels_areaTilted
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → Ulam → Path} {L : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving cL Y L μ)
    {Ar : Ω → Measure (ℕ → ℕ)} {P : Measure (Ω × (ℕ → ℕ))} [IsProbabilityMeasure P]
    (hP : IsAreaTiltedLaw 1 μ (θ + 1 / 2) Ar P) (D : ℕ) :
    letI : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
    let E := CadlagPath (cutoffAddresses D → ℝ) × Unit
    ∃ (B : Set ℝ) (Ord Pt : ℝ → ProbabilityMeasure E),
      B.Countable ∧ Measurable Ord ∧ Measurable Pt ∧
      ∀ b > 0, b ∉ B →
        Ord b = jointLaw μ
          (fun w t (a : cutoffAddresses D) => scaledCellBinaryReadoutAt q c γ θ Y L b w t a.val)
          (fun _ => ()) ∧
        Pt b = jointLaw P (fun w t (a : cutoffAddresses D) =>
          scaledCellBinaryReadoutAt q c γ θ (fun w : Ω × (ℕ → ℕ) => Y w.1) (fun w => L w.1) b w t a.val)
          (fun _ => ()) := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let O (w : Ω) := cell (1 - θ) 1 (Y w) (L w)
  have heval (u : Ulam) (t : ℝ≥0) : Measurable (fun w => O w u t) :=
    (measurable_cell_age_eval hξ (1 - θ) 1 u).comp
      (measurable_id.prodMk (measurable_const (a := t)))
  have hO : Measurable O := Measurable.of_eval fun u => Measurable.of_eval (heval u)
  have hconditions := ae_ordinary_restart_candidate_conditions h66 hq hθ hL hξ
  obtain ⟨B, hB, hcut⟩ := exists_countable_badWatchCutoffs heval (hconditions.mono fun _ hw => hw.2.1)
  obtain ⟨Ord, hOrd, hOrd_eq⟩ := exists_binaryCellObservationKernel (q := q) (c := c) (γ := γ) (θ := θ)
    D μ Y L hO
  obtain ⟨Pt, hPt, hPt_eq⟩ := exists_binaryCellObservationKernel (q := q) (c := c) (γ := γ) (θ := θ)
    D P (fun w => Y w.1) (fun w => L w.1) (hO.comp measurable_fst)
  refine ⟨B, Ord, Pt, hB, hOrd, hPt, fun b hb hnb => ?_⟩
  have hreg : ∀ᵐ w ∂μ, ∀ u, IsCadlag (O w u) ∧ b ∉ rationalPrefixInfima (O w u) := by
    filter_upwards [hconditions, hcut b hnb] with w hw hr u
    exact ⟨hw.2.1 u, (hr u).1⟩
  have hfin := hconditions.mono fun _ hw => hw.2.2 b hb
  have hAge := aePath_cellBinaryReadout_at_regular_cutoff hξ (1 - θ) 1 b hreg hfin
    (hconditions.mono fun _ hw => hw.1) (cutoffAddresses D)
  have hZ : ∀ᵐ w ∂μ, IsCadlag
      (fun t (a : cutoffAddresses D) => scaledCellBinaryReadoutAt q c γ θ Y L b w t a.val) := by
    let v := (2 * cq c θ / aq q γ).toNNReal
    have he (t : ℝ≥0) : (2 * cq c θ / aq q γ * (t : ℝ)).toNNReal = v * t := by
      simpa only [v, mul_comm, Real.toNNReal_coe] using
        (Real.toNNReal_mul (p := (t : ℝ)) (q := 2 * cq c θ / aq q γ) (NNReal.coe_nonneg t))
    filter_upwards [hAge.2] with w hw
    simpa only [scaledCellBinaryReadoutAt, he] using isCadlag_mul_time hw v
  have hgood : ∀ᵐ w ∂μ, (∀ u, IsCadlag (Y w u)) ∧
      (∀ u, IsCadlag (O w u) ∧ b ∉ rationalPrefixInfima (O w u)) ∧
      (∀ t, (retainedBirths (1 - θ) 1 b (Y w) (L w) t).Finite) ∧
      IsCadlag (fun t (a : cutoffAddresses D) => scaledCellBinaryReadoutAt q c γ θ Y L b w t a.val) := by
    filter_upwards [hreg, hfin, hZ] with w hr hf hz
    exact ⟨fun u => (hξ.isDriver u).cadlag w, hr, hf, hz⟩
  exact ⟨hOrd_eq b hgood, hPt_eq b (ae_areaTilted_of_ae hP hgood)⟩

/-- Couple the averaged pointed successor law. Mode true selects the
pointed continuation and false selects the ordinary continuation.
An absent child has the constant zero observation. -/
theorem exists_coupled_pointed_siblings_at_random_cutoff
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) {D : ℕ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → Ulam → Path} {L : Ω → Ulam → ℝ≥0∞}
    {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {Y' : Ω' → Ulam → Path} {L' : Ω' → Ulam → ℝ≥0∞}
    {S : Set ℝ} (hOrd : ∀ b ∈ S, OrdinaryMovingBinaryDepthLaw q c γ θ b D μ Y L)
    (hPt : ∀ b ∈ S, PointedMovingBinaryDepthLaw q c γ θ b D ν Y' L')
    {W A : Type*} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
    [MetricSpace A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [StandardBorelSpace A]
    {P : ℕ → W → A} {P' : W → A} (hP : ∀ n, Measurable (P n)) (hP' : Measurable P')
    (hlim : ∀ᵐ w ∂ρ, Tendsto (fun n => P n w) atTop (𝓝 (P' w)))
    {p : Bool → ℕ → W → ℕ} {K : ℕ → W → ℕ} {b : Bool → W → ℝ}
    {tag : Bool → ℕ → W → Option Bool} {tag' : Bool → W → Option Bool}
    (hp : ∀ i n, Measurable (p i n)) (hK : ∀ n, Measurable (K n))
    (htag : ∀ i n j, MeasurableSet {w | tag i n w = j})
    (hparam : ∀ i, ∀ᵐ w ∂ρ, (∀ᶠ n in atTop, tag i n w = tag' i w) ∧
      (∀ j, tag' i w = some j → b i w ∈ S ∧ Tendsto (fun n => p i n w) atTop atTop ∧
        Tendsto (fun n => (K n w : ℝ) / p i n w) atTop (𝓝 (b i w)))) :
    let E := CadlagPath (cutoffAddresses D → ℝ) × Unit
    let zeroLaw : ProbabilityMeasure E := diracProba (CadlagPath.ofFun (fun _ _ => 0), ())
    let Q (mark : Option Bool) (p K : ℕ) := mark.elim zeroLaw fun j =>
      if j then pointedBinaryDepthObservationLaw hq D p K else ordinaryBinaryDepthObservationLaw hq D p K
    let R (mark : Option Bool) (cutoff : ℝ) : ProbabilityMeasure E := mark.elim zeroLaw fun j =>
      if j then jointLaw ν
        (fun w t (a : cutoffAddresses D) => scaledCellBinaryReadoutAt q c γ θ Y' L' cutoff w t a.val)
        (fun _ => ())
      else jointLaw μ
        (fun w t (a : cutoffAddresses D) => scaledCellBinaryReadoutAt q c γ θ Y L cutoff w t a.val)
        (fun _ => ())
    let Q' (n : ℕ) (w : W) : ProbabilityMeasure (A × E × E) := (diracProba (P n w)).prod
      ((Q (tag false n w) (p false n w) (K n w)).prod (Q (tag true n w) (p true n w) (K n w)))
    let R' (w : W) : ProbabilityMeasure (A × E × E) := (diracProba (P' w)).prod
      ((R (tag' false w) (b false w)).prod (R (tag' true w) (b true w)))
    (∀ i, AEMeasurable (fun w => R (tag' i w) (b i w)) ρ) →
    ∃ (U : ℕ → unitInterval → A × E × E) (V : unitInterval → A × E × E),
      (∀ n, MeasurePreserving (U n) (volume : Measure unitInterval)
        (ρ.bind fun w => (Q' n w : Measure (A × E × E)))) ∧
      MeasurePreserving V (volume : Measure unitInterval) (ρ.bind fun w => (R' w : Measure (A × E × E))) ∧
      ∀ᵐ u ∂(volume : Measure unitInterval), Tendsto (fun n => U n u) atTop (𝓝 (V u)) := by
  intro E zeroLaw Q R Q' R' hR
  let : MeasurableSpace (Option Bool) := ⊤
  let : DiscreteMeasurableSpace (Option Bool) := ⟨fun _ => trivial⟩
  have ht (i : Bool) (n : ℕ) : Measurable (tag i n) :=
    measurable_to_countable' (htag i n)
  let : OpensMeasurableSpace E :=
    inferInstanceAs (OpensMeasurableSpace (CadlagPath (cutoffAddresses D → ℝ) × Unit))
  have hQ (i : Bool) (n : ℕ) :
      Measurable (fun w => Q (tag i n w) (p i n w) (K n w)) :=
    (measurable_of_countable (fun z : Option Bool × ℕ × ℕ => Q z.1 z.2.1 z.2.2)).comp
      ((ht i n).prodMk ((hp i n).prodMk (hK n)))
  have hprod {A₀ : W → A} (hA₀ : Measurable A₀) {J₀ J₁ : W → ProbabilityMeasure E}
      (h₀ : Measurable J₀) (h₁ : Measurable J₁) :
      Measurable (fun w => (((diracProba (A₀ w)).prod ((J₀ w).prod (J₁ w)) :
        ProbabilityMeasure (A × E × E)) : Measure (A × E × E))) := by
    have hd : Measurable (fun w => diracProba (A₀ w)) :=
      (Measure.measurable_dirac.comp hA₀).subtype_mk
    have hp : Measurable (fun w => (J₀ w).prod (J₁ w)) :=
      (ProbabilityMeasure.measurable_fun_prod.comp (h₀.prodMk h₁)).subtype_mk
    exact ProbabilityMeasure.measurable_fun_prod.comp (hd.prodMk hp)
  let J (i : Bool) := (hR i).mk (fun w => R (tag' i w) (b i w))
  have hJ (i : Bool) : Measurable (J i) := (hR i).measurable_mk
  have heq (i : Bool) : ∀ᵐ w ∂ρ, R (tag' i w) (b i w) = J i w := (hR i).ae_eq_mk
  let R₀ (w : W) := (diracProba (P' w)).prod ((J false w).prod (J true w))
  have hR₀ : R' =ᵐ[ρ] R₀ := by
    filter_upwards [heq false, heq true] with w h₀ h₁
    dsimp only [R', R₀]
    rw [h₀, h₁]
  have hbind : (ρ.bind fun w => (R' w : Measure (A × E × E))) =
      (ρ.bind fun w => (R₀ w : Measure (A × E × E))) :=
    Measure.bind_congr_right (hR₀.mono fun _ hw => congrArg (fun m : ProbabilityMeasure (A × E × E) => (m : Measure (A × E × E))) hw)
  rw [hbind]
  apply exists_coupled_mixed_restart_observations ρ
    (fun n => hprod (hP n) (hQ false n) (hQ true n)) (hprod hP' (hJ false) (hJ true))
  have hsib (i : Bool) : ∀ᵐ w ∂ρ,
      Tendsto (fun n => Q (tag i n w) (p i n w) (K n w)) atTop (𝓝 (R (tag' i w) (b i w))) := by
    filter_upwards [hparam i] with w ⟨he, hsize⟩
    have hfixed : Tendsto (fun n => Q (tag' i w) (p i n w) (K n w)) atTop (𝓝 (R (tag' i w) (b i w))) := by
      cases hmode : tag' i w with
      | none =>
        simpa only [Q, R, hmode, Option.elim_none] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => zeroLaw) atTop (𝓝 zeroLaw))
      | some j =>
        obtain ⟨hb, hinf, hratio⟩ := hsize j hmode
        cases j
        · simpa only [Q, R, hmode, Option.elim_some, Bool.false_eq_true, ite_false] using
            tendsto_ordinaryBinaryDepthObservationLaw hq (hOrd _ hb) hinf hratio
        · simpa only [Q, R, hmode, Option.elim_some, ite_true] using
            tendsto_pointedBinaryDepthObservationLaw hq (hPt _ hb) hinf hratio
    exact hfixed.congr' (he.mono fun _ hn => congrArg (fun m => Q m _ _) hn.symm)
  filter_upwards [hlim, hsib false, hsib true, heq false, heq true] with w hw h₀ h₁ e₀ e₁
  rw [e₀] at h₀
  rw [e₁] at h₁
  have hdirac : Tendsto (fun n => diracProba (P n w)) atTop (𝓝 (diracProba (P' w))) :=
    continuous_diracProba.continuousAt.tendsto.comp hw
  have hchildren : Tendsto (fun n =>
      (Q (tag false n w) (p false n w) (K n w)).prod (Q (tag true n w) (p true n w) (K n w))) atTop
      (𝓝 ((J false w).prod (J true w))) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (h₀.prodMk_nhds h₁)
  exact (ProbabilityMeasure.continuous_prod (α := A) (β := E × E)).continuousAt.tendsto.comp
    (hdirac.prodMk_nhds hchildren)

/-- The area-tilted environment has an absolutely continuous
marginal, including when its ordinary environment is a product. -/
theorem areaTilted_environment_absolutelyContinuous
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x r : ℝ} {Ar : Ω → Measure (ℕ → ℕ)} {P : Measure (Ω × (ℕ → ℕ))}
    (hP : IsAreaTiltedLaw x μ r Ar P) :
    P.map Prod.fst ≪ μ := by
  refine Measure.AbsolutelyContinuous.mk fun S hS hS₀ => ?_
  rw [Measure.map_apply measurable_fst hS,
    show Prod.fst ⁻¹' S = S ×ˢ (univ : Set (ℕ → ℕ)) from Set.ext (fun _ => ⟨fun h => ⟨h, mem_univ _⟩, And.left⟩),
    hP S hS univ MeasurableSet.univ, Measure.restrict_eq_zero.mpr hS₀, lintegral_zero_measure, mul_zero]

/-- At a stopped live cut, replacing the joint environment of the
two fresh continuations by an area tilt preserves their disjoint
positive discontinuity dates. The leaf coordinate stays in the law. -/
theorem ae_stoppedHistory_areaTilted_restart_readouts_disjoint
    {W V : Type*} [MeasurableSpace W] [MeasurableSpace V]
    {μ : Measure W} {σ : Measure V} [SFinite σ] [SFinite μ] {c : Characteristics}
    [NullSingletonClass c.levy] {ξ : W → Path} {ζ : W → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (k : JumpCutIndex) {E : Set W} (hE : MeasurableSet E)
    (hlive : ∀ w ∈ E, jumpCut k (ξ w) < ζ w)
    {x α : ℝ} (hx : 0 < x) (hα : α < 0) {b : ℝ≥0} (hb : 0 < b)
    {y₁ y₂ : V → Ulam → Path} {z₁ z₂ : V → Ulam → ℝ≥0∞}
    (h₁ : IsCellDriving c y₁ z₁ σ) (h₂ : IsCellDriving c y₂ z₂ σ)
    (hcad₁ : ∀ᵐ v ∂σ, ∀ u, IsCadlag (cellAt α 1 (y₁ v) (z₁ v) u))
    (hcad₂ : ∀ᵐ v ∂σ, ∀ u, IsCadlag (cellAt α 1 (y₂ v) (z₂ v) u))
    (hage₁ : ∀ᵐ v ∂σ, ∀ u, IsCadlag (cell α 1 (y₁ v) (z₁ v) u))
    (hage₂ : ∀ᵐ v ∂σ, ∀ u, IsCadlag (cell α 1 (y₂ v) (z₂ v) u))
    (hfin₁ : ∀ᵐ v ∂σ, ∀ d > (0 : ℝ), ∀ T, (retainedBirths α 1 d (y₁ v) (z₁ v) T).Finite)
    (hfin₂ : ∀ᵐ v ∂σ, ∀ d > (0 : ℝ), ∀ T, (retainedBirths α 1 d (y₂ v) (z₂ v) T).Finite)
    {z r : ℝ} {Ar : V → Measure (ℕ → ℕ)} {P : Measure (V × (ℕ → ℕ))} [SFinite P]
    (hP : IsAreaTiltedLaw z σ r Ar P) :
    let H (w : W) := jumpCutHistory k (N4.driverPath hξ w)
    ∀ᵐ p ∂((μ.restrict E).map H).prod P,
      let a := stoppedHistoryMark p.1
      let S := (x * Real.exp a.1).toNNReal
      let m := ((S : ℝ) * Real.exp a.2).toNNReal
      a.2 < 0 → ∀ t : ℝ≥0, 0 < t → ∀ v w : List Bool,
        ContinuousAt (fun s => cellBinaryReadout α (m : ℝ) b (y₁ p.2.1) (z₁ p.2.1) s v) t ∨
        ContinuousAt (fun s => cellBinaryReadout α ((S - m : ℝ≥0) : ℝ) b (y₂ p.2.1) (z₂ p.2.1) s w) t := by
  intro H
  let ν := (μ.restrict E).map H
  have h := ae_stoppedHistory_prod_restart_readouts_disjoint hξ k hE hlive hx hα hb h₁ h₂
    hcad₁ hcad₂ hage₁ hage₂ hfin₁ hfin₂
  have hac : ν.prod (P.map Prod.fst) ≪ ν.prod σ :=
    (Measure.AbsolutelyContinuous.rfl : ν ≪ ν).prod (areaTilted_environment_absolutelyContinuous hP)
  have hmeasure : MeasurePreserving (Prod.map id Prod.fst) (ν.prod P) (ν.prod (P.map Prod.fst)) :=
    (MeasurePreserving.id ν).prod (measurable_fst.measurePreserving P)
  exact hmeasure.quasiMeasurePreserving.ae (hac.ae_le h)

/-- The exceptional cutoffs may grow at each successor. Their
countable union suffices to specialize all depths to floor cutoffs
along one sequence tending to zero. -/
theorem exists_pointed_binary_depth_sequence_of_moving_step
    {q : ℕ → NNReal} {c γ θ : ℝ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → Ulam → Path} {L : Ω → Ulam → ℝ≥0∞}
    (zero : ∃ C : Set ℝ, C.Countable ∧ ∀ b ∈ Ioo (0 : ℝ) 1, b ∉ C →
      PointedMovingBinaryDepthLaw q c γ θ b 0 μ Y L)
    (step : ∀ (C : Set ℝ), C.Countable → ∀ D,
      (∀ b ∈ Ioo (0 : ℝ) 1, b ∉ C → PointedMovingBinaryDepthLaw q c γ θ b D μ Y L) →
        ∃ C' : Set ℝ, C'.Countable ∧ ∀ b ∈ Ioo (0 : ℝ) 1, b ∉ C' →
          PointedMovingBinaryDepthLaw q c γ θ b (D + 1) μ Y L) :
    ∃ b : ℕ → ℝ, (∀ k, 0 < b k) ∧ Tendsto b atTop (𝓝 0) ∧
      ∀ k, FiniteBinaryCutoffAtLaws q c γ θ (b k) (perimeterCutoff (b k))
        (pointedBoltzmannLaw q) μ PMap.map Y L := by
  have hD (D : ℕ) : ∃ C : Set ℝ, C.Countable ∧ ∀ b ∈ Ioo (0 : ℝ) 1, b ∉ C →
      PointedMovingBinaryDepthLaw q c γ θ b D μ Y L := by
    induction D with
    | zero => exact zero
    | succ D ih =>
      obtain ⟨C, hC, h⟩ := ih
      exact step C hC D h
  choose C hC h using hD
  obtain ⟨b, hb, hlim⟩ := exists_cutoffSequence_avoiding (Set.countable_iUnion hC)
  refine ⟨b, fun k => (hb k).1.1, hlim, fun k => ?_⟩
  apply finiteBinaryCutoffAtLaws_intro
  intro D
  have ht := tendsto_normalized_cutoff_thresholds (p := fun n => n + 1)
    Nat.succ_pos (tendsto_add_atTop_nat 1) (hb k).1.1
  exact h D (b k) (hb k).1 (fun hn => (hb k).2 (Set.mem_iUnion_of_mem D hn))
    _ _ Nat.succ_pos (tendsto_add_atTop_nat 1) ht.1

/-- Remove the depth and positive mass cutoffs on the pointed law
after proving the moving binary laws. -/
theorem tendstoInLaw_pointed_ranked_of_binary_sequence
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} (hξ : IsCellDriving cL ξ ζ ν)
    {Ar : Ω → Measure (ℕ → ℕ)}
    (hAr : ∀ᵐ w ∂ν, IsAreaMeasure (1 - θ) 1 (ξ w) (ζ w) (θ + 1 / 2) (Ar w))
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsAreaTiltedLaw 1 ν (θ + 1 / 2) Ar P)
    {b : ℕ → ℝ} (hbpos : ∀ k, 0 < b k) (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ k, FiniteBinaryCutoffAtLaws q c γ θ (b k) (perimeterCutoff (b k))
      (pointedBoltzmannLaw q) P PMap.map (fun w => ξ w.1) (fun w => ζ w.1)) :
    TendstoInLaw atTop (pointedBoltzmannLaw q) (fun n w => rankedBallPath θ n w.map)
      P (fun w => rankedCellPath q c γ θ ξ ζ w.1) := by
  have hhalf : 1 / 2 < θ := by linarith
  obtain ⟨c', hc', had, hlo⟩ := P52.exists_admissible_kappaTheta_cell ⟨hhalf, hq.2.2.2.2.1.le⟩
  have he := P66.kappaThetaCell_unique hhalf hL hc'
  have ha : cL.IsAdmissible (θ + 3 / 2) := he.symm ▸ had
  have hl : cL.IsLowerRoot (θ + 1 / 2) (θ + 3 / 2) := he.symm ▸ hlo
  let : IsProbabilityMeasure P := by
    constructor
    rw [← Set.univ_prod_univ, hP _ MeasurableSet.univ _ MeasurableSet.univ,
      Measure.restrict_univ, N20.lintegral_area_univ hξ ha hl zero_lt_one hAr]
    simp
  let (n : ℕ) : IsProbabilityMeasure (pointedBoltzmannLaw q (n + 1)) :=
    N12.pointedBoltzmannLaw_prob q (Nat.succ_pos n) (P63.partWpt_pos hq (Nat.succ_pos n))
      (P63.partWpt_ne_top hq (Nat.succ_pos n)).lt_top
  have hcut (k : ℕ) : TendstoInLaw atTop (fun n => pointedBoltzmannLaw q (n + 1))
      (fun n w => cutHolePathAt θ (perimeterCutoff (b k) (n + 1)) (n + 1) w.map)
      P (fun w => scaledRetainedCellPathAt q c γ θ ξ ζ (b k) w.1) := by
    obtain ⟨_, hK⟩ := exists_reciprocal_le_perimeterCutoff (hbpos k)
    exact tendstoInLaw_pointed_cutHoleAt_of_binary_depths hq hθ hL hξ hAr hP (hbpos k)
      (perimeterCutoff (b k)) (Eventually.of_forall fun n => hK (n + 1)) (h k)
  have hX := aePath_areaTilted_rankedCell_of_proposition6_6 h66 hq hθ hL hξ hP
  obtain ⟨_, hconv, hcell⟩ := hasRankedCutoffLimit_of_retained_sequence hq
    (μ := pointedBoltzmannLaw q) (Lcut := fun k ℓ w => cutHolePathAt θ (perimeterCutoff (b k) ℓ) ℓ w.map)
    (ξ := fun w : Ω × (ℕ → ℕ) => ξ w.1) (ζ := fun w : Ω × (ℕ → ℕ) => ζ w.1) hX hcut
    (ae_tendstoUniformlyOn_areaTilted_rankedRetainedCellPath hq hL hξ hP hb)
  exact tendstoInLaw_of_succ_of_aePath (aePath_rankedBall_pointed q θ 0)
    (tendstoInLaw_ranked_of_metric_cutoffs (fun n => aePath_rankedBall_pointed q θ (n + 1))
      hX hconv (fun T _ hη => tendsto_pointed_cutHole_metric_error_of_sequence hq
        (T68W.ae_cutoff_firstHalt_exploredPath q) hb (fun k => perimeterCutoff_le (hbpos k).le) T hη) hcell)

/-- Reduce the pointed clause of Theorem 6.8 (`thm:GF`) to its
moving binary depth induction. The ordinary limit is supplied
explicitly at every depth used by an ordinary continuation. -/
theorem pointed_clause_of_moving_binary_depth_step
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → Ulam → Path} {L : Ω → Ulam → ℝ≥0∞} (hξ : IsCellDriving cL Y L μ)
    {Ar : Ω → Measure (ℕ → ℕ)}
    (hAr : ∀ᵐ w ∂μ, IsAreaMeasure (1 - θ) 1 (Y w) (L w) (θ + 1 / 2) (Ar w))
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsAreaTiltedLaw 1 μ (θ + 1 / 2) Ar P)
    (ordinary : ∀ D, ∃ B : Set ℝ, B.Countable ∧ ∀ b ∈ Ioo (0 : ℝ) 1, b ∉ B →
      OrdinaryMovingBinaryDepthLaw q c γ θ b D μ Y L) :
    let Y' (w : Ω × (ℕ → ℕ)) := Y w.1
    let L' (w : Ω × (ℕ → ℕ)) := L w.1
    (∃ C : Set ℝ, C.Countable ∧ ∀ b ∈ Ioo (0 : ℝ) 1, b ∉ C →
      PointedMovingBinaryDepthLaw q c γ θ b 0 P Y' L') →
    (∀ (C : Set ℝ), C.Countable → ∀ D,
      (∀ j b, b ∈ Ioo (0 : ℝ) 1 → b ∉ C → OrdinaryMovingBinaryDepthLaw q c γ θ b j μ Y L) →
      (∀ b ∈ Ioo (0 : ℝ) 1, b ∉ C → PointedMovingBinaryDepthLaw q c γ θ b D P Y' L') →
      ∃ C' : Set ℝ, C'.Countable ∧ ∀ b ∈ Ioo (0 : ℝ) 1, b ∉ C' →
        PointedMovingBinaryDepthLaw q c γ θ b (D + 1) P Y' L') →
    (∀ᵐ w ∂P, ∀ t, popSum (1 - θ) 1 (Y w.1) (L w.1) (θ + 3 / 2) t < ⊤) ∧
    TendstoInLaw atTop (pointedBoltzmannLaw q) (fun n w => rankedBallPath θ n w.map)
      P (fun w => rankedCellPath q c γ θ Y L w.1) := by
  intro Y' L' zero step
  choose B hB hOrd using ordinary
  let S := ⋃ j, B j
  have hS : S.Countable := Set.countable_iUnion hB
  have hsuccessor (C : Set ℝ) (hC : C.Countable) (D : ℕ)
      (hp : ∀ b ∈ Ioo (0 : ℝ) 1, b ∉ C → PointedMovingBinaryDepthLaw q c γ θ b D P Y' L') :=
    step (C ∪ S) (hC.union hS) D
      (fun j b hb hn => hOrd j b hb (fun he => hn (Or.inr (mem_iUnion_of_mem j he))))
      (fun b hb hn => hp b hb (fun he => hn (Or.inl he)))
  obtain ⟨b, hbpos, hb, h⟩ := exists_pointed_binary_depth_sequence_of_moving_step zero hsuccessor
  exact ⟨ae_areaTilted_kappaTheta_popSum_finite hθ hq.2.2.2.2.1 hL hξ hP,
    tendstoInLaw_pointed_ranked_of_binary_sequence h66 hq hθ hL hξ hAr hP hbpos hb h⟩

/-- For the ordinary continuations in the pointed induction, one
countable exceptional set suffices at all finite binary depths.
Proposition 6.6 and the ordinary parent matches supply these laws. -/
theorem exists_countable_ordinary_restart_depth_laws_of_proposition6_6
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} {Y : Ω → Ulam → Path} {L : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving cL Y L μ) :
    ∃ B : Set ℝ, B.Countable ∧ ∀ D b, b ∈ Ioo (0 : ℝ) 1 → b ∉ B →
      OrdinaryMovingBinaryDepthLaw q c γ θ b D μ Y L := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  have hθ0 : 1 / 2 < θ := by linarith
  obtain ⟨hu, hl⟩ := P52.roots_of_kappaTheta hθ0 hL.2.2
  have hfinite {ω : ℝ} (hω : ω ∈ Ioo θ (2 * θ + 1)) :
      ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Icc ω (ω + r), cL.kappa x ≠ ⊤ := by
    refine ⟨(2 * θ + 1 - ω) / 2, by linarith [hω.2], ?_⟩
    intro x hx
    rw [hL.2.2 _ ⟨hω.1.trans_le hx.1, by linarith [hx.2, hω.2]⟩]
    exact EReal.coe_ne_top _
  obtain ⟨cp, hp⟩ := existsShift_proof cL _ hu.1 hu.2.2.1 (hfinite ⟨by linarith, by linarith⟩)
  obtain ⟨cm, hm⟩ := existsShift_proof cL _ hl.1 hl.2.2.1 (hfinite ⟨by linarith, by linarith⟩)
  obtain ⟨Ωp, mp, μp, yp, ζp, hyp⟩ := exists_driver cp
  obtain ⟨Ωm, mm, μm, ym, ζm, hym⟩ := exists_driver cm
  let : MeasurableSpace Ωp := mp
  let : MeasurableSpace Ωm := mm
  have hdepth (D : ℕ) :
      ∃ B : Set ℝ, B.Countable ∧ ∀ b ∈ Ioo (0 : ℝ) 1, b ∉ B →
        OrdinaryMovingBinaryDepthLaw q c γ θ b D μ Y L := by
    induction D with
    | zero => exact exists_countable_badCutoffs_binary_moving_depthZero h66 hq hθ hL hp hm hξ hyp hym
    | succ D ih =>
      obtain ⟨B,hB,hD⟩ := ih
      obtain ⟨C,hC,h⟩ := exists_countable_ordinary_moving_parent_matches h66 hq hθ hL hp hm hξ hyp hym D hB
      exact ⟨C,hC,fun b hb hn =>
        ordinaryMovingBinaryDepthLaw_succ_of_parent_matches hq (fun a ha => hD a ha.1 ha.2)
          (h b hb hn).1 (h b hb hn).2⟩
  choose B hB h using hdepth
  exact ⟨⋃ D, B D, Set.countable_iUnion hB, fun D b hb hn =>
    h D b hb (fun he => hn (Set.mem_iUnion_of_mem D he))⟩

end GrowthFragmentationMartingales.T68W
