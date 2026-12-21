/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.TiltedCutoff
public import GrowthFragmentationMartingales.Proofs.T68R.CutoffGeometry
public import GrowthFragmentationMartingales.Proofs.T68R.InfiniteTransfer
public import GrowthFragmentationMartingales.Proofs.T68.Series
public import GrowthFragmentationMartingales.Proofs.T68.TiltedCycleHeight
public import GrowthFragmentationMartingales.Proofs.P46.AreaCylinder
public import PlanarMapsGrowthFragmentations.Proofs.Theorem1Core

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

open T68

/-- The selected-dart height witness at each actual cutoff halt. -/
def CutoffAmbientHeight (q : ℕ → NNReal) : Prop :=
  ∀ ℓ cutoff, ∀ᵐ m ∂boltzmannLaw q ℓ,
    ∀ k, FirstHalt (cutoffLayerAlgorithm cutoff) m k →
      ∀ d ∈ ((cutoffLayerAlgorithm cutoff).explore m k).sides,
        ExploredPath ((cutoffLayerAlgorithm cutoff).explore m k)
          (faceHeight m.toRootedMap (m.leftFace d)) d

/-- The geometric discard agrees with the erased ancestry on ordinary maps. -/
def CutoffDiscardAgreement (q : ℕ → NNReal) (θ : ℝ) : Prop :=
  ∀ k ℓ, ∀ᵐ m ∂boltzmannLaw q ℓ, frozenRankedBallPath θ k ℓ m = cutHolePath θ k ℓ m

theorem cutoffAmbientHeight (q : ℕ → NNReal) : CutoffAmbientHeight q :=
  T68W.ae_cutoff_firstHalt_exploredPath q

theorem cutoffDiscardAgreement (q : ℕ → NNReal) (θ : ℝ) : CutoffDiscardAgreement q θ := by
  intro k ℓ
  filter_upwards [P64.ae_finiteDart_boltzmannLaw q ℓ] with m hm
  let : Finite m.Dart := hm
  funext t
  exact frozenRankAt_eq_cutHoleRank θ ℓ (ℓ / (k + 1)) ⌊(ℓ : ℝ) ^ (θ - 1) * t⌋₊ m

/-- The joint cutoff limit after ranking, with its approximation on the
cell side. Map-side error bounds enter separately. -/
@[expose] def HasRankedCutoffLimit {W Ω : Type*} [MeasurableSpace W] [MeasurableSpace Ω]
    {p : ℝ} (μ : ℕ → Measure W) (ν : Measure Ω)
    (Lcut : ℕ → ℕ → W → ℝ≥0 → EllDec p) (X : Ω → ℝ≥0 → EllDec p) : Prop :=
  ∃ Xcut : ℕ → Ω → ℝ≥0 → EllDec p,
    (∀ k, TendstoInLaw atTop (fun n => μ (n + 1)) (fun n => Lcut k (n + 1)) ν (Xcut k)) ∧
    ∀ (T : ℝ≥0) (η : ℝ), 0 < η →
      Tendsto (fun k => ν {w | ∃ t ≤ T, η < dist (Xcut k w t) (X w t)}) atTop (𝓝 0)

/-- Remaining cutoff inputs to the three clauses of Theorem 6.8. -/
structure RankedCutoffLimits {Ω : Type} [MeasurableSpace Ω]
    (q : ℕ → NNReal) (c γ θ : ℝ) (μ : Measure Ω) (ξ : Ω → Ulam → Path)
    (ζ : Ω → Ulam → ℝ≥0∞) : Prop where
  ordinary : HasRankedCutoffLimit (boltzmannLaw q) μ (cutHolePath θ) (rankedCellPath q c γ θ ξ ζ)
  infinite : ∀ (P : Measure (Ω × (ℕ → ℕ))), IsTiltedLaw (1 - θ) 1 ξ ζ μ (θ + 3 / 2) P →
    ∀ U : ℕ → Measure BMap, (∀ k, 1 ≤ k → IsInfiniteBoltzmann q k (U k)) →
      HasRankedCutoffLimit U P (frozenRankedBallPath θ) (fun w => rankedCellPath q c γ θ ξ ζ w.1)
  pointed : ∀ Ar : Ω → Measure (ℕ → ℕ),
    (∀ᵐ w ∂μ, IsAreaMeasure (1 - θ) 1 (ξ w) (ζ w) (θ + 1 / 2) (Ar w)) →
    ∀ (P : Measure (Ω × (ℕ → ℕ))), IsAreaTiltedLaw 1 μ (θ + 1 / 2) Ar P →
      HasRankedCutoffLimit (pointedBoltzmannLaw q) P (fun k ℓ w => cutHolePath θ k ℓ w.map)
        (fun w => rankedCellPath q c γ θ ξ ζ w.1)

/-- The three limits and the two finiteness assertions of Theorem 6.8
follow from Proposition 6.6 and the remaining cutoff inputs. -/
theorem theorem6_8_of_proposition6_6_of_ranked_cutoffs
    (h66 : Proposition6_6)
    (hinputs : ∀ (q : ℕ → NNReal) (c γ θ : ℝ), IsWeightClass q c γ θ → 1 < θ →
      ∀ cL : Characteristics, IsKappaThetaCell θ cL →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞),
        IsCellDriving cL ξ ζ μ → RankedCutoffLimits q c γ θ μ ξ ζ) :
    Theorem6_8 := by
  intro q c γ θ hq hθ cL hL Ω mΩ μ ξ ζ hξ
  dsimp only
  have hcut := hinputs q c γ θ hq hθ cL hL Ω μ ξ ζ hξ
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  have hθ' := hq.2.2.2.2.1
  have hhalf : 1 / 2 < θ := by linarith
  obtain ⟨c', hc', had, hlo⟩ := P52.exists_admissible_kappaTheta_cell ⟨hhalf, hθ'.le⟩
  have he := P66.kappaThetaCell_unique hhalf hL hc'
  have ha : cL.IsAdmissible (θ + 3 / 2) := he.symm ▸ had
  have hlow : cL.IsLowerRoot (θ + 1 / 2) (θ + 3 / 2) := he.symm ▸ hlo
  obtain ⟨Xcut, hconv, hcell⟩ := hcut.ordinary
  have hOrd := tendstoInLaw_ordinary_rankedBall_of_cutoffs hq (cutoffAmbientHeight q)
    (aePath_ordinary_rankedCell_of_proposition6_6 h66 hq hθ hL hξ) hconv hcell
  obtain ⟨hfin, hfinInf, hfinPt⟩ := ae_kappaTheta_popSum_finite_three_laws hθ hθ' hL hξ
  refine ⟨aqSeries_lt_top hq hθ, ⟨hfin, hOrd⟩, ?_, ?_⟩
  · intro P hP
    refine ⟨hfinInf P hP, fun U hU => ?_⟩
    let : IsProbabilityMeasure P :=
      N21.isProbabilityMeasure_of_isTiltedLaw hξ zero_lt_one ⟨ha.2.1.le, ha.2.2.2.1⟩ ha.1 hP
    obtain ⟨Xcut, hconv, hcell⟩ := hcut.infinite P hP U hU
    refine tendstoInLaw_infinite_rankedBall_of_cutoffs hq hU
      (aePath_upperTilted_rankedCell_of_proposition6_6 h66 hq hθ hL hξ hP)
      hconv (fun T η hη => ?_) hcell
    obtain ⟨t, ht, ht'⟩ := exists_aeContinuousAt_ge hOrd.aePath_limit T
    exact tendsto_infinite_frozenRankedBall_error_of_ordinary hq hθ hL hξ hOrd U hU
      ht ht' (cutoffAmbientHeight q) (cutoffDiscardAgreement q θ) hη
  · intro Ar hAr P hP
    refine ⟨hfinPt Ar P hP, ?_⟩
    let : IsProbabilityMeasure P := by
      constructor
      rw [← Set.univ_prod_univ, hP _ MeasurableSet.univ _ MeasurableSet.univ,
        Measure.restrict_univ, N20.lintegral_area_univ hξ ha hlow zero_lt_one hAr]
      simp
    obtain ⟨Xcut, hconv, hcell⟩ := hcut.pointed Ar hAr P hP
    exact tendstoInLaw_pointed_rankedBall_of_cutoffs hq (cutoffAmbientHeight q)
      (aePath_areaTilted_rankedCell_of_proposition6_6 h66 hq hθ hL hξ hP) hconv hcell


/-- The height-time inputs from Proposition 6.6. Under the tilted
laws this is the distinguished, tagged path. -/
structure RankedBranchLimits {Ω : Type} [MeasurableSpace Ω]
    (q : ℕ → NNReal) (c γ θ : ℝ) (μ : Measure Ω) (ξ : Ω → Ulam → Path)
    (ζ : Ω → Ulam → ℝ≥0∞) : Prop where
  ordinary : TendstoInLaw atTop (boltzmannLaw q)
    (fun ℓ => ordinaryLayerPath ℓ ((ℓ : ℝ) ^ (θ - 1)).toNNReal)
    μ (fun w t => cellAt (1 - θ) 1 (ξ w) (ζ w) []
      (Real.toNNReal (2 * cq c θ / aq q γ * t)))
  infinite : ∀ (P : Measure (Ω × (ℕ → ℕ))), IsTiltedLaw (1 - θ) 1 ξ ζ μ (θ + 3 / 2) P →
    ∀ U : ℕ → Measure BMap, (∀ k, 1 ≤ k → IsInfiniteBoltzmann q k (U k)) →
      TendstoInLaw atTop U
        (fun ℓ => infiniteLayerPath ℓ ((ℓ : ℝ) ^ (θ - 1)).toNNReal)
        P (fun w t => (taggedPath (1 - θ) 1 (ξ w.1) (ζ w.1) w.2
          (Real.toNNReal (2 * cq c θ / aq q γ * t))).1)
  pointed : ∀ Ar : Ω → Measure (ℕ → ℕ),
    (∀ᵐ w ∂μ, IsAreaMeasure (1 - θ) 1 (ξ w) (ζ w) (θ + 1 / 2) (Ar w)) →
    ∀ (P : Measure (Ω × (ℕ → ℕ))), IsAreaTiltedLaw 1 μ (θ + 1 / 2) Ar P →
      TendstoInLaw atTop (pointedBoltzmannLaw q)
        (fun ℓ => pointedLayerPath ℓ ((ℓ : ℝ) ^ (θ - 1)).toNNReal)
        P (fun w t => (taggedPath (1 - θ) 1 (ξ w.1) (ζ w.1) w.2
          (Real.toNNReal (2 * cq c θ / aq q γ * t))).1)

/-- The three single-branch inputs are available from the reciprocal
clock and absorption estimates of Theorem 6.8 (`eq:cycleheight`). -/
theorem rankedBranchLimits_of_proposition6_6 (h66 : Proposition6_6)
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} (hξ : IsCellDriving cL ξ ζ μ) :
    RankedBranchLimits q c γ θ μ ξ ζ :=
  ⟨tendstoInLaw_ordinary_rootCellAt_of_proposition6_6 h66 hq hθ hL hξ,
    fun _ hP U hU => tendstoInLaw_infinite_taggedPath_of_proposition6_6 h66 hq hθ hL U hU hξ hP,
    fun _ hAr _ hP => tendstoInLaw_pointed_taggedPath_of_proposition6_6 h66 hq hθ hL hξ hAr hP⟩

/-- Assembly with the single-branch convergence provided by Proposition
6.6 and the passage to the cutoff genealogy as an explicit input. -/
theorem theorem6_8_of_proposition6_6_of_branching (h66 : Proposition6_6)
    (hbranching : ∀ (q : ℕ → NNReal) (c γ θ : ℝ), IsWeightClass q c γ θ → 1 < θ →
      ∀ cL : Characteristics, IsKappaThetaCell θ cL →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞),
        IsCellDriving cL ξ ζ μ → RankedBranchLimits q c γ θ μ ξ ζ → RankedCutoffLimits q c γ θ μ ξ ζ) :
    Theorem6_8 :=
  theorem6_8_of_proposition6_6_of_ranked_cutoffs h66
    (fun q c γ θ hq hθ cL hL Ω mΩ μ ξ ζ hξ =>
      @hbranching q c γ θ hq hθ cL hL Ω mΩ μ ξ ζ hξ
        (@rankedBranchLimits_of_proposition6_6 h66 q c γ θ hq hθ cL hL Ω mΩ μ ξ ζ hξ))


/-- The continuous ancestry cutoff on the height and size axes of Theorem 6.8. -/
@[expose] noncomputable def scaledRetainedCellPathAt {Ω : Type*} (q : ℕ → NNReal) (c γ θ : ℝ)
    (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞) (b : ℝ) (w : Ω) (t : ℝ≥0) :
    EllDec (θ + 3 / 2) :=
  rankedRetainedCellPath (1 - θ) 1 (θ + 3 / 2) b (ξ w) (ζ w)
    (Real.toNNReal ((2 * cq c θ / aq q γ) * t))

/-- The continuous ancestry cutoff at fraction `1 / (k + 1)`. -/
@[expose] noncomputable def scaledRetainedCellPath {Ω : Type*} (q : ℕ → NNReal) (c γ θ : ℝ)
    (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞) (k : ℕ) :=
  scaledRetainedCellPathAt q c γ θ ξ ζ (1 / ((k : ℝ) + 1))

private theorem frozenRankedBallPath_at_root_cutoff (θ : ℝ) (hp : 1 ≤ θ + 3 / 2)
    {ℓ : ℕ} {m : BMap} (h : m.perimeter = 2 * ℓ) :
    frozenRankedBallPath θ 0 ℓ m = fun _ => 0 := by
  have hm : m.boundary.length / 2 ≤ ℓ := by rw [length_boundary, h]; omega
  funext t
  change frozenRankAt (θ + 3 / 2) ℓ (ℓ / (0 + 1)) ⌊(ℓ : ℝ) ^ (θ - 1) * t⌋₊ m = 0
  generalize ⌊(ℓ : ℝ) ^ (θ - 1) * t⌋₊ = r
  simp only [zero_add, Nat.div_one]
  by_cases hn : ∃ n, FirstSettled m r n
  · obtain ⟨n, hn⟩ := hn
    rw [frozenRankAt_of_firstSettled hn]
    let H := frozenAncestry layerAlgorithm m ℓ n
    change rankFamily (θ + 3 / 2) (fun i : Fin H.length => if H[i].2 then 0 else
      (H[i].1.length : ℝ) / 2 / ℓ) = 0
    have hzero (i : Fin H.length) : H[i].2 = true :=
      frozenAncestry_all_marked layerAlgorithm m hm n _ (List.getElem_mem i.isLt)
    simp only [hzero, ite_true, rankFamily_const_zero hp]
  · rw [frozenRankAt_of_no_firstSettled hn]

private theorem scaledRetainedCellPath_at_root_cutoff {q : ℕ → NNReal} {c γ θ : ℝ}
    (hp : 1 ≤ θ + 3 / 2)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {cL : Characteristics}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} (hξ : IsCellDriving cL ξ ζ μ) (w : Ω) :
    scaledRetainedCellPath q c γ θ ξ ζ 0 w = fun _ => 0 := by
  classical
  let α := 1 - θ
  have hroot : cell α 1 (ξ w) (ζ w) [] 0 ≤ 1 := by
    change cellProcess α 1 (ξ w []) (ζ w []) 0 ≤ 1
    by_cases hz : 0 < ζ w []
    · have h := N5.cellProcess_eventTime (α := α) ((hξ.isDriver []).cadlag w)
        zero_lt_one (s := 0) hz
      simpa [N5.eventTime, LampertiPath.clock_zero, (hξ.isDriver []).zero w] using h.le
    · have hz' : ζ w [] = 0 := le_antisymm (le_of_not_gt hz) bot_le
      simp [hz', cellProcess, lampertiTotal]
  have hfail : ∀ (u : Ulam) (t : ℝ≥0), ¬ cellRetainedAtAge α 1 (ξ w) (ζ w) 1 u t := by
    intro u
    induction u with
    | nil =>
      exact fun _ ht => (not_lt_of_ge hroot) (ht 0 bot_le)
    | cons j u ih =>
      exact fun _ ht => ih _ ht.2
  funext t
  unfold scaledRetainedCellPath scaledRetainedCellPathAt rankedRetainedCellPath
  have hcut : (1 / ((↑(0 : ℕ) : ℝ) + 1)) = 1 := by norm_num
  rw [hcut]
  have he : (fun u : Ulam => if cellRetainedAtAge α 1 (ξ w) (ζ w) 1 u
      (Real.toNNReal ((2 * cq c θ / aq q γ) * t) - (birthTime α 1 (ξ w) (ζ w) u).toNNReal)
      then cellAt α 1 (ξ w) (ζ w) u (Real.toNNReal ((2 * cq c θ / aq q γ) * t)) else 0) =
      fun _ => 0 := by
    funext u
    rw [ite_eq_right (hfail u _)]
  rw [he, rankFamily_const_zero hp]

private theorem tendstoInLaw_zero_of_succ {V Ω : Type*} [MeasurableSpace V] [MeasurableSpace Ω]
    {μ : ℕ → Measure V} {ν : Measure Ω} {Y : ℕ → V → Path} {Z : Ω → Path} {p : ℝ}
    (h : TendstoInLaw atTop μ Y ν Z) :
    TendstoInLaw atTop (fun n => μ (n + 1)) (fun _ _ _ => (0 : EllDec p)) ν (fun _ _ => 0) := by
  refine ⟨fun _ => ⟨fun _ => aemeasurable_const, aemeasurable_const⟩,
    ⟨fun _ => aemeasurable_const, aemeasurable_const⟩, fun _ => ae_of_all _ fun _ => IsCadlag.const,
    ae_of_all _ fun _ => IsCadlag.const, ?_⟩
  intro Φ _ hb _
  let f : Path × Unit → ℝ := fun _ => Φ ((fun _ => 0), ())
  have H := h.2.2.2.2 f measurable_const
    (by obtain ⟨C, hC⟩ := hb; exact ⟨C, fun _ => hC _⟩)
    (fun _ _ _ _ _ _ _ _ => tendsto_const_nhds)
  have hs : StrictMono (fun n : ℕ => n + 1) := fun _ _ hlt => Nat.succ_lt_succ hlt
  exact H.comp hs.tendsto_atTop

/-- The cutoff at the entire initial perimeter has a zero retained
population under each of the three laws. -/
theorem retainedCutoffLaws_at_root_cutoff (h66 : Proposition6_6)
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} (hξ : IsCellDriving cL ξ ζ μ) :
    (TendstoInLaw atTop (fun n => boltzmannLaw q (n + 1))
      (fun n => cutHolePath θ 0 (n + 1)) μ (scaledRetainedCellPath q c γ θ ξ ζ 0)) ∧
    (∀ (P : Measure (Ω × (ℕ → ℕ))), IsTiltedLaw (1 - θ) 1 ξ ζ μ (θ + 3 / 2) P →
      ∀ U : ℕ → Measure BMap, (∀ k, 1 ≤ k → IsInfiniteBoltzmann q k (U k)) →
        TendstoInLaw atTop (fun n => U (n + 1)) (fun n => frozenRankedBallPath θ 0 (n + 1))
          P (fun w => scaledRetainedCellPath q c γ θ ξ ζ 0 w.1)) ∧
    (∀ Ar : Ω → Measure (ℕ → ℕ),
      (∀ᵐ w ∂μ, IsAreaMeasure (1 - θ) 1 (ξ w) (ζ w) (θ + 1 / 2) (Ar w)) →
      ∀ (P : Measure (Ω × (ℕ → ℕ))), IsAreaTiltedLaw 1 μ (θ + 1 / 2) Ar P →
        TendstoInLaw atTop (fun n => pointedBoltzmannLaw q (n + 1))
          (fun n w => cutHolePath θ 0 (n + 1) w.map)
          P (fun w => scaledRetainedCellPath q c γ θ ξ ζ 0 w.1)) := by
  have hp : 1 ≤ θ + 3 / 2 := by linarith
  have H := rankedBranchLimits_of_proposition6_6 h66 hq hθ hL hξ
  have hz (w : Ω) : scaledRetainedCellPath q c γ θ ξ ζ 0 w = fun _ => 0 :=
    scaledRetainedCellPath_at_root_cutoff hp hξ w
  refine ⟨?_, ?_, ?_⟩
  · refine Theorem1Node.TendstoInLaw.congr_ae (tendstoInLaw_zero_of_succ H.ordinary)
      (fun n => ?_) (ae_of_all _ fun w => (hz w).symm)
    have h := cutoffDiscardAgreement q θ 0 (n + 1)
    filter_upwards [h, P64.ae_finiteDart_perimeter_boltzmannLaw q (n + 1)] with m h hm
    exact (frozenRankedBallPath_at_root_cutoff θ hp hm.2).symm.trans h
  · intro P hP U hU
    refine Theorem1Node.TendstoInLaw.congr_ae (tendstoInLaw_zero_of_succ (H.infinite P hP U hU))
      (fun n => ?_) (ae_of_all _ fun w => (hz w.1).symm)
    filter_upwards [P66.ae_perimeter_infiniteBoltzmann hq layerAlgorithm (Nat.succ_pos n) (hU _ (Nat.succ_pos n))]
      with m hm using (frozenRankedBallPath_at_root_cutoff θ hp hm).symm
  · intro Ar hAr P hP
    refine Theorem1Node.TendstoInLaw.congr_ae (tendstoInLaw_zero_of_succ (H.pointed Ar hAr P hP))
      (fun n => ?_) (ae_of_all _ fun w => (hz w.1).symm)
    filter_upwards [ae_pointedBoltzmann_perimeter q (n + 1), ae_pointedBoltzmann_finiteDart q (n + 1)]
      with m hm hf
    let : Finite m.map.Dart := hf
    funext t
    rw [cutHolePath, cutHolePathAt, ← frozenRankAt_eq_cutHoleRank]
    exact congrFun (frozenRankedBallPath_at_root_cutoff θ hp hm).symm t

/-- The almost-sure age-path estimate supplies the cell approximation in
the ranked cutoff limit after the deterministic height scaling. -/
theorem hasRankedCutoffLimit_of_retained_sequence {W Ω : Type*} [MeasurableSpace W] [MeasurableSpace Ω]
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {μ : ℕ → Measure W} {ν : Measure Ω} [IsFiniteMeasure ν]
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {Lcut : ℕ → ℕ → W → ℝ≥0 → EllDec (θ + 3 / 2)}
    {b : ℕ → ℝ} (hX : AEPath ν (rankedCellPath q c γ θ ξ ζ))
    (hcut : ∀ k, TendstoInLaw atTop (fun n => μ (n + 1)) (fun n => Lcut k (n + 1))
      ν (scaledRetainedCellPathAt q c γ θ ξ ζ (b k)))
    (hunif : ∀ᵐ w ∂ν, ∀ T : ℝ≥0, TendstoUniformlyOn
      (fun k : ℕ => rankedRetainedCellPath (1 - θ) 1 (θ + 3 / 2) (b k) (ξ w) (ζ w))
      (fun t => rankFamily (θ + 3 / 2) fun u => cellAt (1 - θ) 1 (ξ w) (ζ w) u t)
      atTop (Iic T)) :
    HasRankedCutoffLimit μ ν Lcut (rankedCellPath q c γ θ ξ ζ) := by
  refine ⟨_, hcut, fun T η hη => ?_⟩
  let : SecondCountableTopology (EllDec (θ + 3 / 2)) := UniformSpace.secondCountable_of_separable _
  refine tendsto_measure_uniform_error_of_ae (fun k => (hcut k).aePath_limit) hX T ?_ hη
  filter_upwards [hunif] with w hw
  let a := (2 * cq c θ / aq q γ).toNNReal
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hw (a * T)) ε hε] with k hk t ht
  have ht' : a * t ≤ a * T := mul_le_mul_of_nonneg_left ht (by positivity)
  have he : Real.toNNReal ((2 * cq c θ / aq q γ) * t) = a * t := by
    rw [Real.toNNReal_mul (population_speed_pos hq).le, Real.toNNReal_coe]
  unfold scaledRetainedCellPathAt rankedCellPath
  rw [he]
  exact hk _ ht'

/-- The cell approximation at reciprocal cutoffs. -/
theorem hasRankedCutoffLimit_of_retained {W Ω : Type*} [MeasurableSpace W] [MeasurableSpace Ω]
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {μ : ℕ → Measure W} {ν : Measure Ω} [IsFiniteMeasure ν]
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {Lcut : ℕ → ℕ → W → ℝ≥0 → EllDec (θ + 3 / 2)}
    (hX : AEPath ν (rankedCellPath q c γ θ ξ ζ))
    (hcut : ∀ k, TendstoInLaw atTop (fun n => μ (n + 1)) (fun n => Lcut k (n + 1))
      ν (scaledRetainedCellPath q c γ θ ξ ζ k))
    (hunif : ∀ᵐ w ∂ν, ∀ T : ℝ≥0, TendstoUniformlyOn
      (fun k : ℕ => rankedRetainedCellPath (1 - θ) 1 (θ + 3 / 2) (1 / ((k : ℝ) + 1)) (ξ w) (ζ w))
      (fun t => rankFamily (θ + 3 / 2) fun u => cellAt (1 - θ) 1 (ξ w) (ζ w) u t)
      atTop (Iic T)) :
    HasRankedCutoffLimit μ ν Lcut (rankedCellPath q c γ θ ξ ζ) :=
  hasRankedCutoffLimit_of_retained_sequence hq hX hcut hunif

/-- The joint limits still needed for
Theorem 6.8. Here the cutoff targets are the actual continuous
retained paths and their approximation is already proved. -/
structure RetainedCutoffLaws {Ω : Type} [MeasurableSpace Ω]
    (q : ℕ → NNReal) (c γ θ : ℝ) (μ : Measure Ω) (ξ : Ω → Ulam → Path)
    (ζ : Ω → Ulam → ℝ≥0∞) : Prop where
  ordinary : ∀ k > 0, TendstoInLaw atTop (fun n => boltzmannLaw q (n + 1))
    (fun n => cutHolePath θ k (n + 1)) μ (scaledRetainedCellPath q c γ θ ξ ζ k)
  infinite : ∀ (P : Measure (Ω × (ℕ → ℕ))), IsTiltedLaw (1 - θ) 1 ξ ζ μ (θ + 3 / 2) P →
    ∀ U : ℕ → Measure BMap, (∀ k, 1 ≤ k → IsInfiniteBoltzmann q k (U k)) →
      ∀ k > 0, TendstoInLaw atTop (fun n => U (n + 1)) (fun n => frozenRankedBallPath θ k (n + 1))
        P (fun w => scaledRetainedCellPath q c γ θ ξ ζ k w.1)
  pointed : ∀ Ar : Ω → Measure (ℕ → ℕ),
    (∀ᵐ w ∂μ, IsAreaMeasure (1 - θ) 1 (ξ w) (ζ w) (θ + 1 / 2) (Ar w)) →
    ∀ (P : Measure (Ω × (ℕ → ℕ))), IsAreaTiltedLaw 1 μ (θ + 1 / 2) Ar P →
      ∀ k > 0, TendstoInLaw atTop (fun n => pointedBoltzmannLaw q (n + 1))
        (fun n w => cutHolePath θ k (n + 1) w.map)
        P (fun w => scaledRetainedCellPath q c γ θ ξ ζ k w.1)

/-- Cell-side approximation for each of the three ancestry cutoff laws. -/
theorem RetainedCutoffLaws.toRankedCutoffLimits (h66 : Proposition6_6)
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving cL ξ ζ μ) (H : RetainedCutoffLaws q c γ θ μ ξ ζ) :
    RankedCutoffLimits q c γ θ μ ξ ζ := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  have hθ' := hq.2.2.2.2.1
  have hhalf : 1 / 2 < θ := by linarith
  obtain ⟨c', hc', had, hlo⟩ := P52.exists_admissible_kappaTheta_cell ⟨hhalf, hθ'.le⟩
  have he := P66.kappaThetaCell_unique hhalf hL hc'
  have ha : cL.IsAdmissible (θ + 3 / 2) := he.symm ▸ had
  have hlow : cL.IsLowerRoot (θ + 1 / 2) (θ + 3 / 2) := he.symm ▸ hlo
  have hlim : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨h0ord, h0inf, h0pt⟩ := retainedCutoffLaws_at_root_cutoff h66 hq hθ hL hξ
  refine ⟨?_, ?_, ?_⟩
  · exact hasRankedCutoffLimit_of_retained hq
      (aePath_ordinary_rankedCell_of_proposition6_6 h66 hq hθ hL hξ)
      (fun k => match k with | 0 => h0ord | k + 1 => H.ordinary _ (Nat.succ_pos k))
      (ae_tendstoUniformlyOn_ordinary_rankedRetainedCellPath hq hL hξ hlim)
  · intro P hP U hU
    let : IsProbabilityMeasure P :=
      N21.isProbabilityMeasure_of_isTiltedLaw hξ zero_lt_one ⟨ha.2.1.le, ha.2.2.2.1⟩ ha.1 hP
    exact hasRankedCutoffLimit_of_retained hq
      (aePath_upperTilted_rankedCell_of_proposition6_6 h66 hq hθ hL hξ hP)
      (fun k => match k with
        | 0 => h0inf P hP U hU
        | k + 1 => H.infinite P hP U hU _ (Nat.succ_pos k))
      (ae_tendstoUniformlyOn_upperTilted_rankedRetainedCellPath hq hθ hL hξ hP hlim)
  · intro Ar hAr P hP
    let : IsProbabilityMeasure P := by
      constructor
      rw [← Set.univ_prod_univ, hP _ MeasurableSet.univ _ MeasurableSet.univ,
        Measure.restrict_univ, N20.lintegral_area_univ hξ ha hlow zero_lt_one hAr]
      simp
    exact hasRankedCutoffLimit_of_retained hq
      (aePath_areaTilted_rankedCell_of_proposition6_6 h66 hq hθ hL hξ hP)
      (fun k => match k with
        | 0 => h0pt Ar hAr P hP
        | k + 1 => H.pointed Ar hAr P hP _ (Nat.succ_pos k))
      (ae_tendstoUniformlyOn_areaTilted_rankedRetainedCellPath hq hL hξ hP hlim)

/-- The remaining passage to the retained genealogy is explicit.
The path, approximation, and infinite-map error estimates are
discharged by the ranked reductions. -/
theorem theorem6_8_of_proposition6_6_of_retained_cutoff_laws (h66 : Proposition6_6)
    (hbranching : ∀ (q : ℕ → NNReal) (c γ θ : ℝ), IsWeightClass q c γ θ → 1 < θ →
      ∀ cL : Characteristics, IsKappaThetaCell θ cL →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞),
        IsCellDriving cL ξ ζ μ → RankedBranchLimits q c γ θ μ ξ ζ → RetainedCutoffLaws q c γ θ μ ξ ζ) :
    Theorem6_8 :=
  theorem6_8_of_proposition6_6_of_branching h66
    (fun q c γ θ hq hθ cL hL Ω mΩ μ ξ ζ hξ H =>
      (@hbranching q c γ θ hq hθ cL hL Ω mΩ μ ξ ζ hξ H).toRankedCutoffLimits h66 hq hθ hL hξ)

end GrowthFragmentationMartingales.T68R
