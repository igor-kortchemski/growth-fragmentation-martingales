/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68I.Stopping
public import GrowthFragmentationMartingales.Proofs.T68R.InfiniteTransfer
public import GrowthFragmentationMartingales.Proofs.T68R.CellPaths
public import GrowthFragmentationMartingales.Proofs.S42.RankedPopulation

/-!
Factor the discrete stopped path through the finite sequence of ranked balls.
On the cell side reconstruct the stopped path from rational evaluations of
the enriched population. Apply the prefix density identities to the resulting
path laws.
-/

public section

open Set Filter Topology MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.T68I

open T68R

private theorem threshold_rankFamily_iff {J : Type*} {p a : ℝ} (hp : 1 ≤ p)
    {x : J → ℝ} (hx : ∀ i, 0 ≤ x i) (hs : Summable fun i => x i ^ p)
    (ha : 0 < a) (i : ℕ) :
    a < rankFamily p x i ↔ (i : ℝ≥0∞) < N28.pointPopulation x (Ioi a) := by
  rw [N28.pointPopulation_Ioi x ha.le, ← ENat.toENNReal_coe, ENat.toENNReal_lt,
    ← (T68.rankFamily_spec_and_sum hp x hx hs).1 a ha]
  let r := rankFamily p x
  constructor
  · intro hi
    have hc : ((i + 1 : ℕ) : ℕ∞) ≤ {j | a < r j}.encard := by
      rw [← Nat.encard_range]
      exact encard_mono fun j hj => hi.trans_le (r.2.1 (Nat.le_of_lt_succ hj))
    exact (by exact_mod_cast Nat.lt_succ_self i : (i : ℕ∞) < ((i + 1 : ℕ) : ℕ∞)).trans_le hc
  · intro hi
    by_contra hn
    apply hi.not_ge
    rw [← Nat.encard_range i]
    exact encard_mono fun j hj => lt_of_not_ge fun hij => hn (hj.trans_le (r.2.1 hij))

private abbrev PosRat := {a : ℚ // 0 < a}

private theorem measurable_decision {Ω : Type*} [MeasurableSpace Ω] {P : Ω → Prop}
    [DecidablePred P] (hP : MeasurableSet {w | P w}) : Measurable (fun w => decide (P w)) := by
  apply measurable_to_countable'
  intro b
  cases b
  · simpa only [preimage, mem_singleton_iff, decide_eq_false_iff_not, compl_ofPred] using hP.compl
  · simpa only [preimage, mem_singleton_iff, decide_eq_true_eq] using hP

private noncomputable def thresholds (p : ℝ) (x : EllDec p) (i : ℕ) (a : PosRat) : Bool :=
  decide (((a : ℚ) : ℝ) < x i)

private theorem measurableEmbedding_thresholds (p : ℝ) :
    MeasurableEmbedding (thresholds p) := by
  apply Measurable.measurableEmbedding
  · refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun a => ?_
    have he : Continuous (fun x : EllDec p => x i) :=
      (lp.lipschitzWith_one_eval _ i).continuous.comp continuous_subtype_val
    exact measurable_decision (measurableSet_lt measurable_const he.measurable)
  · intro x y he
    apply DFunLike.ext
    intro i
    by_contra hne
    rcases lt_or_gt_of_ne hne with hx | hy
    · obtain ⟨a, hxa, hay⟩ := exists_rat_btwn hx
      let b : PosRat := ⟨a, Rat.cast_pos.mp ((x.2.2 i).trans_lt hxa)⟩
      have hb := congrFun (congrFun he i) b
      simp only [thresholds, b, decide_eq_false hxa.not_gt,
        decide_eq_true hay, Bool.false_eq_true] at hb
    · obtain ⟨a, hya, hax⟩ := exists_rat_btwn hy
      let b : PosRat := ⟨a, Rat.cast_pos.mp ((y.2.2 i).trans_lt hya)⟩
      have hb := congrFun (congrFun he i) b
      simp only [thresholds, b, decide_eq_false hya.not_gt,
        decide_eq_true hax, Bool.true_eq_false] at hb

/-- At each time up to the cutoff the ranked observation admits a representative
measurable for the enriched filtration. It agrees wherever the power is finite. -/
theorem exists_measurable_rankedCell_eval {Ω : Type} {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (hθ : 1 < θ) (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞)
    {t T : ℝ≥0} (ht : t ≤ T) :
    ∃ G : Ω → EllDec (θ + 3 / 2),
      Measurable[enrichedFiltration (1 - θ) 1 ξ ζ
        (Real.toNNReal ((2 * cq c θ / aq q γ) * T)), inferInstance] G ∧
      ∀ w, popSum (1 - θ) 1 (ξ w) (ζ w) (θ + 3 / 2)
        (Real.toNNReal ((2 * cq c θ / aq q γ) * t)) < ⊤ →
        G w = rankedCellPath q c γ θ ξ ζ w t := by
  let p := θ + 3 / 2
  let α := 1 - θ
  let speed := 2 * cq c θ / aq q γ
  let s := Real.toNNReal (speed * t)
  let S := Real.toNNReal (speed * T)
  let _ : MeasurableSpace Ω := enrichedFiltration α 1 ξ ζ S
  let B (w : Ω) := pop α 1 (ξ w) (ζ w) s
  have hs : s ≤ S := Real.toNNReal_le_toNNReal
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) (population_speed_pos hq).le)
  have hB : Measurable B := by
    refine ((Measure.measurable_map _ measurable_fst).comp
      (comap_measurable (fun w => enrichedPop α 1 (ξ w) (ζ w) s))).mono ?_ le_rfl
    exact le_iSup₂_of_le s hs le_rfl
  let K (w : Ω) (i : ℕ) (a : PosRat) := decide ((i : ℝ≥0∞) < B w (Ioi ((a : ℚ) : ℝ)))
  have hK : Measurable K :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun a =>
      measurable_decision (measurableSet_lt measurable_const
        ((Measure.measurable_coe measurableSet_Ioi).comp hB))
  obtain ⟨g, hg, heg⟩ := (measurableEmbedding_thresholds p).exists_measurable_extend
    (g := id) measurable_id (fun _ => ⟨0⟩)
  refine ⟨g ∘ K, hg.comp hK, fun w hw => ?_⟩
  let x (i : Ulam) := cellAt α 1 (ξ w) (ζ w) i s
  have hp : 1 ≤ p := by dsimp [p]; linarith
  have hx (i : Ulam) : 0 ≤ x i := N26.cellAt_nonneg zero_le_one _ _ _ _
  have hsum : Summable fun i => x i ^ p := by
    let d (i : Ulam) : ℝ≥0 := ⟨x i ^ p, Real.rpow_nonneg (hx i) _⟩
    refine (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := d)).mp ?_
    refine ne_of_lt (lt_of_eq_of_lt ?_ hw)
    unfold popSum
    apply tsum_congr
    intro i
    rw [ENNReal.coe_nnreal_eq]
    change ENNReal.ofReal (x i ^ p) = if 0 < x i then _ else 0
    by_cases hi : 0 < x i
    · rw [ite_eq_left hi]
    · rw [ite_eq_right hi, le_antisymm (le_of_not_gt hi) (hx i),
        Real.zero_rpow (zero_lt_one.trans_le hp).ne', ENNReal.ofReal_zero]
  have he : K w = thresholds p (rankFamily p x) := by
    funext i a
    change decide ((i : ℝ≥0∞) < B w (Ioi _)) = decide (_ < rankFamily p x i)
    rw [show B w = N28.pointPopulation x from N28.pop_eq_pointPopulation α 1 _ _ s]
    exact Bool.decide_congr (threshold_rankFamily_iff hp hx hsum
      (by exact_mod_cast a.2) i).symm
  change g (K w) = rankFamily p x
  rw [he]
  exact congrFun heg _

/-- Recover a measurable version of the whole stopped path from the enriched history. -/
theorem exists_measurable_rankedCell_stop {Ω : Type} {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (hθ : 1 < θ) (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞)
    (T : ℝ≥0) :
    ∃ G : Ω → CadlagPath (EllDec (θ + 3 / 2)),
      Measurable[enrichedFiltration (1 - θ) 1 ξ ζ
        (Real.toNNReal ((2 * cq c θ / aq q γ) * T)), inferInstance] G ∧
      ∀ w, (∀ s, popSum (1 - θ) 1 (ξ w) (ζ w) (θ + 3 / 2) s < ⊤) →
        IsCadlag (rankedCellPath q c γ θ ξ ζ w) →
        G w = CadlagPath.ofFun (stop T (rankedCellPath q c γ θ ξ ζ w)) := by
  classical
  let _ : MeasurableSpace Ω := enrichedFiltration (1 - θ) 1 ξ ζ
    (Real.toNNReal ((2 * cq c θ / aq q γ) * T))
  choose X hm he using fun a : ℚ =>
    exists_measurable_rankedCell_eval hq hθ ξ ζ (min_le_right (Real.toNNReal a) T)
  obtain ⟨g, hg, hg'⟩ := (CadlagPath.measurableEmbedding_evalRat
    (E := EllDec (θ + 3 / 2))).exists_measurable_extend (g := id) measurable_id
      (fun _ => ⟨CadlagPath.ofFun (fun _ => 0)⟩)
  refine ⟨fun w => g (fun a => X a w), hg.comp (measurable_pi_iff.mpr hm), ?_⟩
  intro w hfin hw
  let f := stop T (rankedCellPath q c γ θ ξ ζ w)
  have hf : ⇑(CadlagPath.ofFun f) = f := CadlagPath.coe_ofFun (isCadlag_stop hw T)
  have hX : (fun a => X a w) = CadlagPath.evalRat (CadlagPath.ofFun f) := by
    funext a
    exact (he a w (hfin _)).trans (congrFun hf _).symm
  change g (fun a => X a w) = CadlagPath.ofFun f
  rw [hX]
  exact congrFun hg' _

/-- The discrete stopped law is the ordinary stopped law weighted by its height likelihood. -/
theorem map_stop_infiniteBoltzmann {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ) {U : Measure BMap}
    (hU : IsInfiniteBoltzmann q ℓ U) (T : ℝ≥0) {D : BMap → ℝ≥0}
    (hD : (fun m => (D m : ℝ≥0∞)) =ᵐ[boltzmannLaw q ℓ]
      heightLikelihood q γ ℓ ⌊(ℓ : ℝ) ^ (θ - 1) * T⌋₊) :
    let F (m : BMap) := CadlagPath.ofFun (stop T (rankedBallPath θ ℓ m))
    U.map F = ((boltzmannLaw q ℓ).withDensity (fun m => (D m : ℝ≥0∞))).map F := by
  intro F
  let r := ⌊(ℓ : ℝ) ^ (θ - 1) * T⌋₊
  let μ := boltzmannLaw q ℓ
  let W := μ.withDensity (fun m => (D m : ℝ≥0∞))
  let j (t : ℝ≥0) : Fin (r + 1) :=
    ⟨⌊(ℓ : ℝ) ^ (θ - 1) * (min t T : ℝ)⌋₊, Nat.lt_succ_of_le
      (Nat.floor_mono (mul_le_mul_of_nonneg_left
        (NNReal.coe_le_coe.mpr (min_le_right _ _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))⟩
  have hF : AEMeasurable F μ := (aePath_stop (aePath_rankedBall_ordinary q θ ℓ) T).aemeasurable_ofFun
  have hF' : AEMeasurable F U := (aePath_stop (aePath_rankedBall_infinite hq hℓ hU) T).aemeasurable_ofFun
  have hFW : AEMeasurable F W := hF.mono_ac (withDensity_absolutelyContinuous μ _)
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply_of_aemeasurable hF' hA, Measure.map_apply_of_aemeasurable hFW hA,
    withDensity_apply₀ _ (hF.nullMeasurable hA), lintegral_congr_ae (ae_restrict_of_ae hD)]
  exact infiniteBoltzmann_measure_rankedPrefix hq hℓ hU
    {v | CadlagPath.ofFun (fun t => v (j t)) ∈ A}

/-- The stopped tilted cell law is the ordinary stopped law weighted by its ranked power. -/
theorem map_stop_upperTilt {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving cL ξ ζ μ) {P : Measure (Ω × (ℕ → ℕ))}
    (hP : IsTiltedLaw (1 - θ) 1 ξ ζ μ (θ + 3 / 2) P)
    (hX : AEPath μ (rankedCellPath q c γ θ ξ ζ))
    (hX' : AEPath P (fun z => rankedCellPath q c γ θ ξ ζ z.1)) (T : ℝ≥0) :
    let F (w : Ω) := CadlagPath.ofFun (stop T (rankedCellPath q c γ θ ξ ζ w))
    let V (w : Ω) := rankedPower (θ + 3 / 2) (rankedCellPath q c γ θ ξ ζ w T)
    P.map (F ∘ Prod.fst) = (μ.withDensity (fun w => (V w : ℝ≥0∞))).map F := by
  intro F V
  let W := μ.withDensity (fun w => (V w : ℝ≥0∞))
  let s := Real.toNNReal ((2 * cq c θ / aq q γ) * T)
  have hθ' := hq.2.2.2.2.1
  have hhalf : 1 / 2 < θ := by linarith
  obtain ⟨c', hc', had, _⟩ := P52.exists_admissible_kappaTheta_cell ⟨hhalf, hθ'.le⟩
  have ha : cL.IsAdmissible (θ + 3 / 2) := (P66.kappaThetaCell_unique hhalf hL hc').symm ▸ had
  have hp : 1 ≤ θ + 3 / 2 := by linarith
  obtain ⟨G, hG, he⟩ := exists_measurable_rankedCell_stop hq hθ ξ ζ T
  have hm : Measurable G := hG.mono (N6.enrichedFiltration_le hξ _ _ _) le_rfl
  have hfin := T68.ae_kappaTheta_popSum_finite hθ hθ' hL hξ
  have hfin' := T68.ae_upperTilted_kappaTheta_popSum_finite hθ hθ' hL hξ hP
  have hW : W ≪ μ := withDensity_absolutelyContinuous _ _
  have heg : G =ᵐ[W] F := hW.ae_le (by
    filter_upwards [hfin, hX.2] with w hw hc
    exact he w hw hc)
  have heg' : G ∘ Prod.fst =ᵐ[P] F ∘ Prod.fst := by
    filter_upwards [hfin', hX'.2] with z hz hc
    exact he z.1 hz hc
  rw [← Measure.map_congr heg, ← Measure.map_congr heg']
  ext A hA
  rw [Measure.map_apply (hm.comp measurable_fst) hA, Measure.map_apply hm hA,
    withDensity_apply _ (hm hA)]
  have H := N28.tilted_measure_popEvent ha zero_lt_one (show 1 - θ ≤ 0 by linarith) hξ hP s (hG hA)
  rw [Real.one_rpow, ENNReal.ofReal_one, one_mul] at H
  refine H.trans (lintegral_congr_ae (ae_restrict_of_ae ?_))
  exact hfin.mono fun w hw => (rankedCellPower_eq_popSum q c γ θ hp w T hw).symm

end GrowthFragmentationMartingales.T68I
