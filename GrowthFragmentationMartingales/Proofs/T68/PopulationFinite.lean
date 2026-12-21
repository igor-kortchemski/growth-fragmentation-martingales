/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.CellIdentification
public import GrowthFragmentationMartingales.Proofs.Area.RealTime
public import GrowthFragmentationMartingales.Proofs.P52.Roots
public import GrowthFragmentationMartingales.Proofs.S42.SurvivalTilt

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.T68

/-- A common bound at the nonnegative rational observations bounds all
population weights, by right continuity of each finite sum. -/
theorem popSum_le_of_rational_before {α q : ℝ} (hq : 0 < q)
    {ξ : Ulam → Path} {ζ : Ulam → ℝ≥0∞} (hy : ∀ u, IsCadlag (ξ u))
    {C : ℝ≥0∞} {T : ℝ≥0}
    (hb : ∀ r : ℚ, (r : ℝ).toNNReal ≤ T → popSum α 1 ξ ζ q (r : ℝ).toNNReal ≤ C)
    {t : ℝ≥0} (ht : t < T) : popSum α 1 ξ ζ q t ≤ C := by
  classical
  let f (s : ℝ≥0) (u : Ulam) := ENNReal.ofReal (cellAt α 1 ξ ζ u s ^ q)
  have he (s : ℝ≥0) : popSum α 1 ξ ζ q s = ∑' u, f s u := by
    unfold popSum
    apply tsum_congr
    intro u
    by_cases h : 0 < cellAt α 1 ξ ζ u s
    · simp [f, h]
    · have h0 := le_antisymm (le_of_not_gt h) (N26.cellAt_nonneg zero_le_one ξ ζ u s)
      simp [f, h0, Real.zero_rpow hq.ne']
  rw [he, ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro I
  by_contra! hI
  have hc : Tendsto (fun s => ∑ u ∈ I, f s u) (𝓝[>] t) (𝓝 (∑ u ∈ I, f t u)) := by
    apply tendsto_finsetSum
    intro u _
    have h := N26.tendsto_cellAt_nhdsGT (α := α) (x := 1) (l := ζ) hy u t
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((Real.continuous_rpow_const hq.le).continuousAt.tendsto.comp h)
  obtain ⟨b, htb, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hc (Ioi_mem_nhds hI))
  obtain ⟨r, _, htr, hrb⟩ := (NNReal.lt_iff_exists_rat_btwn t (min b T)).mp (lt_min htb ht)
  have hmem : (r : ℝ).toNNReal ∈ Ioo t b := ⟨htr, hrb.trans_le (min_le_left _ _)⟩
  have H := hs hmem
  exact (not_lt_of_ge ((ENNReal.sum_le_tsum I).trans
    ((he _).symm ▸ hb r (hrb.le.trans (min_le_right _ _))))) H

/-- A common bound at rational observations extends to all heights. -/
theorem popSum_le_of_rational {α q : ℝ} (hq : 0 < q)
    {ξ : Ulam → Path} {ζ : Ulam → ℝ≥0∞} (hy : ∀ u, IsCadlag (ξ u))
    {C : ℝ≥0∞} (hb : ∀ r : ℚ, popSum α 1 ξ ζ q (r : ℝ).toNNReal ≤ C)
    (t : ℝ≥0) : popSum α 1 ξ ζ q t ≤ C :=
  popSum_le_of_rational_before hq hy (fun r _ => hb r) (show t < t+1 by simp)


/-- The upper-root population power is finite simultaneously at all
heights under the ordinary cell law. -/
theorem ae_kappaTheta_popSum_finite {θ : ℝ} (hθ : 1 < θ) (hθ' : θ < 3/2)
    {cL : Characteristics} (hc : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} (h : IsCellDriving cL ξ ζ μ) :
    ∀ᵐ w ∂μ, ∀ t, popSum (1-θ) 1 (ξ w) (ζ w) (θ+3/2) t < ⊤ := by
  have hθ0 : 1/2 < θ := by linarith
  obtain ⟨c', hc', had, _⟩ := P52.exists_admissible_kappaTheta_cell ⟨hθ0, hθ'.le⟩
  have hsame := P66.kappaThetaCell_unique hθ0 hc hc'
  have ha : cL.IsAdmissible (θ+3/2) := hsame.symm ▸ had
  have hroot : cL.IsRoot (θ+3/2) := ⟨ha.2.1.le, ha.2.2.2.1⟩
  filter_upwards [N26.ae_popSum_bounded_observations h (α := 1-θ) ha hroot zero_lt_one
    (fun i => (N26.ratEnum i : ℝ).toNNReal)] with w hw
  obtain ⟨k, hk⟩ := hw
  intro t
  have hfinite : (2 : ℝ≥0∞)^k < ⊤ := ENNReal.pow_lt_top (by norm_num)
  refine (popSum_le_of_rational (by linarith : 0 < θ+3/2)
    (fun u => (h.isDriver u).cadlag w) ?_ t).trans_lt hfinite
  intro r
  obtain ⟨i, rfl⟩ := N26.ratEnum_surjective r
  exact (hk i).le

/-- The marginal of an area-tilted law preserves all almost-sure properties
of the cell environment. -/
theorem ae_areaTilted_of_ae {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {r : ℝ}
    {Ar : Ω → Measure (ℕ → ℕ)} {P : Measure (Ω × (ℕ → ℕ))}
    (hP : IsAreaTiltedLaw 1 μ r Ar P) {S : Ω → Prop} (hS : ∀ᵐ w ∂μ, S w) :
    ∀ᵐ w ∂P, S w.1 := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hS)
  apply ae_iff.mpr
  have hprod : P (N ×ˢ (univ : Set (ℕ → ℕ))) = 0 := by
    rw [hP N hNm univ MeasurableSet.univ, Measure.restrict_eq_zero.mpr hN0, lintegral_zero_measure, mul_zero]
  have hsub : {p : Ω × (ℕ → ℕ) | ¬ S p.1} ⊆ N ×ˢ (univ : Set (ℕ → ℕ)) :=
    fun p hp => ⟨hN hp, mem_univ _⟩
  exact measure_mono_null hsub hprod

/-- The area tilt preserves simultaneous finiteness of the upper-root
population power. -/
theorem ae_areaTilted_kappaTheta_popSum_finite {θ : ℝ} (hθ : 1 < θ) (hθ' : θ < 3/2)
    {cL : Characteristics} (hc : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} (h : IsCellDriving cL ξ ζ μ)
    {Ar : Ω → Measure (ℕ → ℕ)} {P : Measure (Ω × (ℕ → ℕ))}
    (hP : IsAreaTiltedLaw 1 μ (θ+1/2) Ar P) :
    ∀ᵐ w ∂P, ∀ t, popSum (1-θ) 1 (ξ w.1) (ζ w.1) (θ+3/2) t < ⊤ :=
  ae_areaTilted_of_ae hP (ae_kappaTheta_popSum_finite hθ hθ' hc h)

/-- The upper spinal tilt preserves simultaneous finiteness of the
upper-root population power. The test on the rational observations in
each compact interval belongs to its enriched population filtration. -/
theorem ae_upperTilted_kappaTheta_popSum_finite {θ : ℝ} (hθ : 1 < θ) (hθ' : θ < 3/2)
    {cL : Characteristics} (hc : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} (h : IsCellDriving cL ξ ζ μ)
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsTiltedLaw (1-θ) 1 ξ ζ μ (θ+3/2) P) :
    ∀ᵐ w ∂P, ∀ t, popSum (1-θ) 1 (ξ w.1) (ζ w.1) (θ+3/2) t < ⊤ := by
  let α : ℝ := 1-θ
  let q : ℝ := θ+3/2
  have hθ0 : 1/2 < θ := by linarith
  obtain ⟨c', hc', had, _⟩ := P52.exists_admissible_kappaTheta_cell ⟨hθ0, hθ'.le⟩
  have ha : cL.IsAdmissible q := (P66.kappaThetaCell_unique hθ0 hc hc').symm ▸ had
  have hroot : cL.IsRoot q := ⟨ha.2.1.le, ha.2.2.2.1⟩
  let X (s : ℝ≥0) (w : Ω) := popSum α 1 (ξ w) (ζ w) q s
  let R (N : ℕ) := {r : ℚ // (r : ℝ).toNNReal ≤ (N : ℝ≥0)}
  let Bad (N : ℕ) : Set Ω := {w | ∀ k : ℕ, ∃ r : R N,
    (2 : ℝ≥0∞)^k ≤ X (r.val : ℝ).toNNReal w}
  have hm (N : ℕ) : MeasurableSet[enrichedFiltration α 1 ξ ζ (N : ℝ≥0)] (Bad N) := by
    have H (r : R N) :
        Measurable[enrichedFiltration α 1 ξ ζ (N : ℝ≥0), inferInstance] (X (r.val : ℝ).toNNReal) :=
      (N26.measurable_popSum_popFiltration (ξ := ξ) (ζ := ζ) α 1 q _).mono
        (N26.popFiltration_le_enrichedAt r.property) le_rfl
    rw [show Bad N = ⋂ k : ℕ, ⋃ r : R N, {w | (2 : ℝ≥0∞)^k ≤ X (r.val : ℝ).toNNReal w} by
      ext w
      simp [Bad]]
    exact MeasurableSet.iInter (fun k => MeasurableSet.iUnion (fun r =>
      measurableSet_le measurable_const (H r)))
  have hb (N : ℕ) : μ (Bad N) = 0 := by
    have H : ∀ᵐ w ∂μ, w ∉ Bad N := by
      filter_upwards [N26.ae_popSum_bounded_observations h (α := α) ha hroot zero_lt_one
        (fun i => (N26.ratEnum i : ℝ).toNNReal)] with w hw
      rintro hbad
      obtain ⟨k,hk⟩ := hw
      obtain ⟨r,hr⟩ := hbad k
      obtain ⟨i,hi⟩ := N26.ratEnum_surjective r.val
      exact (not_le_of_gt (hk i)) (by simpa only [X, hi] using hr)
    simpa using ae_iff.mp H
  have hnull (N : ℕ) : P (Prod.fst ⁻¹' Bad N) = 0 := by
    have H := N28.tilted_measure_popEvent ha zero_lt_one (show α ≤ 0 by dsimp [α]; linarith)
      h hP (N : ℝ≥0) (hm N)
    rw [Measure.restrict_eq_zero.mpr (hb N), lintegral_zero_measure] at H
    simpa using H
  have hN (N : ℕ) : ∀ᵐ w ∂P, w.1 ∉ Bad N := ae_iff.mpr (by
    simp only [not_not]
    exact hnull N)
  filter_upwards [ae_all_iff.mpr hN] with w hw
  intro t
  obtain ⟨N,hN⟩ := exists_nat_gt t
  have hb' : ∃ k : ℕ, ∀ r : R N, X (r.val : ℝ).toNNReal w.1 < (2 : ℝ≥0∞)^k := by
    simpa only [Bad, Set.mem_ofPred, not_forall, not_exists, not_le] using hw N
  obtain ⟨k,hk⟩ := hb'
  exact (popSum_le_of_rational_before (by dsimp [q]; linarith : 0 < q)
    (fun u => (h.isDriver u).cadlag w.1) (fun r hr => (hk ⟨r,hr⟩).le) hN).trans_lt
    (ENNReal.pow_lt_top (by norm_num))

/-- The simultaneous population summability clauses of Theorem 6.8
(`thm:GF`) under the three limiting laws. -/
theorem ae_kappaTheta_popSum_finite_three_laws {θ : ℝ} (hθ : 1 < θ) (hθ' : θ < 3/2)
    {cL : Characteristics} (hc : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving cL ξ ζ μ) :
    let S (w : Ω) := ∀ t, popSum (1-θ) 1 (ξ w) (ζ w) (θ+3/2) t < ⊤
    (∀ᵐ w ∂μ, S w) ∧
    (∀ P : Measure (Ω × (ℕ → ℕ)), IsTiltedLaw (1-θ) 1 ξ ζ μ (θ+3/2) P →
      ∀ᵐ w ∂P, S w.1) ∧
    ∀ (Ar : Ω → Measure (ℕ → ℕ)) (P : Measure (Ω × (ℕ → ℕ))),
      IsAreaTiltedLaw 1 μ (θ+1/2) Ar P → ∀ᵐ w ∂P, S w.1 :=
  ⟨ae_kappaTheta_popSum_finite hθ hθ' hc h,
    fun _ hP => ae_upperTilted_kappaTheta_popSum_finite hθ hθ' hc h hP,
    fun _ _ hP => ae_areaTilted_kappaTheta_popSum_finite hθ hθ' hc h hP⟩

end GrowthFragmentationMartingales.T68
