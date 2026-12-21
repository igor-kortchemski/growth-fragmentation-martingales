/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.PopulationLimit
public import GrowthFragmentationMartingales.Proofs.T68R.CellMass
public import PlanarMapsGrowthFragmentations.Proofs.Corollary19BirthShift
public import GrowthFragmentationMartingales.Proofs.P22.CellAdapted
public import GrowthFragmentationMartingales.Proofs.T68.CanonicalCycleHeight

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

/-- Uniform approximation on compact time intervals preserves the càdlàg
property in a complete metric target. -/
theorem isCadlag_of_compact_approx {E : Type*} [MetricSpace E] [CompleteSpace E]
    {f : ℝ≥0 → E}
    (h : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε →
      ∃ g : ℝ≥0 → E, IsCadlag g ∧ ∀ t ≤ T, dist (f t) (g t) < ε) : IsCadlag f := by
  constructor
  · intro t
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨g, hg, he⟩ := h (t + 1) (ε / 3) (by positivity)
    have H := (Metric.tendsto_nhds.mp (hg.isRightContinuous t).tendsto) _ (show 0 < ε / 3 by positivity)
    filter_upwards [H, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_add_one t))] with s hs hst
    have H₁ := dist_triangle (f s) (g s) (f t)
    have H₂ := dist_triangle (g s) (g t) (f t)
    rw [dist_comm (g t) (f t)] at H₂
    linarith [he s hst, he t (le_self_add (a := t) (b := 1))]
  · intro t
    rcases (𝓝[<] t).eq_or_neBot with hb | hb
    · exact ⟨f t, hb ▸ tendsto_bot⟩
    · rw [← cauchy_map_iff_exists_tendsto, cauchy_map_iff]
      refine ⟨hb, tendsto_uniformity_iff_dist_tendsto_zero.mpr ?_⟩
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨g, hg, he⟩ := h t (ε / 3) (by positivity)
      obtain ⟨z, hz⟩ := hg.tendsto_nhdsLT t
      have hh := Metric.tendsto_nhds.mp hz _ (show 0 < ε / 6 by positivity)
      have ht : ∀ᶠ s in 𝓝[<] t, s ≤ t := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (mem_Iio.mp hs).le
      filter_upwards [tendsto_fst.eventually (ht.and hh), tendsto_snd.eventually (ht.and hh)]
        with s hs hs'
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
      have H₁ := dist_triangle (f s.1) (g s.1) (f s.2)
      have H₂ := dist_triangle (g s.1) (g s.2) (f s.2)
      have H₃ := dist_triangle (g s.1) z (g s.2)
      rw [dist_comm (g s.2) (f s.2)] at H₂
      rw [dist_comm z (g s.2)] at H₃
      linarith [he s.1 hs.1, he s.2 hs'.1, hs.2, hs'.2]

/-- Every finite restriction of a family of càdlàg size paths has a
càdlàg ranking. -/
theorem isCadlag_rankFamily_finset {J : Type*} {p : ℝ} (hp : 1 ≤ p)
    (F : Finset J) (x : J → ℝ≥0 → ℝ) (hx : ∀ j t, 0 ≤ x j t)
    (hc : ∀ j, IsCadlag (x j)) :
    IsCadlag (fun t => rankFamily p fun j : F => x j t) := by
  have H : IsCadlag (fun t (j : F) => x j t) := by
    constructor
    · intro t
      exact continuousWithinAt_pi.mpr fun j => (hc j).isRightContinuous t
    · intro t
      exact ⟨fun j => Function.leftLim (x j) t, tendsto_pi_nhds.mpr fun j =>
        (hc j).tendsto_nhdsLT_leftLim t⟩
  have h := H.continuous_comp (continuous_rankFamily_posPart (J := F) hp)
  have he : (fun t => rankFamily p fun j : F => max 0 (x j t)) =
      (fun t => rankFamily p fun j : F => x j t) := by
    funext t
    exact congrArg (rankFamily p) (funext fun j => max_eq_right (hx j t))
  exact he ▸ h

/-- A summable, time-independent bound on the coordinate powers gives
uniform approximation by finite restrictions. -/
theorem exists_rankFamily_finset_uniform_of_dominator {J : Type*} {p : ℝ} (hp : 1 ≤ p)
    (x : J → ℝ≥0 → ℝ) (hx : ∀ j t, 0 ≤ x j t)
    (d : J → ℝ≥0∞) (hd : (∑' j, d j) < ⊤)
    (hdom : ∀ j t, ENNReal.ofReal (x j t ^ p) ≤ d j) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset J, ∀ t, dist (rankFamily p (fun j : F => x j t))
      (rankFamily p (fun j => x j t)) < ε := by
  let a (t : ℝ≥0) (j : J) : NNReal := ⟨x j t ^ p, Real.rpow_nonneg (hx j t) _⟩
  have ha (t : ℝ≥0) (j : J) : (a t j : ℝ≥0∞) = ENNReal.ofReal (x j t ^ p) :=
    ENNReal.coe_nnreal_eq _
  have hs (t : ℝ≥0) : Summable (fun j => x j t ^ p) := by
    apply (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := a t)).mp
    exact ((ENNReal.tsum_le_tsum fun j => (ha t j).le.trans (hdom j t)).trans_lt hd).ne
  let e := ENNReal.ofReal (ε ^ p)
  have he : 0 < e := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hε p)
  obtain ⟨F, hF⟩ := ((ENNReal.tendsto_tsum_compl_atTop_zero hd.ne).eventually
    (Iio_mem_nhds he)).exists
  refine ⟨F, fun t => ?_⟩
  have H := T68.dist_rankFamily_restrict_rpow_le hp F (fun j => x j t) (fun j => hx j t) (hs t)
  have htail : (∑' j, x j t ^ p) - ∑ j ∈ F, x j t ^ p =
      ∑' j : {j // j ∉ F}, x j.val t ^ p := by
    rw [← (hs t).sum_add_tsum_subtype_compl F, add_sub_cancel_left]
  rw [htail] at H
  apply (Real.rpow_lt_rpow_iff dist_nonneg hε.le (zero_lt_one.trans_le hp)).mp
  refine H.trans_lt ?_
  have hB : (∑' j : {j // j ∉ F}, (a t j.val : ℝ≥0∞)) < e :=
    (ENNReal.tsum_le_tsum fun j => (ha t j.val).le.trans (hdom j.val t)).trans_lt hF
  have hS : Summable (fun j : {j // j ∉ F} => a t j.val) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp (hB.trans_le le_top).ne
  rw [← ENNReal.coe_tsum hS] at hB
  have hReal := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hB
  rw [ENNReal.coe_toReal, ENNReal.toReal_ofReal (Real.rpow_nonneg hε.le p)] at hReal
  have hh : (((∑' j : {j // j ∉ F}, a t j.val) : NNReal) : ℝ) = ∑' j : {j // j ∉ F}, x j.val t ^ p :=
    NNReal.coe_tsum
  rwa [hh] at hReal

/-- Finite-label path approximation gives the ranked càdlàg property. -/
theorem isCadlag_rankFamily_of_dominator {J : Type*} {p : ℝ} (hp : 1 ≤ p)
    (x : J → ℝ≥0 → ℝ) (hx : ∀ j t, 0 ≤ x j t) (hc : ∀ j, IsCadlag (x j))
    (d : J → ℝ≥0∞) (hd : (∑' j, d j) < ⊤)
    (hdom : ∀ j t, ENNReal.ofReal (x j t ^ p) ≤ d j) :
    IsCadlag (fun t => rankFamily p fun j => x j t) := by
  apply isCadlag_of_compact_approx
  intro T ε hε
  obtain ⟨F, hF⟩ := exists_rankFamily_finset_uniform_of_dominator hp x hx d hd hdom hε
  exact ⟨fun t => rankFamily p fun j : F => x j t, isCadlag_rankFamily_finset hp F x hx hc,
    fun t _ => by rw [dist_comm]; exact hF t⟩


theorem isCadlag_mul_time {E : Type*} [TopologicalSpace E]
    {f : ℝ≥0 → E} (hf : IsCadlag f) (a : ℝ≥0) : IsCadlag fun t => f (a * t) := by
  rcases eq_or_lt_of_le (show 0 ≤ a from zero_le) with ha | ha
  · rw [← ha]
    simpa only [zero_mul] using (IsCadlag.const (c := f 0))
  · have H : Continuous (fun t : ℝ≥0 => a * t) := continuous_const.mul continuous_id
    constructor
    · intro t
      exact (hf.isRightContinuous (a * t)).comp H.continuousWithinAt
        (fun _ hs => mul_lt_mul_of_pos_left hs ha)
    · intro t
      obtain ⟨z, hz⟩ := hf.tendsto_nhdsLT (a * t)
      refine ⟨z, hz.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)⟩
      · exact H.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact mul_lt_mul_of_pos_left hs ha

/-- All starting sizes use the same normalized Lamperti path. -/
theorem isCadlag_cellProcess_of_unit {α x : ℝ} {y : Path} {ζ : ℝ≥0∞}
    (hy : IsCadlag y) (h : IsCadlag (cellProcess α 1 y ζ)) (hx : 0 ≤ x) :
    IsCadlag (cellProcess α x y ζ) := by
  rcases hx.eq_or_lt with hzero | hx
  · rw [← hzero]
    have he (t : ℝ≥0) : cellProcess α 0 y ζ t = 0 := by simp [cellProcess]
    rw [funext he]
    exact IsCadlag.const
  · let a := N5.clockScale α x
    have H (t : ℝ≥0) : cellProcess α x y ζ t = x * cellProcess α 1 y ζ (a * t) := by
      rw [N5.cellProcess_eq_inverse hy hx, N5.cellProcess_eq_inverse hy zero_lt_one]
      have hscale : N5.clockScale α 1 = 1 := by simp [N5.clockScale]
      rw [hscale, one_mul]
      dsimp only [a]
      split <;> simp
    rw [show cellProcess α x y ζ = fun t => x * cellProcess α 1 y ζ (a * t) from funext H]
    exact (isCadlag_mul_time h a).continuous_comp (continuous_const.mul continuous_id)

/-- A finite birth shifts the càdlàg age path. An infinite birth gives
the constant zero path. -/
theorem isCadlag_cellAt_of_unit {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    (hx : 0 ≤ x) (hy : ∀ u, IsCadlag (y u))
    (hunit : ∀ u, IsCadlag (cellProcess α 1 (y u) (ζ u))) (u : Ulam) :
    IsCadlag (cellAt α x y ζ u) := by
  let b := birthTime α x y ζ u
  by_cases hb : b = ⊤
  · have he (t : ℝ≥0) : cellAt α x y ζ u t = 0 := by
      unfold cellAt
      rw [show birthTime α x y ζ u = ⊤ from hb, ite_eq_right ENNReal.coe_lt_top.not_ge]
    rw [funext he]
    exact IsCadlag.const
  · have he : cellAt α x y ζ u = Corollary19Node.fromBirth b.toNNReal (cell α x y ζ u) := by
      funext t
      have ht : b ≤ (t : ℝ≥0∞) ↔ b.toNNReal ≤ t := by
        rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hb]
      unfold cellAt Corollary19Node.fromBirth
      exact if_congr ht rfl rfl
    rw [he]
    apply Corollary19Node.isCadlag_fromBirth
    cases u with
    | nil => exact isCadlag_cellProcess_of_unit (hy _) (hunit _) hx
    | cons j u =>
      apply isCadlag_cellProcess_of_unit (hy _) (hunit _)
      unfold negJumpSize negJump
      split_ifs with h h'
      · exact sub_nonneg.mpr h'.2.le
      · exact le_rfl
      · exact le_rfl


theorem population_speed_pos {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) :
    0 < 2 * cq c θ / aq q γ := by
  have ha : 0 < aq q γ := by unfold aq; positivity
  exact div_pos (mul_pos (by norm_num) (P66.cq_pos hq)) ha

/-- Reindexing the independent drivers moves any specified label to
the root. The ordinary clause of the reciprocal clock then gives the
càdlàg unit path for this driver. -/
theorem ae_unit_cellProcess_isCadlag_of_proposition6_6
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving cL ξ ζ μ) :
    ∀ᵐ w ∂μ, ∀ u, IsCadlag (cellProcess (1 - θ) 1 (ξ w u) (ζ w u)) := by
  classical
  rw [ae_all_iff]
  intro u
  let e : Ulam ≃ Ulam := Equiv.swap [] u
  have he : e [] = u := Equiv.swap_apply_left _ _
  have hξ' : IsCellDriving cL (fun w v => ξ w (e v)) (fun w v => ζ w (e v)) μ :=
    ⟨fun v => hξ.isDriver (e v), hξ.indep.precomp e.injective⟩
  let a := Real.toNNReal (2 * cq c θ / aq q γ)
  have ha : 0 < a := Real.toNNReal_pos.mpr (population_speed_pos hq)
  have hc := (T68.tendstoInLaw_ordinary_rootCellAt_of_proposition6_6 h66 hq hθ hL hξ').aePath_limit.2
  filter_upwards [hc] with w hw
  have H : IsCadlag (fun t => cellProcess (1 - θ) 1 (ξ w u) (ζ w u) (a * t)) := by
    simpa only [Real.toNNReal_mul (population_speed_pos hq).le, Real.toNNReal_coe, a, cellAt,
      birthTime, zero_le, ite_true, ENNReal.toNNReal_zero, tsub_zero, cell, he] using hw
  simpa only [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] using isCadlag_mul_time H a⁻¹

/-- Under the ordinary law the full ranked path is càdlàg and has
measurable evaluations. -/
theorem aePath_ordinary_rankedCell_of_proposition6_6
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving cL ξ ζ μ) :
    AEPath μ (rankedCellPath q c γ θ ξ ζ) := by
  have hθ' := hq.2.2.2.2.1
  have hhalf : 1 / 2 < θ := by linarith
  obtain ⟨c', hc', had, _⟩ := P52.exists_admissible_kappaTheta_cell ⟨hhalf, hθ'.le⟩
  have ha : cL.IsAdmissible (θ + 3 / 2) := (P66.kappaThetaCell_unique hhalf hL hc').symm ▸ had
  have hp : 1 ≤ θ + 3 / 2 := by linarith
  refine ⟨fun t => aemeasurable_rankedCellPath hξ measurable_id q c γ θ hp
    (T68.ae_kappaTheta_popSum_finite hθ hθ' hL hξ) t, ?_⟩
  filter_upwards [ae_unit_cellProcess_isCadlag_of_proposition6_6 h66 hq hθ hL hξ,
    ae_summable_cellAt_power_dominator hξ (α := 1 - θ) ha zero_le_one]
    with w hw ⟨d, hd, hdom⟩
  let x (u : Ulam) := cellAt (1 - θ) 1 (ξ w) (ζ w) u
  have H := isCadlag_rankFamily_of_dominator hp x (fun u t => N26.cellAt_nonneg zero_le_one _ _ u t)
    (isCadlag_cellAt_of_unit zero_le_one (fun u => (hξ.isDriver u).cadlag w) hw) d hd hdom
  have he : rankedCellPath q c γ θ ξ ζ w =
      (fun t => rankFamily (θ + 3 / 2) fun u => x u ((2 * cq c θ / aq q γ).toNNReal * t)) := by
    funext t
    unfold rankedCellPath
    rw [Real.toNNReal_mul (population_speed_pos hq).le, Real.toNNReal_coe]
  rw [he]
  exact isCadlag_mul_time H _

/-- The area tilt preserves the full ranked path property. -/
theorem aePath_areaTilted_rankedCell_of_proposition6_6
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving cL ξ ζ μ) {Ar : Ω → Measure (ℕ → ℕ)}
    {P : Measure (Ω × (ℕ → ℕ))}
    (hP : IsAreaTiltedLaw 1 μ (θ + 1 / 2) Ar P) :
    AEPath P (fun w => rankedCellPath q c γ θ ξ ζ w.1) :=
  ⟨fun t => aemeasurable_rankedCellPath hξ measurable_fst q c γ θ (by linarith)
    (T68.ae_areaTilted_kappaTheta_popSum_finite hθ hq.2.2.2.2.1 hL hξ hP) t,
    T68.ae_areaTilted_of_ae hP (aePath_ordinary_rankedCell_of_proposition6_6 h66 hq hθ hL hξ).2⟩

end GrowthFragmentationMartingales.T68R
