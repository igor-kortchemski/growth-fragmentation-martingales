/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Area.AreaConditioning
public import GrowthFragmentationMartingales.Proofs.Area.PopulationBound
public import GrowthFragmentationMartingales.Proofs.Corollary3_5

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N26

open N6 N20 N22

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

private theorem lintegral_liveCutMass_zero_eq (h : IsCellDriving c ξ ζ μ) {α q x : ℝ}
    (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) (hx : 0 < x) :
    (∫⁻ w, liveCutMass α x q (ξ w) (ζ w) 0 1 ∂μ) = ENNReal.ofReal (x ^ q) := by
  have he := setLIntegral_unborn_eq_live h (α := α) hq hneg hx 0 1 (s := univ) MeasurableSet.univ
  simp only [Measure.restrict_univ] at he
  unfold liveCutMass
  rw [← he, ← N19.lintegral_genSum h hq hneg hx α 1]
  apply lintegral_congr
  intro w
  apply tsum_congr
  rintro ⟨_ | ⟨j, u⟩, hu⟩
  · simp at hu
  have hb : (0 : ℝ≥0∞) < birthTime α x (ξ w) (ζ w) (j :: u) := by
    have hp : (0 : ℝ≥0∞) < negJumpTime (cell α x (ξ w) (ζ w) u) j := by
      by_cases hh : negJumpTime (cell α x (ξ w) (ζ w) u) j = ⊤
      · rw [hh]; exact ENNReal.zero_lt_top
      · obtain ⟨a, ha⟩ := negJumpTime_ne_top_iff.mp hh
        have hs : 0 < a := by
          by_contra! h₁
          have hj := ha.1
          rw [le_antisymm h₁ zero_le, negJump_zero] at hj
          exact lt_irrefl _ hj
        rw [negJumpTime_of_rank ha]
        exact ENNReal.coe_pos.mpr hs
    exact hp.trans_le (show negJumpTime (cell α x (ξ w) (ζ w) u) j ≤
      birthTime α x (ξ w) (ζ w) (j :: u) from le_add_self)
  change (if (0 : ℝ≥0∞) < birthTime α x (ξ w) (ζ w) (j :: u) then
    birthWeight q (cell α x (ξ w) (ζ w) (j :: u) 0) else 0) = _
  rw [ite_eq_left hb]
  rfl

/-- The lower-root population has the initial mean in the nonexplosive sign regime. -/
theorem lintegral_popSum_lower_eq (h : IsCellDriving c ξ ζ μ) {α m p x : ℝ}
    (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hx : 0 < x) (hα : 0 ≤ α) (t : ℝ≥0) :
    (∫⁻ w, popSum α x (ξ w) (ζ w) m t ∂μ) = ENNReal.ofReal (x ^ m) := by
  have := (h.isDriver []).isProbabilityMeasure
  have hroot : c.IsRoot m := ⟨hm.1.le, hm.2.2.1⟩
  let P (t : ℝ≥0) (w : Ω) := popSum α x (ξ w) (ζ w) m t
  have hfin (s : ℝ≥0) : (∫⁻ w, P s w ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_popSum_le h hroot ha.1 hx s)
  have heq : (∫⁻ w, P 0 w ∂μ) = ENNReal.ofReal (x ^ m) := by
    refine le_antisymm (lintegral_popSum_le h hroot ha.1 hx 0) ?_
    rw [← lintegral_liveCutMass_zero_eq h (α := α) hroot ha.1 hx]
    exact lintegral_mono fun w => liveCutMass_le_popSum α x m (ξ w) (ζ w) 0 1
  have hc := ((corollary3_5_martingale_clauses c p α x ha hx Ω μ ξ ζ h).2 m hm).1 hα 0 t zero_le
  have hreal : (∫ w, (P t w).toReal ∂μ) = ∫ w, (P 0 w).toReal ∂μ := by
    have hF := (popFiltration_le_enrichedAt (α := α) (x := x) (ξ := ξ) (ζ := ζ)
      (s := 0) (t := 0) le_rfl).trans (enrichedFiltration_le h α x 0)
    exact (integral_condExp hF).symm.trans (integral_congr_ae hc.2)
  have hmeas (s : ℝ≥0) : Measurable (P s) := measurable_popSum h α x m s
  rw [integral_toReal (hmeas t).aemeasurable (ae_lt_top (hmeas t) (hfin t)),
    integral_toReal (hmeas 0).aemeasurable (ae_lt_top (hmeas 0) (hfin 0)), heq] at hreal
  exact (ENNReal.toReal_eq_toReal_iff' (hfin t) ENNReal.ofReal_ne_top).mp hreal

/-- The area of leaves born by the cut, represented by a measurable liminf of finite-depth masses. -/
@[expose] noncomputable def bornArea (α x q : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) (t : ℝ≥0) :
    ℝ≥0∞ := liminf (bornAreaAtDepth α x q y l t) atTop

theorem measurable_bornArea (h : IsCellDriving c ξ ζ μ) (α x q : ℝ) (t : ℝ≥0) :
    Measurable (fun w => bornArea α x q (ξ w) (ζ w) t) :=
  Measurable.liminf (measurable_bornAreaAtDepth h α x q t)

theorem ae_bornArea_eq_measure (h : IsCellDriving c ξ ζ μ) {α x q : ℝ}
    (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) (hx : 0 < x)
    {A : Ω → Measure (ℕ → ℕ)} (hA : ∀ᵐ w ∂μ, IsAreaMeasure α x (ξ w) (ζ w) q (A w)) :
    ∀ᵐ w ∂μ, ∀ t : ℝ≥0, bornArea α x q (ξ w) (ζ w) t =
      A w {ℓ | leafBirthTime α x (ξ w) (ζ w) ℓ ≤ t} := by
  filter_upwards [hA, ae_descendantMass_spec h hq hneg hx α] with w hw hf
  have he := (isAreaMeasure_iff_subtree α x q (ξ w) (ζ w) (A w)).mp hw []
  have he' : leafCylinder [] = univ := by ext ℓ; simp [leafCylinder, leafAncestor]
  have htot : A w univ = descendantMass α x q (ξ w) (ζ w) [] :=
    he' ▸ tendsto_nhds_unique he (hf []).1
  have : IsFiniteMeasure (A w) := ⟨htot ▸ (hf []).2.1.lt_top⟩
  intro t
  unfold bornArea
  have hh : bornAreaAtDepth α x q (ξ w) (ζ w) t =
      fun n => (A w) (bornCylinderEvent α x (ξ w) (ζ w) t n) :=
    funext fun n => bornAreaAtDepth_eq_measure hw t n
  rw [hh]
  exact (tendsto_measure_bornCylinderEvent (A w) α x (ξ w) (ζ w) t).liminf_eq

private theorem lintegral_bornBirthMass_add_liveCutMass (h : IsCellDriving c ξ ζ μ)
    {α x q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) (hx : 0 < x) (t : ℝ≥0) (n : ℕ) :
    (∫⁻ w, bornBirthMass α x q (ξ w) (ζ w) t n ∂μ) +
      (∫⁻ w, liveCutMass α x q (ξ w) (ζ w) t n ∂μ) = ENNReal.ofReal (x ^ q) := by
  classical
  have he := setLIntegral_unborn_eq_live h (α := α) hq hneg hx t n (s := univ) MeasurableSet.univ
  simp only [Measure.restrict_univ] at he
  change (∫⁻ w, unbornBirthMass α x q (ξ w) (ζ w) t n ∂μ) =
    (∫⁻ w, liveCutMass α x q (ξ w) (ζ w) t n ∂μ) at he
  rw [← he, ← lintegral_add_left (measurable_bornBirthMass h α x q t n),
    ← N19.lintegral_genSum h hq hneg hx α n]
  apply lintegral_congr
  intro w
  unfold bornBirthMass unbornBirthMass genSum
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro u
  by_cases hu : birthTime α x (ξ w) (ζ w) u ≤ t
  · simp [hu, not_lt_of_ge hu, birthWeight]
  · simp [hu, lt_of_not_ge hu, birthWeight]

/-- At nonnegative index the lower-root area assigns no mass to leaves born by a fixed time. -/
theorem ae_bornArea_eq_zero_of_nonneg (h : IsCellDriving c ξ ζ μ) {α x m p : ℝ}
    (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hx : 0 < x) (hα : 0 ≤ α)
    {A : Ω → Measure (ℕ → ℕ)} (hA : ∀ᵐ w ∂μ, IsAreaMeasure α x (ξ w) (ζ w) m (A w))
    (t : ℝ≥0) : ∀ᵐ w ∂μ, bornArea α x m (ξ w) (ζ w) t = 0 := by
  have hq : c.IsRoot m := ⟨hm.1.le, hm.2.2.1⟩
  let U (w : Ω) := bornArea α x m (ξ w) (ζ w) t
  let L (n : ℕ) (w : Ω) := liveCutMass α x m (ξ w) (ζ w) t n
  have hL (n : ℕ) : Measurable (L n) := (measurable_liveCutMass _ _).mono (enrichedFiltration_le h α x t) le_rfl
  have hmono : Monotone L := by
    intro n n' hnn' w
    apply ENNReal.tsum_le_tsum
    intro u
    by_cases hu : u.length < n
    · simp [hu, hu.trans_le hnn']
    · simp [hu]
  have hlim (w : Ω) : popSum α x (ξ w) (ζ w) m t = ⨆ n, L n w :=
    tendsto_nhds_unique (tendsto_liveCutMass α x m (ξ w) (ζ w) t)
      (tendsto_atTop_iSup fun _ _ hab => hmono hab w)
  have hUL (n : ℕ) : (∫⁻ w, U w ∂μ) + ∫⁻ w, L n w ∂μ ≤ ENNReal.ofReal (x ^ m) := by
    refine (add_le_add ?_ le_rfl).trans_eq (lintegral_bornBirthMass_add_liveCutMass h hq ha.1 hx t n)
    rw [← Measure.restrict_univ (μ := μ), ← setLIntegral_bornAreaAtDepth_eq_birthMass h ha hm hx t n
      (s := univ) MeasurableSet.univ, Measure.restrict_univ]
    apply lintegral_mono_ae
    filter_upwards [hA, ae_bornArea_eq_measure h hq ha.1 hx hA] with w hw hw'
    rw [show U w = _ from hw' t, bornAreaAtDepth_eq_measure hw]
    exact measure_mono fun l hl => (le_iSup (fun k => birthTime α x (ξ w) (ζ w) (leafAncestor l k)) n).trans hl
  have hmean : (⨆ n, ∫⁻ w, L n w ∂μ) = ENNReal.ofReal (x ^ m) := by
    rw [← lintegral_iSup hL hmono]
    exact (lintegral_congr fun w => (hlim w).symm).trans
      (lintegral_popSum_lower_eq h ha hm hx hα t)
  have hsup : (∫⁻ w, U w ∂μ) + ENNReal.ofReal (x ^ m) ≤ 0 + ENNReal.ofReal (x ^ m) := by
    nth_rw 1 [← hmean]
    rw [ENNReal.add_iSup, zero_add]
    exact iSup_le hUL
  have hzero : (∫⁻ w, U w ∂μ) = 0 :=
    nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hsup)
  exact (lintegral_eq_zero_iff (measurable_bornArea h α x m t)).mp hzero

/-- The area measure gives zero weight to finite-time leaves when the self-similarity index is
 nonnegative. -/
theorem ae_areaMeasure_finiteTime_eq_zero (h : IsCellDriving c ξ ζ μ) {α x m p : ℝ}
    (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hx : 0 < x) (hα : 0 ≤ α)
    {A : Ω → Measure (ℕ → ℕ)} (hA : ∀ᵐ w ∂μ, IsAreaMeasure α x (ξ w) (ζ w) m (A w)) :
    ∀ᵐ w ∂μ, A w {l | leafBirthTime α x (ξ w) (ζ w) l < ⊤} = 0 := by
  have he := ae_bornArea_eq_measure h ⟨hm.1.le, hm.2.2.1⟩ ha.1 hx hA
  filter_upwards [he, ae_all_iff.mpr fun n : ℕ => ae_bornArea_eq_zero_of_nonneg h ha hm hx hα hA n]
    with w hw hz
  have heq : {l | leafBirthTime α x (ξ w) (ζ w) l < ⊤} =
      ⋃ n : ℕ, {l | leafBirthTime α x (ξ w) (ζ w) l ≤ ((n : ℝ≥0) : ℝ≥0∞)} := by
    ext l
    constructor
    · intro hl
      obtain ⟨n, hn⟩ := exists_nat_gt (leafBirthTime α x (ξ w) (ζ w) l).toNNReal
      refine mem_iUnion.mpr ⟨n, ?_⟩
      change leafBirthTime α x (ξ w) (ζ w) l ≤ ((n : ℝ≥0) : ℝ≥0∞)
      exact (ENNReal.coe_toNNReal hl.ne) ▸ ENNReal.coe_le_coe.mpr hn.le
    · intro hl
      obtain ⟨n, hn⟩ := mem_iUnion.mp hl
      exact hn.trans_lt ENNReal.coe_lt_top
  rw [heq]
  exact measure_iUnion_null fun n => (hw n).symm.trans (hz n)

end GrowthFragmentationMartingales.N26
