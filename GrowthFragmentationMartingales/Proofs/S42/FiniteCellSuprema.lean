/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.PopulationKillingRate
public import GrowthFragmentationMartingales.Proofs.T42.ObservationLaw
public import GrowthFragmentationMartingales.Proofs.Area.RealTime

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N28

open N6 N20 N22 N26

/-- The maximum power observable from the rational ages of a cell. -/
noncomputable def cellSupPower (q : ℝ) (f : Path) : ℝ≥0∞ :=
  ⨆ r : ℚ≥0, birthWeight q (f (r : ℝ≥0))

theorem measurable_cellSupPower (q : ℝ) : Measurable (cellSupPower q) :=
  Measurable.iSup fun _ => (measurable_birthWeight q).comp (measurable_pi_apply _)

/-- The rational supremum bounds the power at every age on a right-continuous cell. -/
theorem birthWeight_le_cellSupPower {q : ℝ} (hq : 0 < q) {f : Path} (hf : IsRightContinuous f)
    (t : ℝ≥0) : birthWeight q (f t) ≤ cellSupPower q f := by
  have hc : Continuous (birthWeight q : ℝ → ℝ≥0∞) := by
    have he (z : ℝ) : birthWeight q z = ENNReal.ofReal ((max z 0) ^ q) := by
      rcases le_or_gt z 0 with hz | hz
      · simp [birthWeight, hz.not_gt, max_eq_right hz, Real.zero_rpow hq.ne']
      · simp [birthWeight, hz, max_eq_left hz.le]
    rw [funext he]
    exact ENNReal.continuous_ofReal.comp ((continuous_id.max continuous_const).rpow_const
      (fun _ => Or.inr hq.le))
  by_contra! h
  have ht : Tendsto f (𝓝[>] t) (𝓝 (f t)) := hf t
  have H := (hc.continuousAt.tendsto.comp ht).eventually (Ioi_mem_nhds h)
  obtain ⟨b, hb, hB⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp H
  obtain ⟨r, hr₀, hr, hr'⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).mp hb
  let r' : ℚ≥0 := ⟨r, hr₀⟩
  have heq : (r' : ℝ≥0) = Real.toNNReal (r : ℝ) := by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (by exact_mod_cast hr₀)]
    rfl
  exact (hB ⟨hr, hr'⟩).not_ge (heq ▸ le_iSup (fun s : ℚ≥0 => birthWeight q (f s)) r')

theorem isRightContinuous_cell_all {α x : ℝ} {y : Ulam → Path} {l : Ulam → ℝ≥0∞}
    (hy : ∀ u, IsCadlag (y u)) (u : Ulam) : IsRightContinuous (cell α x y l u) := by
  intro t
  rw [cell_eq_cellProcess' α x y l u]
  exact tendsto_cellProcess_nhdsGT (hy u) t

/-- At a strictly subcritical power, the ordinary tree has summable lifetime
suprema of the cell powers. -/
theorem ae_tsum_cellSupPower_ne_top {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {α x p r : ℝ} (hp : 0 < p) (hpr : p < r) (hk : c.kappa p < 0)
    (hr : c.kappa r < 0) (hn : c.levy (Iio 0) ≠ 0) (h : IsCellDriving c ξ ζ μ) :
    ∀ᵐ w ∂μ, (∑' u, cellSupPower p (cell α x (ξ w) (ζ w) u)) ≠ ⊤ := by
  let D (w : Ω) (u : Ulam) := cellDominator α x p r (ξ w) (ζ w) u
  let N := ENNReal.ofReal (subMean c p)
  let C := weakConst (p / r)
  let W (w : Ω) (u : Ulam) := birthWeight p (initialSize α x (ξ w) (ζ w) u)
  have hr₀ := hp.trans hpr
  have hψ : c.Psi r < 0 := (show c.Psi r ≤ c.kappa r by
    unfold Characteristics.kappa
    exact le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)).trans_lt hr
  have hψt : c.Psi r ≠ ⊤ := ne_top_of_lt (hψ.trans EReal.zero_lt_top)
  have hψ' := EReal.toReal_nonpos hψ.le
  have hθ : 0 < p / r := div_pos hp hr₀
  have hθ₁ : p / r < 1 := (div_lt_one hr₀).mpr hpr
  have hC : C ≠ ⊤ := weakConst_ne_top hθ₁
  have hN : N < 1 := by
    simpa only [N, ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (subMean_lt_one hk hn)
  have hmD (u : Ulam) : Measurable (fun w => D w u) :=
    ((measurable_birthWeight p).comp (measurable_initialSize h α x u)).mul
      (((measurable_killedExpSup r).comp
        ((measurable_pi_apply u).comp (measurable_drivingArray h))).pow_const _)
  have hmW (u : Ulam) : Measurable (fun w => W w u) :=
    (measurable_birthWeight p).comp (measurable_initialSize h α x u)
  have hmS (u : Ulam) : Measurable (fun w => cellSupPower p (cell α x (ξ w) (ζ w) u)) :=
    (measurable_cellSupPower p).comp (Measurable.of_eval (measurable_cell_eval h α x u))
  have hg (n : ℕ) :
      (∑' u : {u : Ulam // u.length = n}, ∫⁻ w, W w u.1 ∂μ) = birthWeight p x * N ^ n := by
    rw [← lintegral_tsum (fun u : {u : Ulam // u.length = n} => (hmW u.1).aemeasurable)]
    exact lintegral_genBirthSum_sub (α := α) h hp.le hk.le hn x n
  have ht : (∫⁻ w, ∑' u, D w u ∂μ) ≤ C * (birthWeight p x * ∑' n : ℕ, N ^ n) := by
    rw [lintegral_tsum fun u => (hmD u).aemeasurable]
    calc
      _ ≤ C * ∑' u, ∫⁻ w, W w u ∂μ := by
        rw [← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_le_tsum fun u => by
          rw [mul_comm C]
          exact lintegral_cellDominator_le h hr₀.le hψt hψ' hθ u
      _ = _ := by
        congr 1
        rw [← (Equiv.sigmaFiberEquiv (List.length : Ulam → ℕ)).tsum_eq, ENNReal.tsum_sigma']
        simp only [Equiv.sigmaFiberEquiv_apply]
        simp_rw [hg, ENNReal.tsum_mul_left]
  have htop : C * (birthWeight p x * ∑' n : ℕ, N ^ n) ≠ ⊤ := by
    rw [ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top hC (ENNReal.mul_ne_top
      (by unfold birthWeight; split_ifs <;> simp)
      (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hN).ne'))
  refine (ae_lt_top (Measurable.tsum hmS) (ne_top_of_le_ne_top htop
    ((lintegral_mono fun w => ENNReal.tsum_le_tsum fun u => ?_).trans ht))).mono fun _ hw => hw.ne
  apply iSup_le
  intro r'
  rw [cell_eq_cellProcess' α x (ξ w) (ζ w) u]
  exact birthWeight_cellProcess_le ((h.isDriver u).cadlag _) hp hpr.le _

end GrowthFragmentationMartingales.N28
