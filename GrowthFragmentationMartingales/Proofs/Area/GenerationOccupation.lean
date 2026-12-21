/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Area.RealTime
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N26

open N6 N20 BGW.Skorokhod

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- The sum of a size test over the living cells of one generation. -/
@[expose] noncomputable def generationTest (α x : ℝ) (y : Ulam → Path)
    (l : Ulam → ℝ≥0∞) (n : ℕ) (f : ℝ → ℝ≥0∞) (s : ℝ≥0) : ℝ≥0∞ :=
  ∑' u : {u : Ulam // u.length = n}, f (cellAt α x y l u s)

omit mΩ in
theorem measurable_generationTest {α x : ℝ} (t s : ℝ≥0) (hst : s ≤ t) (n : ℕ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (hf₀ : ∀ z ≤ 0, f z = 0) :
    Measurable[enrichedFiltration α x ξ ζ t, _]
      (fun w => generationTest α x (ξ w) (ζ w) n f s) := by
  classical
  let g (z : ℝ × ℕ) := if z.2 = n then f z.1 else 0
  have hg : Measurable g := (hf.comp measurable_fst).ite
    (measurableSet_eq_fun measurable_snd measurable_const) measurable_const
  have he (w : Ω) : generationTest α x (ξ w) (ζ w) n f s =
      ∫⁻ z, g z ∂enrichedPop α x (ξ w) (ζ w) s := by
    rw [enrichedPop, lintegral_sum_measure, generationTest]
    calc
      _ = ∑' u : Ulam, ({u : Ulam | u.length = n} : Set Ulam).indicator
          (fun v => f (cellAt α x (ξ w) (ζ w) v s)) u :=
        tsum_subtype _ _
      _ = _ := ?_
    apply tsum_congr
    intro u
    by_cases hu : 0 < cellAt α x (ξ w) (ζ w) u s
    · rw [ite_eq_left hu, lintegral_dirac' _ hg]
      by_cases hn : u.length = n <;> simp [g, hn, Set.indicator]
    · rw [ite_eq_right hu, lintegral_zero_measure]
      by_cases hn : u.length = n
      · simpa [Set.indicator, hn] using hf₀ _ (le_of_not_gt hu)
      · simp [Set.indicator, hn]
  simp_rw [he]
  refine (Measure.measurable_lintegral hg).comp ?_
  apply Measurable.of_comap_le
  unfold enrichedFiltration
  exact le_iSup_of_le s (le_iSup_of_le hst le_rfl)

private theorem exists_measurable_occupation_of_rightContinuous {F : MeasurableSpace Ω}
    (t : ℝ≥0) (X : ℝ≥0 → Ω → ℝ≥0∞)
    (hX : ∀ s ≤ t, Measurable[F, _] (X s))
    (hr : ∀ᵐ w ∂μ, ∀ s, Tendsto (fun r => X r w) (𝓝[>] s) (𝓝 (X s w))) :
    ∃ V : Ω → ℝ≥0∞, Measurable[F, _] V ∧
      V =ᵐ[μ] fun w => ∫⁻ s in Icc (0 : ℝ) (t : ℝ), X s.toNNReal w := by
  let S := Icc (0 : ℝ) (t : ℝ)
  let d (j : ℕ) := dyadicRightTime (T := (t : ℝ)) t.coe_nonneg j
  let a (s : S) : ℝ≥0 := ⟨s.val, s.property.1⟩
  let Y (j : ℕ) (p : Ω × S) := X (a (d j p.2)) p.1
  have hY (j : ℕ) : Measurable[F.prod inferInstance, _] (Y j) := by
    let R := Set.range (d j)
    let : Countable R := countable_range_dyadicRightTime t.coe_nonneg j
    let b (s : S) : R := ⟨d j s, ⟨s, rfl⟩⟩
    have hb : Measurable b := (measurable_dyadicRightTime t.coe_nonneg j).subtype_mk
    have hZ : Measurable[F.prod inferInstance, _] (fun p : Ω × R => X (a p.2.val) p.1) := by
      let := F
      exact measurable_from_prod_countable_left fun r => hX (a r.val) r.val.property.2
    exact hZ.comp (measurable_fst.prodMk (hb.comp measurable_snd))
  let J (p : Ω × S) := liminf (fun j => Y j p) atTop
  have hJ : Measurable[F.prod inferInstance, _] J := Measurable.liminf hY
  let ν : Measure S := (volume : Measure ℝ).comap Subtype.val
  have : IsFiniteMeasure ν := ⟨by
    rw [Measure.comap_apply _ Subtype.val_injective
      (fun s hs => measurableSet_Icc.subtype_image hs) _ MeasurableSet.univ,
      Set.image_univ, Subtype.range_coe, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  refine ⟨fun w => ∫⁻ s, J (w, s) ∂ν, hJ.lintegral_prod_right', ?_⟩
  filter_upwards [hr] with w hw
  rw [← lintegral_subtype_comap measurableSet_Icc]
  apply lintegral_congr
  intro s
  change J (w, s) = X s.val.toNNReal w
  have ht : a s = s.val.toNNReal := by
    exact NNReal.eq (Real.coe_toNNReal _ s.property.1).symm
  rw [← ht]
  apply Tendsto.liminf_eq
  by_cases hs : s.val = (t : ℝ)
  · have he (j : ℕ) : d j s = s := by
      apply le_antisymm _ (le_dyadicRightTime t.coe_nonneg j s)
      have hle : (d j s).val ≤ s.val := by rw [hs]; exact (d j s).property.2
      exact hle
    simp [Y, he]
  · have ha : Continuous a := continuous_subtype_val.subtype_mk _
    have hlim : Tendsto (fun j => a (d j s)) atTop (𝓝[>] (a s)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨(ha.tendsto s).comp (tendsto_dyadicRightTime t.coe_nonneg s), ?_⟩
      exact Eventually.of_forall fun j =>
        lt_dyadicRightTime t.coe_nonneg j (lt_of_le_of_ne s.property.2 hs)
    exact (hw (a s)).comp hlim

/-- The time integral of the living power of one generation on the observed interval. -/
@[expose] noncomputable def generationOccupation (α x : ℝ) (y : Ulam → Path)
    (l : Ulam → ℝ≥0∞) (n : ℕ) (q : ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ s in Icc (0 : ℝ) (t : ℝ), generationTest α x y l n (birthWeight q) s.toNNReal

private noncomputable def cappedPower (m q : ℝ) (j : ℕ) (z : ℝ) : ℝ≥0∞ :=
  min (birthWeight q z) ((j : ℝ≥0∞) * birthWeight m z)

private theorem cappedPower_continuous {m q : ℝ} (hm : 0 < m) (j : ℕ) :
    Continuous (cappedPower m q j) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have he : cappedPower m q j =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [eventually_lt_nhds hz] with r hr
      simp [cappedPower, birthWeight, hr.not_gt]
    exact tendsto_const_nhds.congr' he.symm |>.trans_eq (by simp [cappedPower, birthWeight, hz.not_gt])
  · have hcont : Continuous fun r : ℝ => (j : ℝ≥0∞) * ENNReal.ofReal (r ^ m) :=
      (ENNReal.continuous_const_mul (ENNReal.natCast_ne_top j)).comp
        (ENNReal.continuous_ofReal.comp (Real.continuous_rpow_const hm.le))
    change Tendsto (cappedPower m q j) (𝓝 0) (𝓝 (cappedPower m q j 0))
    have hu : Tendsto (fun r : ℝ => (j : ℝ≥0∞) * ENNReal.ofReal (r ^ m)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hm.ne'] using hcont.tendsto 0
    rw [show cappedPower m q j 0 = 0 by simp [cappedPower, birthWeight]]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => zero_le) fun r => by
      by_cases hr : 0 < r
      · exact (min_le_right _ _).trans_eq (by simp [birthWeight, hr])
      · simp [cappedPower, birthWeight, hr]
  · have he : cappedPower m q j =ᶠ[𝓝 z] fun r =>
        min (ENNReal.ofReal (r ^ q)) ((j : ℝ≥0∞) * ENNReal.ofReal (r ^ m)) := by
      filter_upwards [eventually_gt_nhds hz] with r hr
      simp [cappedPower, birthWeight, hr]
    change Tendsto (cappedPower m q j) (𝓝 z) (𝓝 (cappedPower m q j z))
    rw [he.eq_of_nhds]
    apply Tendsto.congr' he.symm
    exact ((ENNReal.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_rpow_const _ _ (Or.inl hz.ne'))).tendsto).min
      (((ENNReal.continuous_const_mul (ENNReal.natCast_ne_top j)).comp
        (ENNReal.continuous_ofReal.comp (Real.continuous_rpow_const hm.le))).tendsto z)

private theorem iSup_cappedPower (m q z : ℝ) : ⨆ j, cappedPower m q j z = birthWeight q z := by
  by_cases hz : 0 < z
  · have hp : birthWeight m z ≠ 0 := by simp [birthWeight, hz, Real.rpow_pos_of_pos hz]
    change (⨆ j : ℕ, birthWeight q z ⊓ ((j : ℝ≥0∞) * birthWeight m z)) = _
    rw [← inf_iSup_eq, ← ENNReal.iSup_mul, ENNReal.iSup_natCast, ENNReal.top_mul hp, inf_top_eq]
  · simp [cappedPower, birthWeight, hz]

/-- Every generation's live occupation integral has an enriched-past-measurable version,
including powers which are unbounded near extinction. -/
theorem exists_measurable_generationOccupation (h : IsCellDriving c ξ ζ μ) {α x m p : ℝ}
    (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hx : 0 < x)
    (n : ℕ) (q : ℝ) (t : ℝ≥0) :
    ∃ V : Ω → ℝ≥0∞, Measurable[enrichedFiltration α x ξ ζ t, _] V ∧
      V =ᵐ[μ] fun w => generationOccupation α x (ξ w) (ζ w) n q t := by
  obtain ⟨r, ⟨hr, _⟩, hκ⟩ := exists_subcritical_power ha.2 hm.2.1
  have hmr := (le_max_right 0 m).trans_lt hr
  have hr₀ := hm.1.trans hmr
  have hψ : c.Psi r < 0 := (show c.Psi r ≤ c.kappa r from
    le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)).trans_lt hκ
  have hdom := ae_tsum_cellDominator_ne_top h (α := α) ha hm hx hr₀.le (ne_top_of_lt hψ)
      (EReal.toReal_nonpos hψ.le) (div_pos hm.1 hr₀) ((div_lt_one hr₀).mpr hmr) (n + 1)
  let X (j : ℕ) (s : ℝ≥0) (w : Ω) :=
    generationTest α x (ξ w) (ζ w) n (cappedPower m q j) s
  have hmX (j : ℕ) (s : ℝ≥0) (hs : s ≤ t) :
      Measurable[enrichedFiltration α x ξ ζ t, _] (X j s) :=
    measurable_generationTest t s hs n (cappedPower_continuous hm.1 j).measurable fun z hz => by
      simp [cappedPower, birthWeight, not_lt_of_ge hz]
  have hrc (j : ℕ) : ∀ᵐ w ∂μ, ∀ s, Tendsto (fun r => X j r w) (𝓝[>] s) (𝓝 (X j s w)) := by
    filter_upwards [hdom] with w hw
    intro s
    let D (u : {u : Ulam // u.length = n}) := cellDominator α x m r (ξ w) (ζ w) u
    have hd : (∑' u, D u) ≠ ⊤ := by
      refine ne_top_of_le_ne_top hw ?_
      dsimp [D]
      refine (tsum_subtype ({u : Ulam | u.length = n} : Set Ulam)
        (cellDominator α x m r (ξ w) (ζ w))).trans_le ?_
      exact ENNReal.tsum_le_tsum fun u => by
        by_cases hu : u.length = n
        · simp [Set.indicator, hu]
        · simp [Set.indicator, hu]
    have hcad (u : Ulam) := (h.isDriver u).cadlag w
    refine tendsto_tsum_of_dominated (B := fun u => (j : ℝ≥0∞) * D u) ?_ ?_ ?_
    · rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top j) hd
    · intro s' u
      refine (min_le_right _ _).trans ?_
      gcongr
      exact birthWeight_cellAt_le hcad hm.1 hmr.le u s'
    · intro u
      exact ((cappedPower_continuous hm.1 j).tendsto _).comp
        (tendsto_cellAt_nhdsGT (fun v => hcad v) u s)
  choose V hV he using fun j => exists_measurable_occupation_of_rightContinuous t (X j) (hmX j) (hrc j)
  refine ⟨fun w => ⨆ j, V j w, Measurable.iSup hV, ?_⟩
  filter_upwards [ae_all_iff.mpr he] with w hw
  simp_rw [hw]
  have hXmeas (j : ℕ) : Measurable (fun s : ℝ => X j s.toNNReal w) :=
    Measurable.tsum fun u => (cappedPower_continuous hm.1 j).measurable.comp
      ((measurable_cellAt_param (x := fun _ => x)
        (y := fun (_ : ℝ) v => N4.driverPath (h.isDriver v) w)
        (l := fun _ v => ζ w v) measurable_const (fun _ => measurable_const)
        (fun _ => measurable_const) α u measurable_real_toNNReal))
  have hmono : Monotone fun j (s : ℝ) => X j s.toNNReal w := by
    intro i j hij s
    exact ENNReal.tsum_le_tsum fun u => min_le_min le_rfl (by gcongr)
  rw [← lintegral_iSup hXmeas hmono]
  refine lintegral_congr fun s => ?_
  change (⨆ j, ∑' u : {u : Ulam // u.length = n},
    cappedPower m q j (cellAt α x (ξ w) (ζ w) u s.toNNReal)) = _
  let U := {u : Ulam // u.length = n}
  let : MeasurableSpace U := ⊤
  have : MeasurableSingletonClass U := ⟨fun _ => trivial⟩
  let f (j : ℕ) (u : U) := cappedPower m q j (cellAt α x (ξ w) (ζ w) u s.toNNReal)
  have he' : (⨆ j, ∑' u, f j u) = ∑' u, ⨆ j, f j u := by
    simp_rw [← lintegral_count]
    apply (lintegral_iSup (f := f) (fun _ => measurable_from_top) ?_).symm
    intro i j hij u
    exact min_le_min le_rfl (by gcongr)
  rw [he']
  exact tsum_congr fun u => iSup_cappedPower _ _ _

end GrowthFragmentationMartingales.N26
