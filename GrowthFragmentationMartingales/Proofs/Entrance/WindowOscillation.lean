/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.WindowObservations
public import BGW.Probability.NNReal

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open BGW.Skorokhod (DLoc)
open BGW.Probability (exists_nnrat_btwn)

namespace GrowthFragmentationMartingales.N17

/-- The upper envelope of a càdlàg path over a closed interval. -/
@[expose] noncomputable def intervalUpper (f : Path) (a b : ℝ≥0) : ℝ := sSup (f '' Icc a b)

private theorem isCadlag_path_neg {f : Path} (hf : IsCadlag f) :
    IsCadlag (fun t => -f t) := by
  have he : (fun t => -f t) = (fun _ => (0 : ℝ)) - f := funext fun _ => (zero_sub _).symm
  rw [he]
  exact IsCadlag.const.sub hf

/-- A countable dense set and the right endpoint determine the interval
envelope. Right continuity supplies the values at all other times. -/
theorem intervalUpper_eq_iSup {f : Path} (hf : IsCadlag f) {a b : ℝ≥0} (hab : a ≤ b) :
    intervalUpper f a b =
      ⨆ q : ℚ≥0, if (q : ℝ≥0) ∈ Icc a b then f q else f b := by
  let G (q : ℚ≥0) := if (q : ℝ≥0) ∈ Icc a b then f q else f b
  have hb : BddAbove (f '' Icc a b) :=
    (isBounded_image_of_isCadlag_of_isCompact hf isCompact_Icc).bddAbove
  have hG (q : ℚ≥0) : G q ∈ f '' Icc a b := by
    unfold G
    split_ifs with h
    · exact mem_image_of_mem f h
    · exact mem_image_of_mem f ⟨hab, le_rfl⟩
  have hGb : BddAbove (range G) := hb.mono (range_subset_iff.mpr hG)
  change sSup (f '' Icc a b) = ⨆ q, G q
  refine le_antisymm (csSup_le ⟨f b, mem_image_of_mem f ⟨hab, le_rfl⟩⟩ ?_)
    (ciSup_le fun q => le_csSup hb (hG q))
  rintro _ ⟨t, ht, rfl⟩
  by_cases htb : t < b
  · by_contra! h
    have hh : f ⁻¹' Ioi (⨆ q, G q) ∈ 𝓝[>] t :=
      (hf.isRightContinuous t) (Ioi_mem_nhds h)
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset htb).1 hh
    obtain ⟨q, htq, hqu⟩ := exists_nnrat_btwn hu.1
    have hq : (q : ℝ≥0) ∈ Icc a b := ⟨ht.1.trans htq.le, hqu.le.trans hu.2⟩
    exact (hsub ⟨htq, hqu⟩).not_ge (by simpa only [G, ite_eq_left hq] using le_ciSup hGb q)
  · have he : t = b := le_antisymm ht.2 (le_of_not_gt htb)
    subst t
    obtain ⟨q, hbq, _⟩ := exists_nnrat_btwn (lt_add_one b)
    have hn : (q : ℝ≥0) ∉ Icc a b := fun h => hbq.not_ge h.2
    simpa only [G, ite_eq_right hn] using le_ciSup hGb q

/-- Supremum as the observation interval moves monotonically. A split
strictly inside the current interval reduces each side to monotonicity. -/
theorem intervalUpper_oneSided {f : Path} (hf : IsCadlag f)
    {l u : ℝ → ℝ≥0} (hl : Continuous l) (hu : Continuous u)
    (hml : Monotone l) (hmu : Monotone u) (r : ℝ) (hr : l r < u r) :
    (∃ L, Tendsto (fun v => intervalUpper f (l v) (u v)) (𝓝[<] r) (𝓝 L)) ∧
      ∃ R, Tendsto (fun v => intervalUpper f (l v) (u v)) (𝓝[>] r) (𝓝 R) := by
  obtain ⟨c, hlc, hcu⟩ := exists_between hr
  let A (v : ℝ) := intervalUpper f (min (l v) c) c
  let B (v : ℝ) := intervalUpper f c (max c (u v))
  have hb (a b : ℝ≥0) : BddAbove (f '' Icc a b) :=
    (isBounded_image_of_isCadlag_of_isCompact hf isCompact_Icc).bddAbove
  have hA : Antitone A := fun _ _ h => csSup_le_csSup (hb _ _)
    ⟨f c, mem_image_of_mem f ⟨min_le_right _ _, le_rfl⟩⟩
    (image_mono (Icc_subset_Icc (min_le_min (hml h) le_rfl) le_rfl))
  have hB : Monotone B := fun _ _ h => csSup_le_csSup (hb _ _)
    ⟨f c, mem_image_of_mem f ⟨le_rfl, le_max_left _ _⟩⟩
    (image_mono (Icc_subset_Icc le_rfl (max_le_max le_rfl (hmu h))))
  have he : (fun v => intervalUpper f (l v) (u v)) =ᶠ[𝓝 r] fun v => max (A v) (B v) := by
    filter_upwards [hl.continuousAt.eventually (Iio_mem_nhds hlc),
      hu.continuousAt.eventually (Ioi_mem_nhds hcu)] with v h₁ h₂
    change l v < c at h₁
    change c < u v at h₂
    unfold A B intervalUpper
    rw [min_eq_left h₁.le, max_eq_right h₂.le, ← csSup_union (hb _ _)
      ⟨f c, mem_image_of_mem f ⟨h₁.le, le_rfl⟩⟩ (hb _ _)
      ⟨f c, mem_image_of_mem f ⟨le_rfl, h₂.le⟩⟩, ← image_union, Icc_union_Icc_eq_Icc h₁.le h₂.le]
  exact ⟨⟨_, ((hA.tendsto_nhdsLT r).max (hB.tendsto_nhdsLT r)).congr'
      (he.filter_mono nhdsWithin_le_nhds).symm⟩,
    ⟨_, ((hA.tendsto_nhdsGT r).max (hB.tendsto_nhdsGT r)).congr'
      (he.filter_mono nhdsWithin_le_nhds).symm⟩⟩

private theorem intervalUpper_dilate {f : Path} (hf : IsCadlag f)
    {m : ℝ} (hm : 0 < m) {v : ℝ≥0} (hv : 0 < v) {a b : ℝ≥0} (hab : a ≤ b) :
    intervalUpper (fun t => m * f (v * t)) a b =
      m * intervalUpper f (v * a) (v * b) := by
  have he : (fun t => m * f (v * t)) '' Icc a b =
      (fun z => m * z) '' (f '' Icc (v * a) (v * b)) := by
    rw [← image_mul_left_Icc' hv, image_image, image_image]
  unfold intervalUpper
  rw [he]
  have hs : (f '' Icc (v * a) (v * b)).Nonempty :=
    ⟨f (v * a), mem_image_of_mem f ⟨le_rfl, mul_le_mul_of_nonneg_left hab hv.le⟩⟩
  have hb : BddAbove (f '' Icc (v * a) (v * b)) :=
    (isBounded_image_of_isCadlag_of_isCompact hf isCompact_Icc).bddAbove
  exact ((OrderIso.mulLeft₀ m hm).map_csSup' hs hb).symm

/-- Countable expression for the upper envelope, defined also for windows
whose central driver has finite clock. -/
noncomputable def observableUpper (f : Path) (a b : ℝ≥0) : ℝ :=
  ⨆ q : ℚ≥0, if (q : ℝ≥0) ∈ Icc a b then f q else f b

theorem observableUpper_eq_intervalUpper {f : Path} (hf : IsCadlag f) {a b : ℝ≥0}
    (hab : a ≤ b) : observableUpper f a b = intervalUpper f a b :=
  (intervalUpper_eq_iSup hf hab).symm

theorem measurable_observableUpper {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Path}
    (hf : ∀ t, Measurable (fun w => f w t)) (a b : ℝ≥0) :
    Measurable (fun w => observableUpper (f w) a b) := by
  apply Measurable.iSup
  intro q
  by_cases h : (q : ℝ≥0) ∈ Icc a b
  · simpa only [ite_eq_left h] using hf (q : ℝ≥0)
  · simpa only [ite_eq_right h] using hf b

/-- Truncated span of the values on the observation interval. -/
@[expose] noncomputable def windowOscillation (f : Path) (a b : ℝ≥0) : ℝ :=
  min 1 (max 0 (observableUpper f a b + observableUpper (fun t => -f t) a b))

theorem measurable_windowOscillation {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Path}
    (hf : ∀ t, Measurable (fun w => f w t)) (a b : ℝ≥0) :
    Measurable (fun w => windowOscillation (f w) a b) :=
  measurable_const.min (measurable_const.max ((measurable_observableUpper hf a b).add
    (measurable_observableUpper (fun t => (hf t).neg) a b)))

theorem windowOscillation_bounds (f : Path) (a b : ℝ≥0) :
    windowOscillation f a b ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-- The oscillation bounds any difference of two evaluations in the
interval, after truncation at one. -/
theorem min_abs_sub_le_windowOscillation {f : Path} (hf : IsCadlag f) {a b s t : ℝ≥0}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    min 1 |f s - f t| ≤ windowOscillation f a b := by
  let U := intervalUpper f a b
  let V := intervalUpper (fun z => -f z) a b
  have hab := hs.1.trans hs.2
  have hu (z : ℝ≥0) (hz : z ∈ Icc a b) : f z ≤ U :=
    le_csSup (isBounded_image_of_isCadlag_of_isCompact hf isCompact_Icc).bddAbove
      (mem_image_of_mem f hz)
  have hv (z : ℝ≥0) (hz : z ∈ Icc a b) : -f z ≤ V :=
    le_csSup (isBounded_image_of_isCadlag_of_isCompact (isCadlag_path_neg hf) isCompact_Icc).bddAbove
      (mem_image_of_mem (fun z => -f z) hz)
  have he : |f s - f t| ≤ U + V := by
    rw [abs_le]
    constructor
    · linarith [hu t ht, hv s hs]
    · linarith [hu s hs, hv t ht]
  unfold windowOscillation
  rw [observableUpper_eq_intervalUpper hf hab, observableUpper_eq_intervalUpper (isCadlag_path_neg hf) hab]
  exact min_le_min le_rfl (he.trans (le_max_right _ _))

/-- The local oscillation around a continuous evaluation vanishes as its
closed observation interval shrinks to that time. -/
theorem tendsto_windowOscillation_at_continuous {f : Path} (hf : IsCadlag f) {t : ℝ≥0}
    (ht : ContinuousAt f t) :
    Tendsto (fun δ : ℝ≥0 => windowOscillation f (t - δ) (t + δ)) (𝓝 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.mp ht (ε / 4) (by positivity)
  filter_upwards [Iio_mem_nhds (show (0 : ℝ≥0) < η.toNNReal from Real.toNNReal_pos.mpr hη)]
    with δ hδ
  let a := t - δ
  let b := t + δ
  have hab : a ≤ b := tsub_le_self.trans (le_add_of_nonneg_right zero_le)
  have hclose (u : ℝ≥0) (hu : u ∈ Icc a b) : |f u - f t| < ε / 4 := by
    have hu' : dist u t < η := by
      rw [NNReal.dist_eq]
      apply lt_of_le_of_lt ?_ (show (δ : ℝ) < η from by
        have hδ' : δ < η.toNNReal := hδ
        exact (Real.coe_toNNReal _ hη.le) ▸ (NNReal.coe_lt_coe.mpr hδ'))
      rw [abs_le]
      constructor
      · have hh := NNReal.coe_le_coe.mpr (tsub_le_iff_right.mp hu.1)
        push_cast at hh
        linarith
      · have hh := NNReal.coe_le_coe.mpr (show u ≤ t + δ from hu.2)
        push_cast at hh
        linarith
    simpa only [Real.dist_eq] using h hu'
  have hu : intervalUpper f a b ≤ f t + ε / 4 := by
    unfold intervalUpper
    refine csSup_le ⟨f a, mem_image_of_mem f (show a ∈ Icc a b from ⟨le_rfl, hab⟩)⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    linarith [(le_abs_self (f u - f t)).trans (hclose u hu).le]
  have hv : intervalUpper (fun u => -f u) a b ≤ -f t + ε / 4 := by
    unfold intervalUpper
    refine csSup_le ⟨-f a, mem_image_of_mem (fun u => -f u) (show a ∈ Icc a b from ⟨le_rfl, hab⟩)⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    linarith [(neg_le_abs (f u - f t)).trans (hclose u hu).le]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (windowOscillation_bounds f a b).1]
  unfold windowOscillation
  rw [observableUpper_eq_intervalUpper hf hab, observableUpper_eq_intervalUpper (isCadlag_path_neg hf) hab]
  exact (min_le_right _ _).trans_lt (max_lt (by positivity) (by linarith))

/-- Age dilates the interval and the path values. Both one-sided age
limits exist for the bounded local oscillation test. -/
theorem oneSided_agedFiniteWindow_oscillation {β : ℝ} (hβ : 0 < β) (n : ℕ)
    (q : CycleTuple CycleMark n) (f : DLoc) (hf : lampertiTotal (-β) f.1 ⊤ = ⊤)
    {a b : ℝ≥0} (hab : a < b) (r : ℝ) :
    let F (u : ℝ) := windowOscillation (agedFiniteWindow β n q f u) a b
    (∃ L, Tendsto F (𝓝[<] r) (𝓝 L)) ∧ ∃ R, Tendsto F (𝓝[>] r) (𝓝 R) := by
  let Z := agedFiniteWindow β n q f 0
  let v (u : ℝ) := (Real.exp (β * u)).toNNReal
  let l (u : ℝ) := v u * a
  let h (u : ℝ) := v u * b
  have hc : IsCadlag Z := isCadlag_canonicalFiniteWindow n q f hf _
  have hv : ∀ u, 0 < v u := fun u => Real.toNNReal_pos.mpr (Real.exp_pos _)
  have hcv : Continuous v :=
    continuous_real_toNNReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hmv : Monotone v := by
    intro x y hxy
    exact Real.toNNReal_le_toNNReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hβ.le))
  have hl : Continuous l := hcv.mul_const _
  have hh : Continuous h := hcv.mul_const _
  have hml : Monotone l := fun _ _ he => mul_le_mul_of_nonneg_right (hmv he) zero_le
  have hmh : Monotone h := fun _ _ he => mul_le_mul_of_nonneg_right (hmv he) zero_le
  have hr : l r < h r := mul_lt_mul_of_pos_left hab (hv r)
  have he (u : ℝ) : windowOscillation (agedFiniteWindow β n q f u) a b =
      min 1 (max 0 (Real.exp (-u) * (intervalUpper Z (l u) (h u) +
        intervalUpper (fun t => -Z t) (l u) (h u)))) := by
    have hd : agedFiniteWindow β n q f u = fun t => Real.exp (-u) * Z (v u * t) :=
      funext (agedFiniteWindow_eq_dilation β n q f u)
    have hcad : IsCadlag (agedFiniteWindow β n q f u) :=
      isCadlag_canonicalFiniteWindow n q f hf _
    unfold windowOscillation
    rw [observableUpper_eq_intervalUpper hcad hab.le, observableUpper_eq_intervalUpper (isCadlag_path_neg hcad) hab.le, hd]
    have hn : (fun t => -(Real.exp (-u) * Z (v u * t))) =
        (fun t => Real.exp (-u) * (-Z (v u * t))) := funext fun _ => (mul_neg _ _).symm
    rw [hn, intervalUpper_dilate hc (Real.exp_pos _) (hv u) hab.le,
      intervalUpper_dilate (isCadlag_path_neg hc) (Real.exp_pos _) (hv u) hab.le, mul_add]
  have hU := intervalUpper_oneSided hc hl hh hml hmh r hr
  have hV := intervalUpper_oneSided (isCadlag_path_neg hc) hl hh hml hmh r hr
  have hm : Continuous (fun u : ℝ => Real.exp (-u)) := Real.continuous_exp.comp continuous_neg
  have hmix (L : Filter ℝ) (hL : L ≤ 𝓝 r) {U V : ℝ}
      (hU : Tendsto (fun u => intervalUpper Z (l u) (h u)) L (𝓝 U))
      (hV : Tendsto (fun u => intervalUpper (fun t => -Z t) (l u) (h u)) L (𝓝 V)) :
      ∃ s, Tendsto (fun u => windowOscillation (agedFiniteWindow β n q f u) a b) L (𝓝 s) := by
    refine ⟨min 1 (max 0 (Real.exp (-r) * (U + V))), ?_⟩
    simp_rw [he]
    have hm' : Tendsto (fun u : ℝ => Real.exp (-u)) (𝓝 r) (𝓝 (Real.exp (-r))) :=
      hm.continuousAt
    exact tendsto_const_nhds.min (tendsto_const_nhds.max
      ((hm'.mono_left hL).mul (hU.add hV)))
  exact ⟨hmix _ nhdsWithin_le_nhds hU.1.choose_spec hV.1.choose_spec,
    hmix _ nhdsWithin_le_nhds hU.2.choose_spec hV.2.choose_spec⟩


/-- Oscillation of the selected window on a deterministic observation interval
converges to oscillation of the corresponding equilibrium window. -/
theorem tendsto_agedFiniteWindow_oscillation {c c' : Characteristics} {ωp β : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) (hβ : 0 < β) (n : ℕ)
    {a b : ℝ≥0} (hab : a < b) :
    let ν := expMeasure 1
    let P := (μ.map (N4.driverPath hy)).prod (triggerStreamLaw ν)
    let M := (μ.prod ν).map (fun p : Ω × ℝ => passageMark p.2 (y p.1))
    let σ := cycleTupleLaw M n
    let F (q : CycleTuple CycleMark n × (DriverStreamState × ℝ)) : ℝ≥0∞ :=
      ENNReal.ofReal (windowOscillation (agedFiniteWindow β n q.1 q.2.1.1 q.2.2) a b)
    Tendsto (fun level => (∫⁻ p, selectedStreamWindowReward n F level p ∂P).toReal)
      atTop (𝓝 (∫ q, (∫ p, windowOscillation
        (agedFiniteWindow β n q (N4.driverPath hy p.1.1) p.2) a b ∂equilibriumCycleLaw μ y) ∂σ)) := by
  dsimp only
  let F (p : CycleTuple CycleMark n × (DLoc × ℝ)) :=
    windowOscillation (agedFiniteWindow β n p.1 p.2.1 p.2.2) a b
  have hF : Measurable F := measurable_windowOscillation (measurable_agedFiniteWindow β n) a b
  refine tendsto_selectedStreamWindowReward_equilibrium hc hs hy hlat n hF zero_le_one
    (fun p => windowOscillation_bounds _ _ _) (ae_of_all _ fun q r => ?_)
  filter_upwards [ae_infiniteClock_driverPathLaw hc hs hy hβ.le] with f hf
  exact oneSided_agedFiniteWindow_oscillation hβ n q f hf hab r

end GrowthFragmentationMartingales.N17
