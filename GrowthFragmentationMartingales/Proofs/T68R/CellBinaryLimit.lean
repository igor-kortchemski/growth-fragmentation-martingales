/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.BirthAddresses
public import GrowthFragmentationMartingales.Proofs.T68R.Assembly
public import GrowthFragmentationMartingales.Proofs.T68R.MapDepthTransfer
public import GrowthFragmentationMartingales.Proofs.T68R.RestartIdentification
public import GrowthFragmentationMartingales.Proofs.T68R.BinaryPath

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68R

open T68

theorem cellBinaryReadout_nonneg {α x b : ℝ} (hx : 0 ≤ x) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞)
    (t : ℝ≥0) (a : List Bool) :
    0 ≤ cellBinaryReadout α x b y ζ t a := by
  unfold cellBinaryReadout retainedCellAt
  split
  · split
    · exact N26.cellAt_nonneg hx _ _ _ _
    · exact le_rfl
  · exact le_rfl

/-- The continuous retained binary readout on the height scale of Theorem 6.8. -/
@[expose] noncomputable def scaledCellBinaryReadoutAt {W : Type*} (q : ℕ → NNReal) (c γ θ : ℝ)
    (ξ : W → Ulam → Path) (ζ : W → Ulam → ℝ≥0∞) (b : ℝ) (w : W) (t : ℝ≥0) : List Bool → ℝ :=
  cellBinaryReadout (1 - θ) 1 b (ξ w) (ζ w)
    (Real.toNNReal ((2 * cq c θ / aq q γ) * t))

/-- The binary readout at the reciprocal cutoff. -/
noncomputable def scaledCellBinaryReadout {W : Type*} (q : ℕ → NNReal) (c γ θ : ℝ)
    (ξ : W → Ulam → Path) (ζ : W → Ulam → ℝ≥0∞) (k : ℕ) :=
  scaledCellBinaryReadoutAt q c γ θ ξ ζ (1 / ((k : ℝ) + 1))

theorem rankFamily_scaledCellBinaryReadoutAt {W : Type*} (q : ℕ → NNReal) (c γ θ : ℝ)
    (ξ : W → Ulam → Path) (ζ : W → Ulam → ℝ≥0∞) (b : ℝ) (w : W)
    (hfin : ∀ T : ℝ≥0, {u | ∃ t ≤ T,
      b < cellAt (1 - θ) 1 (ξ w) (ζ w) u t}.Finite) (t : ℝ≥0) :
    rankFamily (θ + 3 / 2) (scaledCellBinaryReadoutAt q c γ θ ξ ζ b w t) =
      scaledRetainedCellPathAt q c γ θ ξ ζ b w t :=
  rankFamily_cellBinaryReadout (finite_retainedBirths (hfin _))

/-- The ranking identity at a reciprocal cutoff. -/
theorem rankFamily_scaledCellBinaryReadout {W : Type*} (q : ℕ → NNReal) (c γ θ : ℝ)
    (ξ : W → Ulam → Path) (ζ : W → Ulam → ℝ≥0∞) (k : ℕ) (w : W)
    (hfin : ∀ T : ℝ≥0, {u | ∃ t ≤ T,
      1 / ((k : ℝ) + 1) < cellAt (1 - θ) 1 (ξ w) (ζ w) u t}.Finite) (t : ℝ≥0) :
    rankFamily (θ + 3 / 2) (scaledCellBinaryReadout q c γ θ ξ ζ k w t) =
      scaledRetainedCellPath q c γ θ ξ ζ k w t :=
  rankFamily_scaledCellBinaryReadoutAt q c γ θ ξ ζ (1 / ((k : ℝ) + 1)) w hfin t

private theorem rankFamily_binary_eq_of_depth {p : ℝ} (D : ℕ) {z : List Bool → ℝ}
    (h : ∀ a, D < a.length → z a ≤ 0) :
    rankFamily p z = rankFamily p (fun a : cutoffAddresses D => z a.val) :=
  rankFamily_eq_of_injective_zero_extension p Subtype.val Subtype.coe_injective z fun a ha =>
    h a (lt_of_not_ge fun hle => ha ⟨⟨a, (mem_cutoffAddresses_iff D).mpr hle⟩, rfl⟩)

/-- The finite-depth path data yield the full ranked path data if each
compact interval is captured at some finite binary depth. -/
theorem aePath_rankFamily_of_compact_depth {W : Type*} [MeasurableSpace W]
    {ν : Measure W} {p : ℝ} (hp : 1 ≤ p) {z : W → ℝ≥0 → List Bool → ℝ}
    (hz : ∀ᵐ w ∂ν, ∀ t a, 0 ≤ z w t a)
    (hfin : ∀ᵐ w ∂ν, ∀ T : ℝ≥0, ∃ D : ℕ, ∀ t ≤ T, ∀ a : List Bool, D < a.length → z w t a ≤ 0)
    (hD : ∀ D : ℕ, AEPath ν (fun w t (a : cutoffAddresses D) => z w t a.val)) :
    AEPath ν (fun w t => rankFamily p (z w t)) := by
  let Z (D : ℕ) (w : W) (t : ℝ≥0) := rankFamily p (fun a : cutoffAddresses D => max 0 (z w t a.val))
  have hZ (D : ℕ) : AEPath ν (Z D) := by
    constructor
    · intro t
      exact (continuous_rankFamily_posPart (J := cutoffAddresses D) hp).measurable.comp_aemeasurable
        ((hD D).1 t)
    · exact (hD D).2.mono fun w hw =>
        hw.continuous_comp (continuous_rankFamily_posPart (J := cutoffAddresses D) hp)
  have he (w : W) (hwn : ∀ t a, 0 ≤ z w t a) (D : ℕ) (t : ℝ≥0)
      (hd : ∀ a, D < a.length → z w t a ≤ 0) : rankFamily p (z w t) = Z D w t := by
    rw [rankFamily_binary_eq_of_depth D hd]
    simp only [Z, max_eq_right (hwn _ _)]
  constructor
  · intro t
    refine aemeasurable_of_tendsto_metrizable_ae atTop (f := fun D w => Z D w t)
      (fun D => (hZ D).1 t) ?_
    filter_upwards [hz, hfin] with w hw hf
    obtain ⟨D, hD⟩ := hf t
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop D] with E hE
    exact he w hw E t (fun a ha => hD t le_rfl a (hE.trans_lt ha))
  · filter_upwards [hz, hfin, ae_all_iff.mpr fun D => (hZ D).2] with w hw hf hZ'
    apply isCadlag_of_compact_approx
    intro T ε hε
    obtain ⟨D, hD⟩ := hf T
    exact ⟨Z D w, hZ' D, fun t ht => by rw [he w hw D t (hD t ht), dist_self]; exact hε⟩

/-- The finite compact birth family of the cell system supplies the
deterministic compact support for the binary readout. -/
theorem ae_compact_depth_scaledCellBinaryReadoutAt {W : Type*} [MeasurableSpace W]
    {ν : Measure W} (q : ℕ → NNReal) (c γ θ : ℝ)
    (ξ : W → Ulam → Path) (ζ : W → Ulam → ℝ≥0∞) (b : ℝ)
    (hfin : ∀ᵐ w ∂ν, ∀ T : ℝ≥0, {u | ∃ t ≤ T,
      b < cellAt (1 - θ) 1 (ξ w) (ζ w) u t}.Finite) :
    ∀ᵐ w ∂ν, ∀ T : ℝ≥0, ∃ D : ℕ, ∀ t ≤ T, ∀ a : List Bool, D < a.length →
      scaledCellBinaryReadoutAt q c γ θ ξ ζ b w t a ≤ 0 := by
  filter_upwards [hfin] with w hw T
  let v := Real.toNNReal (2 * cq c θ / aq q γ)
  refine ⟨(retainedBirthHistory (1 - θ) 1 b (ξ w) (ζ w) (v * T)).length, ?_⟩
  intro t ht a ha
  have H := retainedBirthHistory_prefix (α := 1 - θ) (x := 1) (b := b) (y := ξ w) (ζ := ζ w)
    (mul_le_mul_of_nonneg_left ht (zero_le : 0 ≤ v)) (finite_retainedBirths (hw (v * T)))
  have hle := H.length_le
  have he : Real.toNNReal ((2 * cq c θ / aq q γ) * t) = v * t :=
    by simpa [v, mul_comm] using
      (Real.toNNReal_mul (p := (t : ℝ)) (q := 2 * cq c θ / aq q γ) (NNReal.coe_nonneg t))
  unfold scaledCellBinaryReadoutAt
  rw [he]
  exact (cellBinaryReadout_eq_zero_of_length_gt _ _ _ _ _ _ (hle.trans_lt ha)).le

/-- Compact binary support at a reciprocal cutoff. -/
theorem ae_compact_depth_scaledCellBinaryReadout {W : Type*} [MeasurableSpace W]
    {ν : Measure W} (q : ℕ → NNReal) (c γ θ : ℝ)
    (ξ : W → Ulam → Path) (ζ : W → Ulam → ℝ≥0∞) (k : ℕ)
    (hfin : ∀ᵐ w ∂ν, ∀ T : ℝ≥0, {u | ∃ t ≤ T,
      1 / ((k : ℝ) + 1) < cellAt (1 - θ) 1 (ξ w) (ζ w) u t}.Finite) :
    ∀ᵐ w ∂ν, ∀ T : ℝ≥0, ∃ D : ℕ, ∀ t ≤ T, ∀ a : List Bool, D < a.length →
      scaledCellBinaryReadout q c γ θ ξ ζ k w t a ≤ 0 :=
  ae_compact_depth_scaledCellBinaryReadoutAt q c γ θ ξ ζ (1 / ((k : ℝ) + 1)) hfin

/-- The continuous split depth is tight at a positive cutoff. Its
coordinate paths are read at the rescaled height of Theorem 6.8. -/
theorem tendsto_scaledCellBinaryReadoutAt_depth_tail
    {W : Type*} [MeasurableSpace W] {ν : Measure W} [IsFiniteMeasure ν]
    (q : ℕ → NNReal) (c γ θ : ℝ) (ξ : W → Ulam → Path) (ζ : W → Ulam → ℝ≥0∞)
    (b : ℝ) (T : ℝ≥0)
    (hm : ∀ u t, Measurable (fun w => cellAt (1 - θ) 1 (ξ w) (ζ w) u t))
    (hrc : ∀ᵐ w ∂ν, ∀ u t, ContinuousWithinAt (cellAt (1 - θ) 1 (ξ w) (ζ w) u) (Ioi t) t)
    (hfin : ∀ᵐ w ∂ν, ∀ T : ℝ≥0, {u | ∃ t ≤ T,
      b < cellAt (1 - θ) 1 (ξ w) (ζ w) u t}.Finite) :
    Tendsto (fun D : ℕ => ν {w | ∃ a : List Bool, D < a.length ∧ ∃ t ≤ T,
      0 < scaledCellBinaryReadoutAt q c γ θ ξ ζ b w t a}) atTop (𝓝 0) := by
  let v := Real.toNNReal (2 * cq c θ / aq q γ)
  have H := tendsto_cellBinaryReadout_depth_tail (1 - θ) 1 (b)
    (v * T) hm hrc (hfin.mono fun _ hw => hw (v * T))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ => zero_le) fun D => ?_
  apply measure_mono
  rintro w ⟨a, ha, t, ht, h⟩
  have he : Real.toNNReal ((2 * cq c θ / aq q γ) * t) = v * t :=
    by simpa [v, mul_comm] using
      (Real.toNNReal_mul (p := (t : ℝ)) (q := 2 * cq c θ / aq q γ) (NNReal.coe_nonneg t))
  exact ⟨a, ha, v * t, mul_le_mul_of_nonneg_left ht zero_le, by
    simpa only [scaledCellBinaryReadoutAt, he] using h⟩

/-- Continuous binary depth tightness at a reciprocal cutoff. -/
theorem tendsto_scaledCellBinaryReadout_depth_tail
    {W : Type*} [MeasurableSpace W] {ν : Measure W} [IsFiniteMeasure ν]
    (q : ℕ → NNReal) (c γ θ : ℝ) (ξ : W → Ulam → Path) (ζ : W → Ulam → ℝ≥0∞)
    (k : ℕ) (T : ℝ≥0)
    (hm : ∀ u t, Measurable (fun w => cellAt (1 - θ) 1 (ξ w) (ζ w) u t))
    (hrc : ∀ᵐ w ∂ν, ∀ u t, ContinuousWithinAt (cellAt (1 - θ) 1 (ξ w) (ζ w) u) (Ioi t) t)
    (hfin : ∀ᵐ w ∂ν, ∀ T : ℝ≥0, {u | ∃ t ≤ T,
      1 / ((k : ℝ) + 1) < cellAt (1 - θ) 1 (ξ w) (ζ w) u t}.Finite) :
    Tendsto (fun D : ℕ => ν {w | ∃ a : List Bool, D < a.length ∧ ∃ t ≤ T,
      0 < scaledCellBinaryReadout q c γ θ ξ ζ k w t a}) atTop (𝓝 0) :=
  tendsto_scaledCellBinaryReadoutAt_depth_tail q c γ θ ξ ζ (1 / ((k : ℝ) + 1)) T hm hrc hfin

/-- Finite-depth joint convergence at a fixed positive real cutoff. -/
def FiniteBinaryCutoffAtLaws {W W' : Type*} [MeasurableSpace W] [MeasurableSpace W']
    (q : ℕ → NNReal) (c γ θ : ℝ) (b : ℝ) (K : ℕ → ℕ) (μ : ℕ → Measure W) (ν : Measure W')
    (m : W → BMap) (ξ : W' → Ulam → Path) (ζ : W' → Ulam → ℝ≥0∞) : Prop :=
  ∀ D : ℕ, TendstoInLaw atTop (fun n => μ (n + 1))
    (fun n w t (a : cutoffAddresses D) => retainedLabelPathAt θ (K (n + 1)) (n + 1) (m w) t a.val)
    ν (fun w t (a : cutoffAddresses D) => scaledCellBinaryReadoutAt q c γ θ ξ ζ b w t a.val)

theorem finiteBinaryCutoffAtLaws_intro
    {W W' : Type*} [MeasurableSpace W] [MeasurableSpace W']
    {q : ℕ → NNReal} {c γ θ b : ℝ} {K : ℕ → ℕ} {μ : ℕ → Measure W} {ν : Measure W'}
    {m : W → BMap} {ξ : W' → Ulam → Path} {ζ : W' → Ulam → ℝ≥0∞}
    (h : ∀ D : ℕ, TendstoInLaw atTop (fun n => μ (n + 1))
      (fun n w t (a : cutoffAddresses D) => retainedLabelPathAt θ (K (n + 1)) (n + 1) (m w) t a.val)
      ν (fun w t (a : cutoffAddresses D) => scaledCellBinaryReadoutAt q c γ θ ξ ζ b w t a.val)) :
    FiniteBinaryCutoffAtLaws q c γ θ b K μ ν m ξ ζ :=
  h

/-- Finite-depth joint convergence to the continuous binary coordinates.
The map observation can forget the point of a pointed map. -/
def FiniteBinaryCutoffLaws {W W' : Type*} [MeasurableSpace W] [MeasurableSpace W']
    (q : ℕ → NNReal) (c γ θ : ℝ) (k : ℕ) (μ : ℕ → Measure W) (ν : Measure W')
    (m : W → BMap) (ξ : W' → Ulam → Path) (ζ : W' → Ulam → ℝ≥0∞) : Prop :=
  ∀ D : ℕ, TendstoInLaw atTop (fun n => μ (n + 1))
    (fun n w t (a : cutoffAddresses D) => retainedLabelPath θ k (n + 1) (m w) t a.val)
    ν (fun w t (a : cutoffAddresses D) => scaledCellBinaryReadout q c γ θ ξ ζ k w t a.val)

/-- At each positive cutoff the finite-depth laws suffice to identify
the full ranked law. The continuous binary depth bound and exact
cell-side rank are derived from compact finiteness of the retained births. -/
theorem tendstoInLaw_frozenRankedBallAt_of_finiteBinaryCutoffAtLaws
    {W W' : Type*} [MeasurableSpace W] [MeasurableSpace W']
    {q : ℕ → NNReal} {c γ θ : ℝ} (hp : 1 ≤ θ + 3 / 2) (b : ℝ) (K : ℕ → ℕ)
    {μ : ℕ → Measure W} {ν : Measure W'}
    [∀ n, IsProbabilityMeasure (μ (n + 1))] [IsProbabilityMeasure ν]
    (m : W → BMap) {ξ : W' → Ulam → Path} {ζ : W' → Ulam → ℝ≥0∞}
    (hY : ∀ n, AEPath (μ (n + 1)) (fun w => frozenRankedBallPathAt θ (K (n + 1)) (n + 1) (m w)))
    (hM : ∀ u t, Measurable (fun w => cellAt (1 - θ) 1 (ξ w) (ζ w) u t))
    (hrc : ∀ᵐ w ∂ν, ∀ u t, ContinuousWithinAt (cellAt (1 - θ) 1 (ξ w) (ζ w) u) (Ioi t) t)
    (hfin : ∀ᵐ w ∂ν, ∀ T : ℝ≥0, {u | ∃ t ≤ T,
      b < cellAt (1 - θ) 1 (ξ w) (ζ w) u t}.Finite)
    (htail : ∀ T : ℝ≥0, Tendsto (fun D : ℕ => limsup (fun n => μ (n + 1)
      {w | ∃ a : List Bool, D < a.length ∧ ∃ t ≤ T, 0 < retainedLabelPathAt θ (K (n + 1)) (n + 1) (m w) t a})
      atTop) atTop (𝓝 0))
    (h : FiniteBinaryCutoffAtLaws q c γ θ b K μ ν m ξ ζ) :
    TendstoInLaw atTop (fun n => μ (n + 1))
      (fun n w => frozenRankedBallPathAt θ (K (n + 1)) (n + 1) (m w)) ν (scaledRetainedCellPathAt q c γ θ ξ ζ b) := by
  have hn : ∀ᵐ w ∂ν, ∀ t a, 0 ≤ scaledCellBinaryReadoutAt q c γ θ ξ ζ b w t a :=
    ae_of_all _ fun _ _ _ => cellBinaryReadout_nonneg zero_le_one _ _ _ _
  have hZ := aePath_rankFamily_of_compact_depth hp hn
    (ae_compact_depth_scaledCellBinaryReadoutAt q c γ θ ξ ζ b hfin) (fun D => (h D).aePath_limit)
  have H := tendstoInLaw_frozenRankedBallAt_of_retained_depths θ hp K m hn hY hZ htail
    (fun T => tendsto_scaledCellBinaryReadoutAt_depth_tail q c γ θ ξ ζ b T hM hrc hfin) h
  exact Theorem1Node.TendstoInLaw.congr_ae H (fun _ => ae_of_all _ fun _ => rfl)
    (hfin.mono fun w hw => funext (rankFamily_scaledCellBinaryReadoutAt q c γ θ ξ ζ b w hw))

/-- The ranked law from finite binary observations at a reciprocal cutoff. -/
theorem tendstoInLaw_frozenRankedBall_of_finiteBinaryCutoffLaws
    {W W' : Type*} [MeasurableSpace W] [MeasurableSpace W']
    {q : ℕ → NNReal} {c γ θ : ℝ} (hp : 1 ≤ θ + 3 / 2) (k : ℕ)
    {μ : ℕ → Measure W} {ν : Measure W'}
    [∀ n, IsProbabilityMeasure (μ (n + 1))] [IsProbabilityMeasure ν]
    (m : W → BMap) {ξ : W' → Ulam → Path} {ζ : W' → Ulam → ℝ≥0∞}
    (hY : ∀ n, AEPath (μ (n + 1)) (fun w => frozenRankedBallPath θ k (n + 1) (m w)))
    (hM : ∀ u t, Measurable (fun w => cellAt (1 - θ) 1 (ξ w) (ζ w) u t))
    (hrc : ∀ᵐ w ∂ν, ∀ u t, ContinuousWithinAt (cellAt (1 - θ) 1 (ξ w) (ζ w) u) (Ioi t) t)
    (hfin : ∀ᵐ w ∂ν, ∀ T : ℝ≥0, {u | ∃ t ≤ T,
      1 / ((k : ℝ) + 1) < cellAt (1 - θ) 1 (ξ w) (ζ w) u t}.Finite)
    (htail : ∀ T : ℝ≥0, Tendsto (fun D : ℕ => limsup (fun n => μ (n + 1)
      {w | ∃ a : List Bool, D < a.length ∧ ∃ t ≤ T, 0 < retainedLabelPath θ k (n + 1) (m w) t a})
      atTop) atTop (𝓝 0))
    (h : FiniteBinaryCutoffLaws q c γ θ k μ ν m ξ ζ) :
    TendstoInLaw atTop (fun n => μ (n + 1))
      (fun n w => frozenRankedBallPath θ k (n + 1) (m w)) ν (scaledRetainedCellPath q c γ θ ξ ζ k) :=
  tendstoInLaw_frozenRankedBallAt_of_finiteBinaryCutoffAtLaws hp (1 / ((k : ℝ) + 1))
    (fun ℓ => ℓ / (k + 1)) m hY hM hrc hfin htail h

/-- The ordinary positive-cutoff law follows from finite-depth
binary convergence. The discrete depth tail is supplied by the
cycle martingale. -/
theorem tendstoInLaw_ordinary_cutHoleAt_of_binary_depths
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {cL : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hL : IsKappaThetaCell θ cL) (hξ : IsCellDriving cL ξ ζ ν) {b : ℝ} (hb : 0 < b) (K : ℕ → ℕ) {k : ℕ}
    (hK : ∀ᶠ n in atTop, (n + 1) / (k + 1) ≤ K (n + 1))
    (h : FiniteBinaryCutoffAtLaws q c γ θ b K (boltzmannLaw q) ν id ξ ζ) :
    TendstoInLaw atTop (fun n => boltzmannLaw q (n + 1)) (fun n => cutHolePathAt θ (K (n + 1)) (n + 1))
      ν (scaledRetainedCellPathAt q c γ θ ξ ζ b) := by
  let : IsProbabilityMeasure ν := (hξ.isDriver []).isProbabilityMeasure
  let (n : ℕ) : IsProbabilityMeasure (boltzmannLaw q (n + 1)) :=
    P64.isProbabilityMeasure_boltzmannLaw hq (Nat.succ_pos n)
  have hhalf : 1 / 2 < θ := by linarith
  obtain ⟨c', hc', had, _⟩ := P52.exists_admissible_kappaTheta_cell ⟨hhalf, hq.2.2.2.2.1.le⟩
  have ha : cL.IsAdmissible (θ + 3 / 2) := (P66.kappaThetaCell_unique hhalf hL hc').symm ▸ had
  have hp : 1 ≤ θ + 3 / 2 := by linarith
  have hfin : ∀ᵐ w ∂ν, ∀ T : ℝ≥0, {u | ∃ t ≤ T,
      b < cellAt (1 - θ) 1 (ξ w) (ζ w) u t}.Finite := by
    filter_upwards [ae_finite_labels_ever_above hξ (α := 1 - θ) ha zero_le_one
      hb] with w hw T
    exact hw.subset fun u ⟨t, _, ht⟩ => ⟨t, ht.le⟩
  have hY (n : ℕ) : AEPath (boltzmannLaw q (n + 1)) (frozenRankedBallPathAt θ (K (n + 1)) (n + 1)) := by
    apply aePath_frozenRankedBallAt_of_approximants _ θ hp (K (n + 1))
    filter_upwards [P64.ae_finiteDart_perimeter_boltzmannLaw q (n + 1)] with m hm
    let : Finite m.Dart := hm.1
    exact ⟨P63.finite_hasFiniteApproximants m, hm.2⟩
  have H := tendstoInLaw_frozenRankedBallAt_of_finiteBinaryCutoffAtLaws hp b K id hY
    (N6.measurable_cellAt hξ (1 - θ) 1) (ae_of_all _ fun w u t =>
      N26.tendsto_cellAt_nhdsGT (fun v => (hξ.isDriver v).cadlag w) u t)
    hfin (tendsto_ordinary_retainedDepthAt_tail hq hθ K hK) h
  refine Theorem1Node.TendstoInLaw.congr_ae H (fun n => ?_) (ae_of_all _ fun _ => rfl)
  filter_upwards [P64.ae_finiteDart_boltzmannLaw q (n + 1)] with m hm
  let : Finite m.Dart := hm
  funext t
  exact frozenRankAt_eq_cutHoleRank θ (n + 1) (K (n + 1)) _ m

/-- The ordinary binary depth reduction at reciprocal cutoffs. -/
theorem tendstoInLaw_ordinary_cutHole_of_binary_depths
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {cL : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hL : IsKappaThetaCell θ cL) (hξ : IsCellDriving cL ξ ζ ν) (k : ℕ)
    (h : FiniteBinaryCutoffLaws q c γ θ k (boltzmannLaw q) ν id ξ ζ) :
    TendstoInLaw atTop (fun n => boltzmannLaw q (n + 1)) (fun n => cutHolePath θ k (n + 1))
      ν (scaledRetainedCellPath q c γ θ ξ ζ k) :=
  tendstoInLaw_ordinary_cutHoleAt_of_binary_depths hq hθ hL hξ (by positivity : 0 < 1 / ((k : ℝ) + 1))
    (fun ℓ => ℓ / (k + 1)) (Eventually.of_forall fun _ => le_rfl) h

/-- With the ordinary ranked law established, the infinite positive
cutoff follows from its finite-depth laws. -/
theorem tendstoInLaw_infinite_frozenRankedBallAt_of_binary_depths
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {cL : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hL : IsKappaThetaCell θ cL) (hξ : IsCellDriving cL ξ ζ ν)
    (hOrd : TendstoInLaw atTop (boltzmannLaw q) (rankedBallPath θ) ν (rankedCellPath q c γ θ ξ ζ))
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsTiltedLaw (1 - θ) 1 ξ ζ ν (θ + 3 / 2) P)
    (U : ℕ → Measure BMap) (hU : ∀ ℓ, 1 ≤ ℓ → IsInfiniteBoltzmann q ℓ (U ℓ)) {b : ℝ} (hb : 0 < b) (K : ℕ → ℕ) {k : ℕ}
    (hK : ∀ᶠ n in atTop, (n + 1) / (k + 1) ≤ K (n + 1))
    (h : FiniteBinaryCutoffAtLaws q c γ θ b K U P id (fun w => ξ w.1) (fun w => ζ w.1)) :
    TendstoInLaw atTop (fun n => U (n + 1)) (fun n => frozenRankedBallPathAt θ (K (n + 1)) (n + 1))
      P (fun w => scaledRetainedCellPathAt q c γ θ ξ ζ b w.1) := by
  let (n : ℕ) : IsProbabilityMeasure (U (n + 1)) := (hU _ (Nat.succ_pos n)).1
  have hhalf : 1 / 2 < θ := by linarith
  obtain ⟨c', hc', had, _⟩ := P52.exists_admissible_kappaTheta_cell ⟨hhalf, hq.2.2.2.2.1.le⟩
  have ha : cL.IsAdmissible (θ + 3 / 2) := (P66.kappaThetaCell_unique hhalf hL hc').symm ▸ had
  let : IsProbabilityMeasure P :=
    N21.isProbabilityMeasure_of_isTiltedLaw hξ zero_lt_one ⟨ha.2.1.le, ha.2.2.2.1⟩ ha.1 hP
  have hp : 1 ≤ θ + 3 / 2 := by linarith
  have hfin : ∀ᵐ w ∂P, ∀ T : ℝ≥0, {u | ∃ t ≤ T,
      b < cellAt (1 - θ) 1 (ξ w.1) (ζ w.1) u t}.Finite := by
    filter_upwards [ae_upperTilted_finite_labels_above_on_compact ha (by linarith) hξ hP] with w hw T
    exact (hw T _ hb).subset fun u ⟨t, ht, hu⟩ => ⟨t, ht, hu.le⟩
  have hY (n : ℕ) : AEPath (U (n + 1)) (frozenRankedBallPathAt θ (K (n + 1)) (n + 1)) :=
    aePath_frozenRankedBallAt_of_approximants
      ((P63.ae_hasFiniteApproximants (hU _ (Nat.succ_pos n))).and
        (P66.ae_perimeter_infiniteBoltzmann hq layerAlgorithm (Nat.succ_pos n) (hU _ (Nat.succ_pos n))))
      θ hp (K (n + 1))
  exact tendstoInLaw_frozenRankedBallAt_of_finiteBinaryCutoffAtLaws hp b K id hY
    (fun u t => (N6.measurable_cellAt hξ (1 - θ) 1 u t).comp measurable_fst)
    (ae_of_all _ fun w u t => N26.tendsto_cellAt_nhdsGT (fun v => (hξ.isDriver v).cadlag w.1) u t)
    hfin (fun T => tendsto_infinite_retainedDepthAt_tail_of_ordinary hq hθ hL hξ hOrd U hU K hK T) h

/-- The infinite binary depth reduction at reciprocal cutoffs. -/
theorem tendstoInLaw_infinite_frozenRankedBall_of_binary_depths
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {cL : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hL : IsKappaThetaCell θ cL) (hξ : IsCellDriving cL ξ ζ ν)
    (hOrd : TendstoInLaw atTop (boltzmannLaw q) (rankedBallPath θ) ν (rankedCellPath q c γ θ ξ ζ))
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsTiltedLaw (1 - θ) 1 ξ ζ ν (θ + 3 / 2) P)
    (U : ℕ → Measure BMap) (hU : ∀ ℓ, 1 ≤ ℓ → IsInfiniteBoltzmann q ℓ (U ℓ)) (k : ℕ)
    (h : FiniteBinaryCutoffLaws q c γ θ k U P id (fun w => ξ w.1) (fun w => ζ w.1)) :
    TendstoInLaw atTop (fun n => U (n + 1)) (fun n => frozenRankedBallPath θ k (n + 1))
      P (fun w => scaledRetainedCellPath q c γ θ ξ ζ k w.1) :=
  tendstoInLaw_infinite_frozenRankedBallAt_of_binary_depths hq hθ hL hξ hOrd hP U hU (by positivity : 0 < 1 / ((k : ℝ) + 1))
    (fun ℓ => ℓ / (k + 1)) (Eventually.of_forall fun _ => le_rfl) h

/-- The area tilt and pointed depth estimate give the pointed
positive-cutoff law from finite-depth binary convergence. -/
theorem tendstoInLaw_pointed_cutHoleAt_of_binary_depths
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {cL : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hL : IsKappaThetaCell θ cL) (hξ : IsCellDriving cL ξ ζ ν)
    {Ar : Ω → Measure (ℕ → ℕ)}
    (hAr : ∀ᵐ w ∂ν, IsAreaMeasure (1 - θ) 1 (ξ w) (ζ w) (θ + 1 / 2) (Ar w))
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsAreaTiltedLaw 1 ν (θ + 1 / 2) Ar P) {b : ℝ} (hb : 0 < b) (K : ℕ → ℕ) {k : ℕ}
    (hK : ∀ᶠ n in atTop, (n + 1) / (k + 1) ≤ K (n + 1))
    (h : FiniteBinaryCutoffAtLaws q c γ θ b K (pointedBoltzmannLaw q) P PMap.map
      (fun w => ξ w.1) (fun w => ζ w.1)) :
    TendstoInLaw atTop (fun n => pointedBoltzmannLaw q (n + 1))
      (fun n w => cutHolePathAt θ (K (n + 1)) (n + 1) w.map) P (fun w => scaledRetainedCellPathAt q c γ θ ξ ζ b w.1) := by
  let (n : ℕ) : IsProbabilityMeasure (pointedBoltzmannLaw q (n + 1)) :=
    N12.pointedBoltzmannLaw_prob q (Nat.succ_pos n) (P63.partWpt_pos hq (Nat.succ_pos n))
      (lt_top_iff_ne_top.mpr (P63.partWpt_ne_top hq (Nat.succ_pos n)))
  have hhalf : 1 / 2 < θ := by linarith
  obtain ⟨c', hc', had, hlo⟩ := P52.exists_admissible_kappaTheta_cell ⟨hhalf, hq.2.2.2.2.1.le⟩
  have he := P66.kappaThetaCell_unique hhalf hL hc'
  have ha : cL.IsAdmissible (θ + 3 / 2) := he.symm ▸ had
  have hlow : cL.IsLowerRoot (θ + 1 / 2) (θ + 3 / 2) := he.symm ▸ hlo
  let : IsProbabilityMeasure P := by
    constructor
    rw [← Set.univ_prod_univ, hP _ MeasurableSet.univ _ MeasurableSet.univ,
      Measure.restrict_univ, N20.lintegral_area_univ hξ ha hlow zero_lt_one hAr]
    simp
  have hp : 1 ≤ θ + 3 / 2 := by linarith
  have hfin : ∀ᵐ w ∂P, ∀ T : ℝ≥0, {u | ∃ t ≤ T,
      b < cellAt (1 - θ) 1 (ξ w.1) (ζ w.1) u t}.Finite := by
    filter_upwards [ae_areaTilted_finite_labels_ever_above hξ (α := 1 - θ) ha hP
      hb] with w hw T
    exact hw.subset fun u ⟨t, _, ht⟩ => ⟨t, ht.le⟩
  have hY (n : ℕ) : AEPath (pointedBoltzmannLaw q (n + 1))
      (fun w => frozenRankedBallPathAt θ (K (n + 1)) (n + 1) w.map) := by
    refine ⟨fun t => (show Measurable (fun w : PMap => frozenRankedBallPathAt θ (K (n + 1)) (n + 1) w.map t)
      from fun _ _ => trivial).aemeasurable, ae_of_all _ fun w => ?_⟩
    exact K4Clocks.isCadlag_natFloorPath _ (Real.rpow_nonneg (Nat.cast_nonneg (n + 1)) _)
      (fun r => frozenRankAt (θ + 3 / 2) (n + 1) (K (n + 1)) r w.map)
  have H := tendstoInLaw_frozenRankedBallAt_of_finiteBinaryCutoffAtLaws hp b K PMap.map hY
    (fun u t => (N6.measurable_cellAt hξ (1 - θ) 1 u t).comp measurable_fst)
    (ae_of_all _ fun w u t => N26.tendsto_cellAt_nhdsGT (fun v => (hξ.isDriver v).cadlag w.1) u t)
    hfin (tendsto_pointed_retainedDepthAt_tail hq hθ K hK) h
  refine Theorem1Node.TendstoInLaw.congr_ae H (fun n => ?_) (ae_of_all _ fun _ => rfl)
  filter_upwards [ae_pointedBoltzmann_finiteDart q (n + 1)] with w hw
  let : Finite w.map.Dart := hw
  funext t
  exact frozenRankAt_eq_cutHoleRank θ (n + 1) (K (n + 1)) _ w.map

/-- The pointed binary depth reduction at reciprocal cutoffs. -/
theorem tendstoInLaw_pointed_cutHole_of_binary_depths
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {cL : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hL : IsKappaThetaCell θ cL) (hξ : IsCellDriving cL ξ ζ ν)
    {Ar : Ω → Measure (ℕ → ℕ)}
    (hAr : ∀ᵐ w ∂ν, IsAreaMeasure (1 - θ) 1 (ξ w) (ζ w) (θ + 1 / 2) (Ar w))
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsAreaTiltedLaw 1 ν (θ + 1 / 2) Ar P) (k : ℕ)
    (h : FiniteBinaryCutoffLaws q c γ θ k (pointedBoltzmannLaw q) P PMap.map
      (fun w => ξ w.1) (fun w => ζ w.1)) :
    TendstoInLaw atTop (fun n => pointedBoltzmannLaw q (n + 1))
      (fun n w => cutHolePath θ k (n + 1) w.map) P (fun w => scaledRetainedCellPath q c γ θ ξ ζ k w.1) :=
  tendstoInLaw_pointed_cutHoleAt_of_binary_depths hq hθ hL hξ hAr hP (by positivity : 0 < 1 / ((k : ℝ) + 1))
    (fun ℓ => ℓ / (k + 1)) (Eventually.of_forall fun _ => le_rfl) h

/-- The outstanding finite-depth laws with the actual retained
birth readout. The infinite clause can use the already assembled
ordinary ranked limit. -/
structure FiniteBinaryDepthLaws {Ω : Type} [MeasurableSpace Ω]
    (q : ℕ → NNReal) (c γ θ : ℝ) (ν : Measure Ω)
    (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞) : Prop where
  ordinary : ∀ k > 0, FiniteBinaryCutoffLaws q c γ θ k (boltzmannLaw q) ν id ξ ζ
  infinite : TendstoInLaw atTop (boltzmannLaw q) (rankedBallPath θ) ν (rankedCellPath q c γ θ ξ ζ) →
    ∀ (P : Measure (Ω × (ℕ → ℕ))), IsTiltedLaw (1 - θ) 1 ξ ζ ν (θ + 3 / 2) P →
    ∀ U : ℕ → Measure BMap, (∀ ℓ, 1 ≤ ℓ → IsInfiniteBoltzmann q ℓ (U ℓ)) →
      ∀ k > 0, FiniteBinaryCutoffLaws q c γ θ k U P id (fun w => ξ w.1) (fun w => ζ w.1)
  pointed : ∀ Ar : Ω → Measure (ℕ → ℕ),
    (∀ᵐ w ∂ν, IsAreaMeasure (1 - θ) 1 (ξ w) (ζ w) (θ + 1 / 2) (Ar w)) →
    ∀ (P : Measure (Ω × (ℕ → ℕ))), IsAreaTiltedLaw 1 ν (θ + 1 / 2) Ar P →
      ∀ k > 0, FiniteBinaryCutoffLaws q c γ θ k (pointedBoltzmannLaw q) P PMap.map
        (fun w => ξ w.1) (fun w => ζ w.1)

/-- Assemble the three positive-cutoff laws from the finite-depth
couplings, in the order needed by the infinite depth transfer. -/
theorem FiniteBinaryDepthLaws.toRetainedCutoffLaws (h66 : Proposition6_6)
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {cL : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hL : IsKappaThetaCell θ cL) (hξ : IsCellDriving cL ξ ζ ν)
    (H : FiniteBinaryDepthLaws q c γ θ ν ξ ζ) :
    RetainedCutoffLaws q c γ θ ν ξ ζ := by
  let : IsProbabilityMeasure ν := (hξ.isDriver []).isProbabilityMeasure
  have hord (k : ℕ) (hk : 0 < k) := tendstoInLaw_ordinary_cutHole_of_binary_depths hq hθ hL hξ k
    (H.ordinary k hk)
  have hX := aePath_ordinary_rankedCell_of_proposition6_6 h66 hq hθ hL hξ
  have hcut : ∀ k, TendstoInLaw atTop (fun n => boltzmannLaw q (n + 1))
      (fun n => cutHolePath θ k (n + 1)) ν (scaledRetainedCellPath q c γ θ ξ ζ k) :=
    fun k => match k with
      | 0 => (retainedCutoffLaws_at_root_cutoff h66 hq hθ hL hξ).1
      | k + 1 => hord _ (Nat.succ_pos k)
  obtain ⟨X, hXcut, hTail⟩ : HasRankedCutoffLimit (boltzmannLaw q) ν (cutHolePath θ)
      (rankedCellPath q c γ θ ξ ζ) :=
    hasRankedCutoffLimit_of_retained hq hX hcut
      (ae_tendstoUniformlyOn_ordinary_rankedRetainedCellPath hq hL hξ tendsto_one_div_add_atTop_nhds_zero_nat)
  have hOrd := tendstoInLaw_ordinary_rankedBall_of_cutoffs hq (T68W.ae_cutoff_firstHalt_exploredPath q) hX hXcut hTail
  refine ⟨hord, ?_, ?_⟩
  · intro P hP U hU k hk
    exact tendstoInLaw_infinite_frozenRankedBall_of_binary_depths hq hθ hL hξ hOrd hP U hU k
      (H.infinite hOrd P hP U hU k hk)
  · intro Ar hAr P hP k hk
    exact tendstoInLaw_pointed_cutHole_of_binary_depths hq hθ hL hξ hAr hP k
      (H.pointed Ar hAr P hP k hk)

/-- Theorem 6.8 follows from the one-branch laws and convergence of the
actual binary-coordinate observations at every finite retained depth. -/
theorem theorem6_8_of_proposition6_6_of_finite_binary_depth_laws (h66 : Proposition6_6)
    (hdepth : ∀ (q : ℕ → NNReal) (c γ θ : ℝ), IsWeightClass q c γ θ → 1 < θ →
      ∀ cL : Characteristics, IsKappaThetaCell θ cL →
      ∀ (Ω : Type) [MeasurableSpace Ω] (ν : Measure Ω) (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞),
        IsCellDriving cL ξ ζ ν → RankedBranchLimits q c γ θ ν ξ ζ →
          FiniteBinaryDepthLaws q c γ θ ν ξ ζ) :
    Theorem6_8 :=
  theorem6_8_of_proposition6_6_of_retained_cutoff_laws h66
    (fun q c γ θ hq hθ cL hL Ω mΩ ν ξ ζ hξ H =>
      (@hdepth q c γ θ hq hθ cL hL Ω mΩ ν ξ ζ hξ H).toRetainedCutoffLaws h66 hq hθ hL hξ)

/-- For the finite-depth binary observations, a sequence of coupled
laws of encoded paths gives the needed finite-depth law. -/
theorem finiteBinaryCutoffLaws_of_sequential_observations
    {W W' : Type} [MeasurableSpace W] [MeasurableSpace W']
    (q : ℕ → NNReal) (c γ θ : ℝ) (k : ℕ) {μ : ℕ → Measure W} {ν : Measure W'}
    [∀ n, IsProbabilityMeasure (μ (n + 1))] [IsProbabilityMeasure ν]
    (m : W → BMap) (ξ : W' → Ulam → Path) (ζ : W' → Ulam → ℝ≥0∞)
    (hY : ∀ D n, AEPath (μ (n + 1))
      (fun w t (a : cutoffAddresses D) => retainedLabelPath θ k (n + 1) (m w) t a.val))
    (hZ : ∀ D, AEPath ν
      (fun w t (a : cutoffAddresses D) => scaledCellBinaryReadout q c γ θ ξ ζ k w t a.val))
    (h : ∀ D : ℕ, SequentialLawCoupling
      (fun n => (jointLaw (μ (n + 1))
        (fun w t (a : cutoffAddresses D) => retainedLabelPath θ k (n + 1) (m w) t a.val)
        (fun _ => ()) : Measure (CadlagPath (cutoffAddresses D → ℝ) × Unit)))
      (jointLaw ν (fun w t (a : cutoffAddresses D) => scaledCellBinaryReadout q c γ θ ξ ζ k w t a.val)
        (fun _ => ()) : Measure (CadlagPath (cutoffAddresses D → ℝ) × Unit))) :
    FiniteBinaryCutoffLaws q c γ θ k μ ν m ξ ζ :=
  fun D => (tendstoInLawJoint_of_sequentialLawCoupling (hY D) (hZ D)
    (fun _ => aemeasurable_const) aemeasurable_const (h D)).tendstoInLaw

/-- Finite-depth coordinates of the continuous binary readout are
càdlàg on the rescaled height axis. -/
theorem isCadlag_scaledCellBinaryReadout_finite {W : Type*} (q : ℕ → NNReal) (c γ θ : ℝ)
    (ξ : W → Ulam → Path) (ζ : W → Ulam → ℝ≥0∞) (k D : ℕ) (w : W)
    (hξ : ∀ u, IsCadlag (ξ w u))
    (hC : ∀ u, IsCadlag (cellAt (1 - θ) 1 (ξ w) (ζ w) u))
    (hF : ∀ T : ℝ≥0, {u | ∃ t ≤ T, 1 / ((k : ℝ) + 1) < cellAt (1 - θ) 1 (ξ w) (ζ w) u t}.Finite) :
    IsCadlag (fun t (a : cutoffAddresses D) => scaledCellBinaryReadout q c γ θ ξ ζ k w t a.val) := by
  let v := Real.toNNReal (2 * cq c θ / aq q γ)
  have he (t : ℝ≥0) : Real.toNNReal ((2 * cq c θ / aq q γ) * t) = v * t := by
    simpa [v, mul_comm] using
      (Real.toNNReal_mul (p := (t : ℝ)) (q := 2 * cq c θ / aq q γ) (NNReal.coe_nonneg t))
  have H (a : cutoffAddresses D) :
      IsCadlag (fun t => scaledCellBinaryReadout q c γ θ ξ ζ k w t a.val) := by
    simp_rw [scaledCellBinaryReadout, scaledCellBinaryReadoutAt, he]
    exact isCadlag_mul_time (isCadlag_cellBinaryReadout hξ hC (fun T => finite_retainedBirths (hF T)) _) v
  constructor
  · intro t
    exact continuousWithinAt_pi.mpr fun a => (H a).isRightContinuous t
  · intro t
    exact ⟨fun a => Function.leftLim (fun s => scaledCellBinaryReadout q c γ θ ξ ζ k w s a.val) t,
      tendsto_pi_nhds.mpr fun a => (H a).tendsto_nhdsLT_leftLim t⟩

end GrowthFragmentationMartingales.T68R
