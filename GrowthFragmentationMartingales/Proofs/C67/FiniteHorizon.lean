/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Weights.Nondegenerate
public import Mathlib.MeasureTheory.Measure.Continuity
public import PlanarMapsGrowthFragmentations.Paths.LawRepresentation
public import PlanarMapsGrowthFragmentations.Paths.RankedJumps
public import Mathlib.Topology.Sequences

@[expose] public section

open Filter MeasureTheory Set Topology PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.C67

/-- A common time change aligns every fixed positive live drop under local
Skorokhod convergence. -/
theorem exists_align_live_drops {f : ℕ → Path} {g : Path}
    (hf : ∀ n, IsCadlag (f n)) (hg : IsCadlag g) (h : J1Tendsto f g) :
    ∃ c : ℕ → ℝ≥0 ≃o ℝ≥0, ∀ t : ℝ≥0, 0 < negJump g t →
      Tendsto (fun n => c n t) atTop (𝓝 t) ∧
        Tendsto (fun n => negJump (f n) (c n t)) atTop (𝓝 (negJump g t)) := by
  obtain ⟨c, hc, hfg⟩ := h
  refine ⟨c, fun t ht => ⟨hc.tendsto_at t, ?_⟩⟩
  have htpos : 0 < g t ∧ g t < Function.leftLim g t := by
    by_contra hn
    simp [negJump, hn] at ht
  have hv := (hfg t).tendsto_at (mem_Iic.mpr le_rfl)
  have hdrop : Tendsto (fun n => Function.leftLim (f n) (c n t) - f n (c n t)) atTop
      (𝓝 (Function.leftLim g t - g t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hfg t) (ε / 3) (by linarith)] with n hn
    have hh := K11RankedJumps.aligned_drop_dist_le (hf n) hg (c n) le_rfl
      (ε := ε / 3) (fun s hs => by simpa only [dist_comm] using (hn s hs).le)
    rw [Real.dist_eq]
    exact hh.trans_lt (by linarith)
  have hpos := hv.eventually (Ioi_mem_nhds htpos.1)
  have hdiff := hdrop.eventually (Ioi_mem_nhds (sub_pos.mpr htpos.2))
  rw [negJump, ite_eq_left htpos]
  apply hdrop.congr'
  filter_upwards [hpos, hdiff] with n hn hd
  rw [negJump, ite_eq_left ⟨hn, sub_pos.mp hd⟩]

/-- Every finite list of distinct large live drops before an open time
horizon persists under local Skorokhod convergence. -/
def liveDropEvent {k : ℕ} (T : ℝ≥0) (a : Fin k → ℝ) : Set (CadlagPath ℝ) :=
  {f | ∃ t : Fin k → ℝ≥0, Function.Injective t ∧
    ∀ i, t i < T ∧ a i < negJump f (t i)}

theorem isOpen_liveDropEvent {k : ℕ} (T : ℝ≥0) {a : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i) :
    IsOpen (liveDropEvent T a) := by
  apply isClosed_compl_iff.mp
  apply IsSeqClosed.isClosed
  intro f g hnot ht hg
  obtain ⟨t, hti, htg⟩ := hg
  obtain ⟨c, hc⟩ := exists_align_live_drops (fun n => (f n).isCadlag) g.isCadlag
    (CadlagPath.tendsto_nhds_iff_j1Tendsto.mp ht)
  have hev : ∀ᶠ n in atTop, ∀ i, c n (t i) < T ∧ a i < negJump (f n) (c n (t i)) := by
    apply eventually_all.mpr
    intro i
    obtain ⟨h₁, h₂⟩ := hc (t i) ((ha i).trans_lt (htg i).2)
    exact (h₁.eventually (Iio_mem_nhds (htg i).1)).and
      (h₂.eventually (Ioi_mem_nhds (htg i).2))
  obtain ⟨n, hn⟩ := hev.exists
  exact hnot n ⟨c n ∘ t, (c n).injective.comp hti, hn⟩

private theorem jointLaw_apply_dropEvent {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → Path) (hf : AEPath μ f)
    {G : Set (CadlagPath ℝ)} (hG : MeasurableSet G) :
    (jointLaw μ f (fun _ => ()) : Measure (CadlagPath ℝ × Unit)) (Prod.fst ⁻¹' G) =
      μ ((CadlagPath.ofFun ∘ f) ⁻¹' G) := by
  rw [toMeasure_jointLaw, Measure.map_apply_of_aemeasurable
    (hf.aemeasurable_pairPath aemeasurable_const) (measurable_fst hG)]
  rfl

/-- Local perimeter convergence gives a lower bound on the probability of
finitely many distinct live drops meeting strict size thresholds. -/
theorem liveDropEvent_le_liminf_of_tendstoInLaw
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {f : ∀ n, Ω n → Path} {g : Ω' → Path} (h : TendstoInLaw atTop μ f ν g)
    {k : ℕ} (T : ℝ≥0) {a : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ν ((CadlagPath.ofFun ∘ g) ⁻¹' liveDropEvent T a) ≤
      liminf (fun n => μ n ((CadlagPath.ofFun ∘ f n) ⁻¹' liveDropEvent T a)) atTop := by
  let G := liveDropEvent T a
  have hG : IsOpen G := isOpen_liveDropEvent T ha
  have ht := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto_jointLaw
      (hG.preimage (continuous_fst (Y := Unit)))
  simpa only [jointLaw_apply_dropEvent ν g h.aePath_limit hG.measurableSet,
    fun n => jointLaw_apply_dropEvent (μ n) (f n) (h.aePath n) hG.measurableSet] using ht

/-- Skorokhod coupling of the perimeter observations, with a common clock
aligning every positive live drop in the limit on almost every coupled path. -/
theorem exists_perimeter_coupling_align_live_drops
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {f : ∀ n, Ω n → Path} {g : Ω' → Path} (h : TendstoInLaw atTop μ f ν g) :
    ∃ (F : ℕ → unitInterval → CadlagPath ℝ) (G : unitInterval → CadlagPath ℝ),
      (∀ n, Measurable (F n)) ∧ Measurable G ∧
      (∀ n, (volume : Measure unitInterval).map (F n) = (μ n).map (CadlagPath.ofFun ∘ f n)) ∧
      (volume : Measure unitInterval).map G = ν.map (CadlagPath.ofFun ∘ g) ∧
      ∀ᵐ w ∂(volume : Measure unitInterval),
        ∃ c : ℕ → ℝ≥0 ≃o ℝ≥0, ∀ t : ℝ≥0, 0 < negJump (G w) t →
          Tendsto (fun n => c n t) atTop (𝓝 t) ∧
          Tendsto (fun n => negJump (F n w) (c n t)) atTop (𝓝 (negJump (G w) t)) := by
  obtain ⟨F, S, G, R, hF, hS, hG, hR, hFlaw, hGlaw, hconv⟩ :=
    TendstoInLawJoint.exists_representation h
  refine ⟨F, G, hF, hG, ?_, ?_, ?_⟩
  · intro n
    have hl := congrArg (Measure.map Prod.fst) (hFlaw n)
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      ((hF n).prodMk (hS n)).aemeasurable,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
        ((h.aePath n).aemeasurable_pairPath aemeasurable_const)] at hl
    exact hl
  · have hl := congrArg (Measure.map Prod.fst) hGlaw
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      (hG.prodMk hR).aemeasurable, AEMeasurable.map_map_of_aemeasurable
        measurable_fst.aemeasurable (h.aePath_limit.aemeasurable_pairPath aemeasurable_const)] at hl
    exact hl
  · filter_upwards [hconv] with w hw
    exact exists_align_live_drops (fun n => (F n w).isCadlag) (G w).isCadlag hw.1

/-- The locally largest perimeter limit of Proposition 6.6 yields the finite
live-drop estimate at strictly positive starting perimeters. -/
theorem largest_liveDropEvent_le_liminf (h66 : Proposition6_6)
    {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ + 3 / 2)) (hm : cm.IsShiftOf cL (θ + 1 / 2))
    (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive)
    {Ω Ωp Ωm : Type} [MeasurableSpace Ω] [MeasurableSpace Ωp] [MeasurableSpace Ωm]
    {μ : Measure Ω} {μp : Measure Ωp} {μm : Measure Ωm}
    {ξ : Ω → Path} {ηp : Ωp → Path} {ηm : Ωm → Path}
    {ζ : Ω → ℝ≥0∞} {ζp : Ωp → ℝ≥0∞} {ζm : Ωm → ℝ≥0∞}
    (hξ : IsDriver cL ξ ζ μ) (hηp : IsDriver cp ηp ζp μp) (hηm : IsDriver cm ηm ζm μm)
    {k : ℕ} (T : ℝ≥0) {a : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i) :
    let limit (w : Ω) : Path :=
      fun t => cellProcess (-θ) 1 (ξ w) (ζ w) (Real.toNNReal (cq c θ * t))
    let perimeter (n : ℕ) (m : BMap) : Path :=
      fun t => (A.perimLargest m ⌊((n + 1 : ℕ) : ℝ) ^ θ * t⌋₊ : ℝ) / (n + 1 : ℕ)
    μ ((CadlagPath.ofFun ∘ limit) ⁻¹' liveDropEvent T a) ≤
      liminf (fun n => boltzmannLaw q (n + 1)
        ((CadlagPath.ofFun ∘ perimeter n) ⁻¹' liveDropEvent T a)) atTop := by
  let := hξ.isProbabilityMeasure
  let (n : ℕ) : IsProbabilityMeasure (boltzmannLaw q (n + 1)) :=
    (N12.weightClassNondegenerate_proof q c γ θ hq (n + 1) (Nat.succ_pos n)).2.2.2.1
  have hh := (h66 q c γ θ hq cL hL cp cm hp hm A hA Ω μ ξ ζ hξ
    Ωp μp ηp ζp hηp Ωm μm ηm ζm hηm).2.1
  exact liveDropEvent_le_liminf_of_tendstoInLaw
    (TendstoInLawJoint.comp_tendsto hh (tendsto_add_atTop_nat 1)) T ha

/-- A common upper bound for the tails of finite nonnegative subsums also
bounds the tails of the full sum. -/
theorem measure_tsum_tail_le_of_finset {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (V : Ω → ℕ → ℝ≥0∞) (r b : ℝ≥0∞)
    (h : ∀ F : Finset ℕ, μ {w | r < ∑ j ∈ F, V w j} ≤ b) :
    μ {w | r < ∑' j, V w j} ≤ b := by
  let E (k : ℕ) : Set Ω := {w | r < ∑ j ∈ Finset.range k, V w j}
  have hm : Monotone E := by
    intro k l hkl w hw
    change r < ∑ j ∈ Finset.range k, V w j at hw
    change r < ∑ j ∈ Finset.range l, V w j
    exact lt_of_lt_of_le hw <| Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr hkl) (fun _ _ _ => zero_le)
  have he : {w | r < ∑' j, V w j} = ⋃ k, E k := by
    ext w
    simp only [mem_ofPred_eq, ENNReal.tsum_eq_iSup_nat, lt_iSup_iff, mem_iUnion, E]
  rw [he, hm.measure_iUnion]
  exact iSup_le (fun k => h (Finset.range k))

end GrowthFragmentationMartingales.C67
