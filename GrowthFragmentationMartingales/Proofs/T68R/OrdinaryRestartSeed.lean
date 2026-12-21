/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.OrdinaryInputCoupling
public import GrowthFragmentationMartingales.Proofs.T68W.DaughterPathLaw
public import GrowthFragmentationMartingales.Proofs.T68R.RetainedSplitStop
public import GrowthFragmentationMartingales.Statements.Section6

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations K4InverseSampling
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

open T68

/-- Substitution of diverging perimeter indices preserves convergence,
even if the indices are selected by the previous history. -/
theorem j1Tendsto_comp_perimeter {E : Type*} [PseudoMetricSpace E]
    {f : ℕ → ℝ≥0 → E} {g : ℝ≥0 → E} (h : J1Tendsto f g)
    {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) :
    J1Tendsto (fun n => f (p n)) g := by
  obtain ⟨clock, hc, hfg⟩ := h
  refine ⟨fun n => clock (p n), ?_, fun T => ?_⟩
  · rw [Metric.tendstoUniformly_iff] at hc ⊢
    exact fun ε hε => hp.eventually (hc ε hε)
  · have H := hfg T
    rw [Metric.tendstoUniformlyOn_iff] at H ⊢
    exact fun ε hε => hp.eventually (H ε hε)

/-- Every positive integer perimeter uses the same sampling space.
The exceptional null set is fixed before a random diverging perimeter
sequence is substituted. The sample retains the full ordinary map. -/
theorem exists_ordinary_restart_seed
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {X : Ω → Path} (a : ℕ → ℝ≥0)
    (h : TendstoInLaw atTop (boltzmannLaw q)
      (fun p u => meshPath (a p) (fun i => (layerAlgorithm.perimLargest u i : ℝ) / p)) ν X) :
    ∃ σ : Measure (unitInterval × Ω), IsProbabilityMeasure σ ∧ MeasurePreserving Prod.snd σ ν ∧
      ∃ V : ℕ → unitInterval × Ω → BMap,
        (∀ p, Measurable (V p)) ∧ (∀ p > 0, σ.map (V p) = boltzmannLaw q p) ∧
        ∀ᵐ w ∂σ, ∀ {p : ℕ → ℕ}, Tendsto p atTop atTop →
          J1Tendsto (fun n => meshPath (a (p n))
            (fun i => (layerAlgorithm.perimLargest (V (p n) w) i : ℝ) / p n)) (X w.2) := by
  have H := h.comp_tendsto (tendsto_add_atTop_nat 1)
  obtain ⟨σ, hσ, hproj, m, hm, hlaw, hlim⟩ :=
    exists_ordinary_input_coupling hq (fun n => n + 1) (fun n => Nat.succ_pos n) (fun n => a (n + 1)) H
  let V (p : ℕ) := m (p - 1)
  have he (p : ℕ) (hp : 0 < p) : p - 1 + 1 = p := by omega
  refine ⟨σ, hσ, hproj, V, fun p => hm (p - 1), fun p hp => ?_, ?_⟩
  · rw [show V p = m (p - 1) from rfl, hlaw, he p hp]
  · filter_upwards [hlim] with w hw p hp
    have hp' : Tendsto (fun n => p n - 1) atTop atTop := by
      apply tendsto_atTop.mpr
      intro N
      filter_upwards [hp.eventually_ge_atTop (N + 1)] with n hn
      omega
    obtain ⟨clock, hc, hfg⟩ := j1Tendsto_comp_perimeter hw hp'
    refine ⟨clock, hc, fun T => ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hp.eventually_gt_atTop 0, Metric.tendstoUniformlyOn_iff.mp (hfg T) ε hε]
      with n hn H t ht
    simpa only [he (p n) hn, V] using H t ht

/-- The synchronized ordinary restart seed from the peeling-time
clause of Proposition 6.6. -/
theorem exists_ordinary_restart_seed_of_proposition6_6
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hup : cp.IsShiftOf cL (θ + 3 / 2)) (hdown : cm.IsShiftOf cL (θ + 1 / 2))
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {ν : Measure Ω} {X : Ω → Path} {ζ : Ω → ℝ≥0∞} (hX : IsDriver cL X ζ ν)
    {Ωp : Type} [MeasurableSpace Ωp] {νp : Measure Ωp} {Xp : Ωp → Path} {ζp : Ωp → ℝ≥0∞}
    (hXp : IsDriver cp Xp ζp νp)
    {Ωm : Type} [MeasurableSpace Ωm] {νm : Measure Ωm} {Xm : Ωm → Path} {ζm : Ωm → ℝ≥0∞}
    (hXm : IsDriver cm Xm ζm νm) :
    let a (p : ℕ) := ((p : ℝ) ^ θ).toNNReal
    ∃ σ : Measure (unitInterval × Ω), IsProbabilityMeasure σ ∧ MeasurePreserving Prod.snd σ ν ∧
      ∃ V : ℕ → unitInterval × Ω → BMap,
        (∀ p, Measurable (V p)) ∧ (∀ p > 0, σ.map (V p) = boltzmannLaw q p) ∧
        ∀ᵐ w ∂σ, ∀ {p : ℕ → ℕ}, Tendsto p atTop atTop →
          J1Tendsto (fun n => meshPath (a (p n))
            (fun i => (layerAlgorithm.perimLargest (V (p n) w) i : ℝ) / p n))
            (fun t => cellProcess (-θ) 1 (X w.2) (ζ w.2) (Real.toNNReal (cq c θ * t))) := by
  let : IsProbabilityMeasure ν := hX.isProbabilityMeasure
  refine exists_ordinary_restart_seed hq (ν := ν)
    (X := fun w t => cellProcess (-θ) 1 (X w) (ζ w) (Real.toNNReal (cq c θ * t)))
    (fun p => ((p : ℝ) ^ θ).toNNReal) ?_
  have h := (h66 q c γ θ hq cL hL cp cm hup hdown layerAlgorithm
    layerAlgorithm_exhaustive Ω ν X ζ hX Ωp νp Xp ζp hXp Ωm νm Xm ζm hXm).2.1
  have he (p : ℕ) (u : BMap) (t : ℝ≥0) :
      meshPath (((p : ℝ) ^ θ).toNNReal) (fun i => (layerAlgorithm.perimLargest u i : ℝ) / p) t =
        (layerAlgorithm.perimLargest u ⌊(p : ℝ) ^ θ * (t : ℝ)⌋₊ : ℝ) / p := by
    change (layerAlgorithm.perimLargest u
      ⌊(((((p : ℝ) ^ θ).toNNReal) * t : ℝ≥0) : ℝ)⌋₊ : ℝ) / p = _
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  change TendstoInLaw atTop (boltzmannLaw q)
    (fun p u => meshPath (((p : ℝ) ^ θ).toNNReal) (fun i => (layerAlgorithm.perimLargest u i : ℝ) / p))
    ν (fun w t => cellProcess (-θ) 1 (X w) (ζ w) (Real.toNNReal (cq c θ * t)))
  have hFun : (fun (p : ℕ) (u : BMap) => meshPath (((p : ℝ) ^ θ).toNNReal)
      (fun i => (layerAlgorithm.perimLargest u i : ℝ) / p)) =
      (fun (p : ℕ) u (t : ℝ≥0) => (layerAlgorithm.perimLargest u ⌊(p : ℝ) ^ θ * (t : ℝ)⌋₊ : ℝ) / p) :=
    funext fun p => funext fun u => funext fun t => he p u t
  rw [hFun]
  exact h

/-- A seed sampled at the recorded birth perimeter has the exact
conditional daughter path law of the actual birth history. -/
theorem ordinary_restartSeed_daughterPerim_law
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {Ω : Type*} [MeasurableSpace Ω] {σ : Measure Ω}
    {V : ℕ → Ω → BMap} (hV : ∀ p, Measurable (V p))
    (hlaw : ∀ p > 0, σ.map (V p) = boltzmannLaw q p)
    {m : BMap} [Finite m.Dart] {ℓ birth slot : ℕ} (hℓ : 0 < ℓ)
    (hmass : boltzmannLaw q ℓ {u | (layerAlgorithm.explore m birth).Same
      (layerAlgorithm.explore u birth)} ≠ 0)
    (hp : 0 < T68W.daughterHalfPerim m birth slot 0) :
    let p := T68W.daughterHalfPerim m birth slot 0
    σ.map (fun w i => layerAlgorithm.perimLargest (V p w) i) =
      (T68W.daughterConditionalLaw q ℓ m birth).map (fun u i => T68W.daughterPerim u birth slot i) := by
  intro p
  have H := T68W.daughterConditionalLaw_map_perim hq hℓ hmass hp
  have hm : AEMeasurable (fun u i => layerAlgorithm.perimLargest u i) (boltzmannLaw q p) :=
    aemeasurable_pi_iff.mpr (P66.aemeasurable_perimLargest layerAlgorithm_exhaustive p)
  rw [H]
  have he := AEMeasurable.map_map_of_aemeasurable
    (show AEMeasurable (fun u i => layerAlgorithm.perimLargest u i) (σ.map (V p)) from (hlaw p hp).symm ▸ hm)
    ((hV p).aemeasurable : AEMeasurable (V p) σ)
  rw [hlaw p hp] at he
  exact he.symm

/-- At every retained positive cutoff the selected child starts at a
diverging perimeter. The assertion holds before introducing the
seed for the restarted path. -/
theorem tendsto_perimeter_of_retained_fraction {ℓ p : ℕ → ℕ}
    (hℓ : Tendsto ℓ atTop atTop) {b : ℝ} (hb : 0 < b)
    (h : ∀ᶠ n in atTop, ⌊b * (ℓ n : ℝ)⌋₊ < p n) :
    Tendsto p atTop atTop := by
  have H : Tendsto (fun n => b * (ℓ n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hℓ).const_mul_atTop hb
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [h, H.eventually_ge_atTop (k : ℝ)] with n hn hk
  exact (Nat.le_floor hk).trans hn.le

/-- The selected retained slot records the birth half-perimeter
used by the restart kernel. -/
theorem cutoff_lt_daughterHalfPerim_of_retainedSplitSlot
    {m : BMap} {cutoff birth slot : ℕ} {a : List Bool} {bit : Bool}
    (h : RetainedSplitSlot layerAlgorithm cutoff a bit m birth slot) :
    cutoff < T68W.daughterHalfPerim m birth slot 0 := by
  obtain ⟨hl, he⟩ := retainedSlotAddress_spec h.2
  let L := retainedAddresses layerAlgorithm m cutoff birth
  have H : (L[slot].1, some (a ++ [bit])) ∈ L := by
    change L[slot].2 = some (a ++ [bit]) at he
    rw [← he, Prod.mk.eta]
    exact List.getElem_mem hl
  have hcut := cutoff_lt_of_mem_retainedAddresses layerAlgorithm m cutoff birth H
  have hholes := retainedAddresses_map_fst layerAlgorithm m cutoff birth
  have hslot : (layerAlgorithm.explore m birth).holes[slot]? = some L[slot].1 := by
    rw [← hholes, List.getElem?_map, List.getElem?_eq_getElem hl]
    rfl
  simpa only [T68W.daughterHalfPerim, T68W.daughterAt, hslot, Option.map_some, Option.getD_some] using hcut

/-- At a positive cutoff, the perimeters in any sequence of selected
retained slots diverge as the initial perimeters diverge. -/
theorem tendsto_retainedSplitSlot_daughterHalfPerim
    {ℓ birth slot : ℕ → ℕ} {m : ℕ → BMap} (hℓ : Tendsto ℓ atTop atTop)
    {b : ℝ} (hb : 0 < b) {a : List Bool} {bit : Bool}
    (h : ∀ᶠ n in atTop, RetainedSplitSlot layerAlgorithm ⌊b * (ℓ n : ℝ)⌋₊ a bit (m n) (birth n) (slot n)) :
    Tendsto (fun n => T68W.daughterHalfPerim (m n) (birth n) (slot n) 0) atTop atTop :=
  tendsto_perimeter_of_retained_fraction hℓ hb (h.mono fun _ hn =>
    cutoff_lt_daughterHalfPerim_of_retainedSplitSlot hn)

end GrowthFragmentationMartingales.T68R
