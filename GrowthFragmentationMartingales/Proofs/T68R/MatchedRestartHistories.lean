/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.RetainedPrefixError
public import GrowthFragmentationMartingales.Proofs.T68R.SiblingAmbientLaw
public import GrowthFragmentationMartingales.Proofs.T68R.RandomRestartClock

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

open T68 T68W

/-- The window of own peels used to control the incomplete layer.
This test also detects death within the window, whether or not a
uniform live slot is reached. -/
@[expose] def DaughterWindowBad (u : BMap) (birth slot : ℕ) (s : ℝ) : Prop :=
  let p := daughterHalfPerim u birth slot 0
  (∃ i ≤ 2 * p, s ≤ |(daughterPerim u birth slot i : ℝ) - p|) ∨
    ∃ i < 2 * p, s ≤ (daughterPerim u birth slot i : ℝ) - daughterPerim u birth slot (i + 1)

theorem tendsto_ordinary_retainedSplit_window_error_at_perimeters
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) (K : ℕ → ℕ) (a : List Bool) (bit : Bool)
    {ε M δ : ℝ} (hε : 0 < ε) (hM : 0 < M) (hδ : 0 < δ) :
    Tendsto (fun n => boltzmannLaw q (p n) {u | ∃ t j,
      RetainedSplitSlot layerAlgorithm (K n) a bit u (t + 1) j ∧
      ε * p n ≤ daughterHalfPerim u (t + 1) j 0 ∧
      (daughterHalfPerim u (t + 1) j 0 : ℝ) ≤ M * p n ∧
      DaughterWindowBad u (t + 1) j (δ * p n)}) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ h => (not_lt_of_ge bot_le h).elim, fun η hη => ?_⟩
  obtain ⟨ρ, hρ, hρη⟩ := exists_between hη
  filter_upwards [hp.eventually (eventually_gt_atTop (0 : ℕ)),
    hp.eventually (eventually_ordinary_daughter_absolute_window hq hθ hε hM hδ hρ)] with n hℓ h
  let ℓ := p n
  refine (measure_ordinary_at_history_stop_le hq hℓ
    (isHistoryStop_retainedSplitSlot layerAlgorithm (K n) a bit)
      (fun u t j => DaughterWindowBad u (t + 1) j (δ * ℓ)) ?_).trans_lt hρη
  intro m _ t j hmass hlo hhi
  have he : {u | DaughterWindowBad u (t + 1) j (δ * ℓ)} ∩
      {u | (layerAlgorithm.explore m (t + 1)).Same (layerAlgorithm.explore u (t + 1))} ⊆
      {u | (∃ i ≤ 2 * daughterHalfPerim m (t + 1) j 0, δ * ℓ ≤
          |(daughterPerim u (t + 1) j i : ℝ) - daughterHalfPerim m (t + 1) j 0|) ∨
        ∃ i < 2 * daughterHalfPerim m (t + 1) j 0, δ * ℓ ≤
          (daughterPerim u (t + 1) j i : ℝ) - daughterPerim u (t + 1) j (i + 1)} := by
    rintro u ⟨hu, f, hf⟩
    have H := daughterAt_map (birth := t + 1) (slot := j) (k := 0)
      (by omega : t + 1 + 0 ≤ t + 1) hf
    have hp : daughterHalfPerim u (t + 1) j 0 = daughterHalfPerim m (t + 1) j 0 := by
      simp only [daughterHalfPerim, H, Option.map_map, Function.comp_def, List.length_map]
    simpa only [mem_ofPred_eq, DaughterWindowBad, hp] using hu
  let A := {u | (layerAlgorithm.explore m (t + 1)).Same (layerAlgorithm.explore u (t + 1))}
  have hA : MeasurableSet A := by
    obtain ⟨r, hr⟩ := exploreEvent_ball_invariant layerAlgorithm m (t + 1)
    exact measurableSet_of_ball_invariant r hr
  have hsub {T T' : Set BMap} (hle : T ∩ A ⊆ T') :
      daughterConditionalLaw q ℓ m (t + 1) T ≤ daughterConditionalLaw q ℓ m (t + 1) T' := by
    change ((boltzmannLaw q ℓ A)⁻¹ • (boltzmannLaw q ℓ).restrict A) T ≤ _
    rw [Measure.smul_apply, Measure.restrict_apply' hA]
    change _ ≤ ((boltzmannLaw q ℓ A)⁻¹ • (boltzmannLaw q ℓ).restrict A) T'
    rw [Measure.smul_apply, Measure.restrict_apply' hA]
    have hμ : boltzmannLaw q ℓ (T ∩ A) ≤ boltzmannLaw q ℓ (T' ∩ A) :=
      measure_mono fun u hu => ⟨hle hu, hu.2⟩
    exact mul_le_mul_of_nonneg_left hμ zero_le
  exact (hsub he).trans (h (m := m) (birth := t + 1) (slot := j) hmass hlo hhi).le

theorem tendsto_ordinary_retainedSplit_window_error
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    (K : ℕ → ℕ) (a : List Bool) (bit : Bool)
    {ε M δ : ℝ} (hε : 0 < ε) (hM : 0 < M) (hδ : 0 < δ) :
    Tendsto (fun ℓ => boltzmannLaw q ℓ {u | ∃ t j,
      RetainedSplitSlot layerAlgorithm (K ℓ) a bit u (t + 1) j ∧
      ε * ℓ ≤ daughterHalfPerim u (t + 1) j 0 ∧
      (daughterHalfPerim u (t + 1) j 0 : ℝ) ≤ M * ℓ ∧
      DaughterWindowBad u (t + 1) j (δ * ℓ)}) atTop (𝓝 0) :=
  tendsto_ordinary_retainedSplit_window_error_at_perimeters hq hθ tendsto_id K a bit hε hM hδ

/-- All fixed retained addresses and all countably many compact mass
ranges have good own-peel windows on one subsequence of a coupling.
The extraction starts from any specified subsequence. -/
theorem exists_subseq_ordinary_retainedSplit_good_windows_at_perimeters
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {p : ℕ → ℕ} (hp : Tendsto p atTop atTop)
    (K : ℕ → ℕ) {W : Type*} [MeasurableSpace W] {μ : Measure W}
    {X : ℕ → W → BMap} (hX : ∀ n, MeasurePreserving (X n) μ (boltzmannLaw q (p n)))
    {I : Type*} [Countable I] (ε M δ : I → ℝ)
    (hε : ∀ i, 0 < ε i) (hM : ∀ i, 0 < M i) (hδ : ∀ i, 0 < δ i)
    (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ w ∂μ, ∀ (i : I) (a : List Bool) (bit : Bool),
      ∀ᶠ n in atTop, ∀ t j,
        RetainedSplitSlot layerAlgorithm (K (ψ (φ n))) a bit (X (ψ (φ n)) w) (t + 1) j →
        ε i * (p (ψ (φ n)) : ℝ) ≤ daughterHalfPerim (X (ψ (φ n)) w) (t + 1) j 0 →
        (daughterHalfPerim (X (ψ (φ n)) w) (t + 1) j 0 : ℝ) ≤ M i * (p (ψ (φ n)) : ℝ) →
        ¬ DaughterWindowBad (X (ψ (φ n)) w) (t + 1) j (δ i * (p (ψ (φ n)) : ℝ)) := by
  let B (i : I × List Bool × Bool) (n : ℕ) := {u | ∃ t j,
    RetainedSplitSlot layerAlgorithm (K n) i.2.1 i.2.2 u (t + 1) j ∧
    ε i.1 * p n ≤ daughterHalfPerim u (t + 1) j 0 ∧
    (daughterHalfPerim u (t + 1) j 0 : ℝ) ≤ M i.1 * p n ∧ DaughterWindowBad u (t + 1) j (δ i.1 * p n)}
  let E (i : I × List Bool × Bool) (n : ℕ) := X (ψ n) ⁻¹' B i (ψ n)
  have h (i : I × List Bool × Bool) : Tendsto (fun n => μ (E i n)) atTop (𝓝 0) := by
    have H := tendsto_ordinary_retainedSplit_window_error_at_perimeters hq hθ hp K i.2.1 i.2.2
      (hε i.1) (hM i.1) (hδ i.1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (H.comp hψ.tendsto_atTop)
      (fun _ => bot_le) fun n => ?_
    exact measure_preimage_le_of_map (hX (ψ n)).measurable.aemeasurable (hX (ψ n)).map_eq _
  obtain ⟨φ, hφ, hgood⟩ := exists_subseq_ae_eventually_notMem E h
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hgood] with w hw i a bit
  filter_upwards [hw (i, a, bit)] with n hn t j hs hlo hhi hbad
  apply hn
  exact ⟨t, j, hs, hlo, hhi, hbad⟩

theorem exists_subseq_ordinary_retainedSplit_good_windows
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    (K : ℕ → ℕ) {W : Type*} [MeasurableSpace W] {μ : Measure W}
    {X : ℕ → W → BMap} (hX : ∀ n, MeasurePreserving (X n) μ (boltzmannLaw q (n + 1)))
    {I : Type*} [Countable I] (ε M δ : I → ℝ)
    (hε : ∀ i, 0 < ε i) (hM : ∀ i, 0 < M i) (hδ : ∀ i, 0 < δ i)
    (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ w ∂μ, ∀ (i : I) (a : List Bool) (bit : Bool),
      ∀ᶠ n in atTop, ∀ t j,
        RetainedSplitSlot layerAlgorithm (K (ψ (φ n) + 1)) a bit (X (ψ (φ n)) w) (t + 1) j →
        ε i * (ψ (φ n) + 1) ≤ daughterHalfPerim (X (ψ (φ n)) w) (t + 1) j 0 →
        (daughterHalfPerim (X (ψ (φ n)) w) (t + 1) j 0 : ℝ) ≤ M i * (ψ (φ n) + 1) →
        ¬ DaughterWindowBad (X (ψ (φ n)) w) (t + 1) j (δ i * (ψ (φ n) + 1)) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    exists_subseq_ordinary_retainedSplit_good_windows_at_perimeters hq hθ
      (p := fun n => n + 1) (tendsto_add_atTop_nat 1) (fun n => K (n + 1))
      hX ε M δ hε hM hδ ψ hψ

end GrowthFragmentationMartingales.T68R
