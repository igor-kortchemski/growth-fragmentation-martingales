/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.OrientedPath
public import GrowthFragmentationMartingales.Proofs.T68.Transfer

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GrowthFragmentationMartingales.T68

/-- Sequential endpoint ratio convergence gives a lower bound uniform in every
shrinking relative perimeter window. -/
theorem uniformly_lower_endpoint_ratio (W : ℕ → ℝ)
    (hW : ∀ k : ℕ → ℕ, Tendsto (fun p : ℕ => (k p : ℝ) / p) atTop (𝓝 1) →
      Tendsto (fun p : ℕ => W (k p) / W p) atTop (𝓝 1))
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) {a : ℝ} (ha : a < 1) :
    ∀ᶠ p : ℕ in atTop, ∀ k : ℕ, |(k : ℝ) / p - 1| ≤ δ p → a ≤ W k / W p := by
  classical
  by_contra hn
  let k (p : ℕ) := if h : ∃ k : ℕ, |(k : ℝ) / p - 1| ≤ δ p ∧ W k / W p < a
    then h.choose else p
  have hk : Tendsto (fun p : ℕ => (k p : ℝ) / p) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hδ.eventually (gt_mem_nhds hε), eventually_gt_atTop (0 : ℕ)] with p hp hp0
    rw [Real.dist_eq]
    dsimp only [k]
    split
    next he => exact lt_of_le_of_lt he.choose_spec.1 hp
    · rw [div_self (by exact_mod_cast hp0.ne'), sub_self, abs_zero]
      exact hε
  apply hn
  filter_upwards [(hW k hk).eventually (Ioi_mem_nhds ha)] with p hp i hi
  by_contra ha'
  have he : ∃ i : ℕ, |(i : ℝ) / p - 1| ≤ δ p ∧ W i / W p < a :=
    ⟨i, hi, lt_of_not_ge ha'⟩
  have hl := he.choose_spec.2
  rw [show k p = he.choose by simp only [k, dite_eq_left he]] at hp
  exact (not_lt_of_ge hp.le) hl

/-- A common asymptotically unit lower bound for all the endpoint ratios
in a shrinking relative perimeter window. -/
theorem exists_lower_endpoint_ratio (W : ℕ → ℝ)
    (hW : ∀ k : ℕ → ℕ, Tendsto (fun p : ℕ => (k p : ℝ) / p) atTop (𝓝 1) →
      Tendsto (fun p : ℕ => W (k p) / W p) atTop (𝓝 1))
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) :
    ∃ lower : ℕ → ℝ≥0∞, Tendsto lower atTop (𝓝 1) ∧
      ∀ p k : ℕ, |(k : ℝ) / p - 1| ≤ δ p → lower p ≤ ENNReal.ofReal (W k / W p) := by
  let lower (p : ℕ) := min 1 (⨅ k : ℕ, ⨅ _ : |(k : ℝ) / p - 1| ≤ δ p,
    ENNReal.ofReal (W k / W p))
  refine ⟨lower, ?_, ?_⟩
  · apply tendsto_order.mpr
    constructor
    · intro a ha
      have ha' : a.toReal < 1 := by
        simpa using (ENNReal.toReal_lt_toReal (ne_of_lt (ha.trans ENNReal.one_lt_top))
          ENNReal.one_ne_top).mpr ha
      let x : ℝ := (a.toReal + 1) / 2
      have hax : a.toReal < x := by dsimp [x]; linarith
      have hx1 : x < 1 := by dsimp [x]; linarith
      have hx : a < ENNReal.ofReal x := by
        rw [← ENNReal.ofReal_toReal (ne_of_lt (ha.trans ENNReal.one_lt_top))]
        exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hax)).mpr hax
      filter_upwards [uniformly_lower_endpoint_ratio W hW δ hδ hx1] with p hp
      exact lt_min ha (hx.trans_le (le_iInf fun k => le_iInf fun hk => ENNReal.ofReal_le_ofReal (hp k hk)))
    · intro a ha
      exact Filter.Eventually.of_forall fun _ => (min_le_left _ _).trans_lt ha
  · intro p k hk
    exact (min_le_right _ _).trans ((iInf_le _ k).trans (iInf_le _ hk))

/-- Transfer on the finite observed prefixes, whose path spaces may vary with
the initial perimeter. The singleton comparison is required only on the
reference windows. -/
theorem tendsto_bad_of_prefix_singletons {Ω : ℕ → Type*} [∀ p, Countable (Ω p)]
    [∀ p, MeasurableSpace (Ω p)] [∀ p, MeasurableSingletonClass (Ω p)]
    (μ ν : ∀ p : ℕ, Measure (Ω p)) [∀ p, IsProbabilityMeasure (μ p)]
    [∀ p, IsProbabilityMeasure (ν p)] (win bad : ∀ p, Set (Ω p))
    (hw : Tendsto (fun p => μ p (win p)ᶜ) atTop (𝓝 0))
    (hb : Tendsto (fun p => μ p (bad p)) atTop (𝓝 0))
    (lower : ℕ → ℝ≥0∞) (hlower : Tendsto lower atTop (𝓝 1))
    (hatom : ∀ p w, w ∈ win p → lower p * μ p {w} ≤ ν p {w}) :
    Tendsto (fun p => ν p (bad p)) atTop (𝓝 0) := by
  let good (p : ℕ) := win p ∩ (bad p)ᶜ
  have hg (p : ℕ) : MeasurableSet (good p) := (good p).to_countable.measurableSet
  have hμbad : Tendsto (fun p => μ p (good p)ᶜ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_add] using hw.add hb) (fun _ => bot_le) ?_
    intro p
    change μ p (win p ∩ (bad p)ᶜ)ᶜ ≤ μ p (win p)ᶜ + μ p (bad p)
    rw [compl_inter, compl_compl]
    exact measure_union_le _ _
  have hμgood : Tendsto (fun p => μ p (good p)) atTop (𝓝 1) := by
    have H := (ENNReal.tendsto_sub (a := 1) (b := 0) (Or.inl ENNReal.one_ne_top)).comp
      (tendsto_const_nhds.prodMk_nhds hμbad)
    have he (p : ℕ) : μ p (good p) = 1 - μ p (good p)ᶜ := by
      rw [← measure_univ (μ := μ p), ← measure_compl (hg p).compl (measure_ne_top (μ p) _), compl_compl]
    simpa only [Function.comp_def, tsub_zero, ← he] using H
  have hνgood : Tendsto (fun p => ν p (good p)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      (fun p => localized_density_of_singletons (hatom p) inter_subset_left) (fun _ => prob_le_one)
    simpa only [mul_one] using ENNReal.Tendsto.mul hlower (Or.inl one_ne_zero) hμgood (Or.inl one_ne_zero)
  have hsub (p : ℕ) : bad p ⊆ (good p)ᶜ := fun _ hbad hgood => hgood.2 hbad
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ => bot_le) (fun p => measure_mono (hsub p))
  have H := (ENNReal.tendsto_sub (a := 1) (b := 1) (Or.inl ENNReal.one_ne_top)).comp
    (tendsto_const_nhds.prodMk_nhds hνgood)
  have he (p : ℕ) : ν p (good p)ᶜ = 1 - ν p (good p) := by
    rw [measure_compl (hg p) (measure_ne_top (ν p) _), measure_univ]
  simpa only [Function.comp_def, tsub_self, ← he] using H

end GrowthFragmentationMartingales.T68
