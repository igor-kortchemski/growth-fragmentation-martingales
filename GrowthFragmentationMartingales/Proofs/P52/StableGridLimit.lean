/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.StableGridDynkin
public import GrowthFragmentationMartingales.Proofs.P52.LiveHistoryRestart

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ZeroAtInfty
open BGW.Skorokhod BGW.StableTrees BGW.Probability.Feller

namespace GrowthFragmentationMartingales.P52

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → Path} {θ ρ C : ℝ}

noncomputable def lowerGridStop (hX : IsStableProcess θ ρ C X μ)
    (x a : ℝ) (v : ℕ → ℝ≥0) (N : ℕ) (w : Ω) : ℕ :=
  open Classical in
  Nat.find (show ∃ i : ℕ, N ≤ i ∨ x + runningInfLoc (stableCadlagPath hX w) (v i) ≤ a
    from ⟨N, Or.inl le_rfl⟩)

private theorem lowerGridStop_le (hX : IsStableProcess θ ρ C X μ)
    (x a : ℝ) (v : ℕ → ℝ≥0) (N : ℕ) (w : Ω) : lowerGridStop hX x a v N w ≤ N := by
  classical
  unfold lowerGridStop
  exact Nat.find_min' _ (Or.inl le_rfl)

theorem lt_lowerGridStop_iff (hX : IsStableProcess θ ρ C X μ)
    (x a : ℝ) (v : ℕ → ℝ≥0) (hv : Monotone v) (N i : ℕ) (w : Ω) :
    i < lowerGridStop hX x a v N w ↔
      i < N ∧ a < x + runningInfLoc (stableCadlagPath hX w) (v i) := by
  classical
  let p := stableCadlagPath hX w
  have hanti : Antitone (runningInfLoc p) := by
    intro s t hst
    rw [← add_tsub_cancel_of_le hst, runningInfLoc_add]
    exact min_le_left _ _
  constructor
  · intro h
    refine ⟨h.trans_le (lowerGridStop_le hX x a v N w), lt_of_not_ge ?_⟩
    intro hbad
    have hex : ∃ j : ℕ, N ≤ j ∨ x + runningInfLoc p (v j) ≤ a := ⟨N, Or.inl le_rfl⟩
    exact (Nat.find_min' hex (Or.inr hbad)).not_gt h
  · rintro ⟨hN, hgood⟩
    by_contra! hle
    have hex : N ≤ lowerGridStop hX x a v N w ∨
        x + runningInfLoc p (v (lowerGridStop hX x a v N w)) ≤ a := by
      unfold lowerGridStop
      have hex : ∃ j : ℕ, N ≤ j ∨ x + runningInfLoc p (v j) ≤ a := ⟨N, Or.inl le_rfl⟩
      exact Nat.find_spec hex
    rcases hex with hb | hb
    · exact (not_le_of_gt hN) (hb.trans hle)
    · exact (not_le_of_gt hgood) ((add_le_add_right (hanti (hv hle)) x).trans hb)

/-- The finite-grid stopped Dynkin equation at a lower barrier, with survival at each
grid point computed from the running infimum of the full stable path. -/
theorem stable_grid_dynkin_lower_barrier (hX : IsStableProcess θ ρ C X μ)
    (S : C0FellerSemigroup ℝ) (hS : ∀ t f x, S.op t f x = ∫ ω, f (x + X ω t) ∂μ)
    (f : C₀(ℝ, ℝ)) (x a : ℝ) (v : ℕ → ℝ≥0) (hv : Monotone v) (hv0 : v 0 = 0)
    (N : ℕ) :
    (∫ w, f (x + X w (v (lowerGridStop hX x a v N w))) ∂μ) =
      f x + ∑ i ∈ Finset.range N, ∫ w in stableAlive hX (x - a) (v i),
        (S.op (v (i + 1) - v i) f (x + X w (v i)) - f (x + X w (v i))) ∂μ := by
  classical
  let τ (w : Ω) : WithTop ℕ := lowerGridStop hX x a v N w
  have hτ (w : Ω) : τ w ≤ N := WithTop.coe_le_coe.mpr (lowerGridStop_le hX x a v N w)
  have he (i : ℕ) :
      {w | (i : WithTop ℕ) < τ w} = if i < N then stableAlive hX (x - a) (v i) else ∅ := by
    ext w
    change (i : WithTop ℕ) < (lowerGridStop hX x a v N w : WithTop ℕ) ↔ _
    have hh : (i : WithTop ℕ) < (lowerGridStop hX x a v N w : WithTop ℕ) ↔
        i < lowerGridStop hX x a v N w := WithTop.coe_lt_coe
    rw [hh, lt_lowerGridStop_iff hX x a v hv]
    by_cases hN : i < N
    · rw [ite_eq_left hN]
      change (i < N ∧ a < x + runningInfLoc (stableCadlagPath hX w) (v i)) ↔
        0 < x - a + runningInfLoc (stableCadlagPath hX w) (v i)
      simp only [hN, true_and]
      constructor <;> intro hy <;> linarith
    · simp [hN]
  have hpast (i : ℕ) : ∃ B : Set (Iic (v i) → ℝ), MeasurableSet B ∧
      {w | (i : WithTop ℕ) < τ w} = (fun w (r : Iic (v i)) => X w r) ⁻¹' B := by
    rw [he]
    split_ifs
    · refine ⟨{p | 0 < x - a + pastInf p}, measurableSet_lt measurable_const
        ((measurable_pastInf (v i)).const_add (x - a)), ?_⟩
      ext w
      change 0 < x - a + runningInfLoc (stableCadlagPath hX w) (v i) ↔
        0 < x - a + pastInf (fun r : Iic (v i) => (stableCadlagPath hX w).1 r)
      rw [pastInf_eq]
    · exact ⟨∅, MeasurableSet.empty, preimage_empty.symm⟩
  have hd := stable_grid_dynkin hX S hS f x v hv hv0 τ hτ hpast
  change (∫ w, f (x + X w (v (lowerGridStop hX x a v N w))) ∂μ) = _ at hd
  rw [Finset.sum_range_succ, he N, ite_eq_right (lt_irrefl N), Measure.restrict_empty,
    integral_zero_measure, add_zero] at hd
  rw [hd]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [he i, ite_eq_left (Finset.mem_range.mp hi)]

/-- The Feller generator derivative controls a single small-time increment
uniformly in the current size. -/
theorem stable_grid_generator_uniform (S : C0FellerSemigroup ℝ) (A : C₀(ℝ, ℝ) → C₀(ℝ, ℝ))
    (hA : IsGeneratorCoreOn S A BGW.Probability.Levy.levyCore) {f : C₀(ℝ, ℝ)}
    (hf : f ∈ BGW.Probability.Levy.levyCore) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {d : ℝ≥0}, (d : ℝ) < δ → ∀ y : ℝ,
      ‖S.op d f y - f y - (d : ℝ) * A f y‖ ≤ ε * d := by
  have he : ∀ᶠ h : ℝ in 𝓝[>] 0, ‖h⁻¹ • (S.op h.toNNReal f - f) - A f‖ < ε :=
    (hA.semigroup_derivative f hf).eventually (eventually_norm_sub_lt _ hε)
  obtain ⟨δ, hδ, hmem⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
  refine ⟨δ, hδ, ?_⟩
  intro d hd y
  by_cases hd0 : d = 0
  · subst d
    simp [S.op_zero]
  · have hdpos : 0 < (d : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hd0)
    have hn := (hmem (by simpa [Real.dist_eq, abs_of_pos hdpos] using hd)
      hdpos).le
    rw [Real.toNNReal_coe] at hn
    have hpt := ((d : ℝ)⁻¹ • (S.op d f - f) - A f).toBCF.norm_coe_le_norm y
    have hb : ‖(d : ℝ)⁻¹ * (S.op d f y - f y) - A f y‖ ≤ ε := hpt.trans hn
    have hid : S.op d f y - f y - (d : ℝ) * A f y =
        (d : ℝ) * ((d : ℝ)⁻¹ * (S.op d f y - f y) - A f y) := by
      field_simp [hdpos.ne']
    rw [hid, norm_mul, Real.norm_of_nonneg hdpos.le, mul_comm ε]
    exact mul_le_mul_of_nonneg_left hb hdpos.le

/-- On a grid of sufficiently small mesh the stopped semigroup sum differs from
the stopped generator sum by at most the elapsed time times the chosen error. -/
theorem stable_grid_dynkin_lower_barrier_error (hX : IsStableProcess θ ρ C X μ)
    (S : C0FellerSemigroup ℝ) (hS : ∀ t f x, S.op t f x = ∫ ω, f (x + X ω t) ∂μ)
    (A : C₀(ℝ, ℝ) → C₀(ℝ, ℝ)) (hA : IsGeneratorCoreOn S A BGW.Probability.Levy.levyCore)
    {f : C₀(ℝ, ℝ)} (hf : f ∈ BGW.Probability.Levy.levyCore) (x a : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (v : ℕ → ℝ≥0), Monotone v → v 0 = 0 → ∀ N : ℕ,
      (∀ i < N, (↑(v (i + 1) - v i) : ℝ) < δ) →
      ‖(∫ w, f (x + X w (v (lowerGridStop hX x a v N w))) ∂μ) -
        (f x + ∑ i ∈ Finset.range N, (↑(v (i + 1) - v i) : ℝ) *
          ∫ w in stableAlive hX (x - a) (v i), A f (x + X w (v i)) ∂μ)‖ ≤ ε * v N := by
  let := hX.isProbabilityMeasure
  obtain ⟨δ, hδ, hb⟩ := stable_grid_generator_uniform S A hA hf hε
  refine ⟨δ, hδ, ?_⟩
  intro v hv hv0 N hmesh
  rw [stable_grid_dynkin_lower_barrier hX S hS f x a v hv hv0 N, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  let d (i : ℕ) := v (i + 1) - v i
  let L (i : ℕ) := stableAlive hX (x - a) (v i)
  have hterm (i : ℕ) (hi : i ∈ Finset.range N) :
      ‖(∫ w in L i, S.op (d i) f (x + X w (v i)) - f (x + X w (v i)) ∂μ) -
        (d i : ℝ) * ∫ w in L i, A f (x + X w (v i)) ∂μ‖ ≤ ε * d i := by
    have hint (g : C₀(ℝ, ℝ)) : Integrable (fun w => g (x + X w (v i))) μ :=
      (integrable_const ‖g‖).mono' (g.continuous.measurable.comp
        ((hX.measurable (v i)).const_add x)).aestronglyMeasurable
        (ae_of_all _ fun _ => g.toBCF.norm_coe_le_norm _)
    have hi₀ : IntegrableOn (fun w => S.op (d i) f (x + X w (v i)) - f (x + X w (v i))) (L i) μ :=
      ((hint (S.op (d i) f)).sub (hint f)).integrableOn
    have hi₁ : IntegrableOn (fun w => (d i : ℝ) * A f (x + X w (v i))) (L i) μ :=
      ((hint (A f)).const_mul _).integrableOn
    rw [← integral_const_mul, ← integral_sub hi₀ hi₁]
    refine (norm_integral_le_of_norm_le_const
      (ae_of_all _ fun w => hb (hmesh i (Finset.mem_range.mp hi)) (x + X w (v i)))).trans ?_
    rw [measureReal_def, Measure.restrict_apply_univ, ← measureReal_def]
    exact mul_le_of_le_one_right (mul_nonneg hε.le (d i).coe_nonneg) measureReal_le_one
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans_eq ?_)
  rw [← Finset.mul_sum]
  apply congrArg (ε * ·)
  have he (i : ℕ) : (↑(d i) : ℝ) = (v (i + 1) : ℝ) - v i := NNReal.coe_sub (hv (Nat.le_succ i))
  simp_rw [he]
  rw [Finset.sum_range_sub (fun n => (v n : ℝ)) N, hv0, NNReal.coe_zero, sub_zero]

end GrowthFragmentationMartingales.P52
