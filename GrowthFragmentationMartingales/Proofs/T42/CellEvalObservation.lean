/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.TaggedObservation

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N21

open N5

/-- A living cell can be evaluated inside a rationally stopped live prefix. -/
theorem exists_rat_later_live_cell {α z : ℝ} {y : Path} {l : ℝ≥0∞}
    (hy : IsCadlag y) {t : ℝ≥0} (ht : 0 < cellProcess α z y l t) :
    ∃ r : ℚ, t < Real.toNNReal r ∧ 0 < cellProcess α z y l (Real.toNNReal r) := by
  have hz : 0 < z := by
    by_contra hn
    simp [cellProcess, hn] at ht
  let d := clockScale α z
  let T := lampertiTotal α y l
  have hdiv {u : ℝ≥0} : (u : ℝ≥0∞) < T / d ↔ (↑(d * u) : ℝ≥0∞) < T := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.coe_ne_zero.mpr (clockScale_pos hz).ne'))
      (Or.inl ENNReal.coe_ne_top), ENNReal.coe_mul, mul_comm]
  have hs' : (t : ℝ≥0∞) < T / d := hdiv.mpr ((cellProcess_pos_iff hy hz t).mp ht)
  obtain ⟨r, _, htr, hr⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hs'
  exact ⟨r, ENNReal.coe_lt_coe.mp htr, (cellProcess_pos_iff hy hz _).mpr (hdiv.mp hr)⟩

/-- Variable-time evaluation on the raw cell path evaluation sigma-algebra.
It works even for cells whose full path has an infinite left limit at death. -/
theorem exists_measurable_cellEval_observation :
    ∃ E : Path × ℝ≥0 → ℝ, Measurable E ∧
      ∀ α z y l, IsCadlag y → ∀ t, E (cellProcess α z y l, t) = cellProcess α z y l t := by
  classical
  obtain ⟨eval, hEval, hEvale⟩ := exists_measurable_cadlag_eval
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  let r (n : ℕ) := Real.toNNReal (q n : ℝ)
  let live (p : Path × ℝ≥0) (n : ℕ) := p.2 < r n ∧ 0 < p.1 (r n)
  let hasLive (p : Path × ℝ≥0) := ∃ n, live p n
  let accept (p : Path × ℝ≥0) (n : ℕ) := live p n ∨ (¬ hasLive p ∧ n = 0)
  have he (p : Path × ℝ≥0) : ∃ n, accept p n := by
    by_cases h : hasLive p
    · obtain ⟨n, hn⟩ := h
      exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr ⟨h, rfl⟩⟩
  let idx (p : Path × ℝ≥0) := Nat.find (he p)
  have hlive (n : ℕ) : MeasurableSet {p | live p n} :=
    (measurableSet_lt measurable_snd measurable_const).inter
      (measurableSet_lt measurable_const ((measurable_pi_apply (r n)).comp measurable_fst))
  have hhas : MeasurableSet {p | hasLive p} := by
    unfold hasLive
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion hlive
  have hidx : Measurable idx := by
    apply measurable_find he
    intro n
    exact (hlive n).union (hhas.compl.inter (measurableSet_setOfPred.mpr measurable_const))
  let sample (p : (Path × ℝ≥0) × ℕ) := eval (fun t => p.1.1 (min t (r p.2)), p.1.2)
  have hsample : Measurable sample := by
    apply measurable_from_prod_countable_left
    intro n
    have hh : Measurable (fun p : Path × ℝ≥0 => fun t => p.1 (min t (r n))) :=
      Measurable.of_eval fun t => (measurable_pi_apply (min t (r n))).comp measurable_fst
    exact hEval.comp (hh.prodMk measurable_snd)
  let F (p : Path × ℝ≥0) := if hasLive p then sample (p, idx p) else 0
  refine ⟨F, (hsample.comp (measurable_id.prodMk hidx)).ite hhas measurable_const, ?_⟩
  intro α z y l hy t
  let f := cellProcess α z y l
  let p : Path × ℝ≥0 := (f, t)
  change F p = f t
  by_cases h : hasLive p
  · have hn : live p (idx p) := (Nat.find_spec (he p)).resolve_right fun h' => h'.1 h
    have ht : t < r (idx p) := hn.1
    have hf : 0 < f (r (idx p)) := hn.2
    have hz : 0 < z := by by_contra hn; simp [f, cellProcess, hn] at hf
    let stopped : DLoc := ⟨fun s => f (min s (r (idx p))), isCadlag_cellProcess_stop hy hz hf⟩
    rw [show F p = eval (stopped.1, t) from ite_eq_left h, hEvale]
    change f (min t (r (idx p))) = f t
    rw [min_eq_left ht.le]
  · have hnot : ¬ 0 < f t := by
      intro ht
      obtain ⟨a, ha, halive⟩ := exists_rat_later_live_cell hy ht
      obtain ⟨n, hn⟩ := hq a
      exact h ⟨n, by change t < r n ∧ 0 < f (r n); simpa only [r, hn] using And.intro ha halive⟩
    have hzero : f t = 0 := by
      by_cases hz : 0 < z
      · have ht := mt (cellProcess_pos_iff hy hz t).mpr hnot
        unfold f
        rw [cellProcess_eq_inverse hy hz, ite_eq_right ht]
      · simp [f, cellProcess, hz]
    exact (ite_eq_right h).trans hzero.symm

end GrowthFragmentationMartingales.N21
