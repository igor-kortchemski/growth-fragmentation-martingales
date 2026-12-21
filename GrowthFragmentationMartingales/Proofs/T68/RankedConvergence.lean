/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.FiniteRankedLimit
public import PlanarMapsGrowthFragmentations.Paths.LawApprox

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68

private theorem rankFamily_eq_of_counts {J : Type*} {p : ℝ} (x : J → ℝ) (z : EllDec p)
    (hz : ∀ a : ℝ, 0 < a → {i | a < z i}.encard = {j | a < x j}.encard) :
    rankFamily p x = z := by
  classical
  let h : ∃ y : EllDec p, ∀ a : ℝ, 0 < a →
    {i | a < y i}.encard = {j | a < x j}.encard := ⟨z,hz⟩
  rw [rankFamily,dite_eq_left h]
  apply DFunLike.ext
  intro i
  exact le_antisymm
    (ranked_le_of_counts (fun a ha => (h.choose_spec a ha).trans_le (hz a ha).symm.le) i)
    (ranked_le_of_counts (fun a ha => (hz a ha).trans_le (h.choose_spec a ha).symm.le) i)

private theorem rankFamily_restrict_eq_ite {J : Type*} {p : ℝ} (hp : 1 ≤ p)
    (F : Finset J) (x : J → ℝ) (hx : ∀ j, 0 ≤ x j) :
    rankFamily p (fun j : F => x j) = rankFamily p (fun j => if j ∈ F then x j else 0) := by
  obtain ⟨h,_⟩ := rankFamily_spec_and_sum hp (fun j : F => x j) (fun j => hx j)
    (hasSum_fintype _).summable
  symm
  apply rankFamily_eq_of_counts
  intro a ha
  rw [h a ha]
  let e : {j : F // a < x j} ≃ {j : J // a < (if j ∈ F then x j else 0)} :=
    { toFun := fun j => ⟨j.1,by simpa only [ite_eq_left j.1.property] using j.property⟩
      invFun := fun j => by
        have hmem : j.1 ∈ F := by
          by_contra hn
          exact (lt_asymm ha (by simpa only [ite_eq_right hn] using j.property))
        exact ⟨⟨j.1,hmem⟩,by simpa only [ite_eq_left hmem] using j.property⟩
      left_inv := fun j => rfl
      right_inv := fun j => rfl }
  exact Set.encard_congr e

/-- Deleting all indices outside a finite cutoff changes the ranked
path by at most the deleted power mass, pointwise in time. -/
theorem dist_rankFamily_restrict_rpow_le {J : Type*} {p : ℝ} (hp : 1 ≤ p)
    (F : Finset J) (x : J → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hs : Summable fun j => x j ^ p) :
    dist (rankFamily p (fun j : F => x j)) (rankFamily p x) ^ p ≤
      (∑' j, x j ^ p) - ∑ j ∈ F, x j ^ p := by
  rw [dist_comm,rankFamily_restrict_eq_ite hp F x hx]
  have h := dist_rankFamily_rpow_le_of_le hp x (fun j => if j ∈ F then x j else 0)
    (fun j => by split <;> simp [hx]) (fun j => by split <;> simp [hx]) hs
  have hp0 : p ≠ 0 := by linarith
  simp only [apply_ite (fun x : ℝ => x ^ p),Real.zero_rpow hp0] at h
  have he : (∑' j, if j ∈ F then x j ^ p else 0) = ∑ j ∈ F, x j ^ p := by
    rw [tsum_eq_sum (s := F) (fun j hj => ite_eq_right hj)]
    exact Finset.sum_congr rfl (fun j hj => ite_eq_left hj)
  rwa [he] at h

/-- The nonnegative decreasing cone is a closed subspace of the power
norm. -/
theorem completeSpace_ellDec (p : ℝ) : CompleteSpace (EllDec p) := by
  let P := ENNReal.ofReal (max 1 p)
  let : Fact (1 ≤ P) := ⟨by
    change 1 ≤ ENNReal.ofReal (max 1 p)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)⟩
  have hcont (i : ℕ) : Continuous (fun x : lp (fun _ : ℕ => ℝ) P => x i) :=
    (lp.lipschitzWith_one_eval P i).continuous
  have hclosed : IsClosed {x : lp (fun _ : ℕ => ℝ) P |
      Antitone (x : ℕ → ℝ) ∧ ∀ i, 0 ≤ (x : ℕ → ℝ) i} := by
    refine IsClosed.inter ?_ ?_
    · change IsClosed {x : lp (fun _ : ℕ => ℝ) P | ∀ i j : ℕ, i ≤ j → x j ≤ x i}
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le (hcont j) (hcont i)
    · change IsClosed {x : lp (fun _ : ℕ => ℝ) P | ∀ i : ℕ, 0 ≤ x i}
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (hcont i)
  exact hclosed.completeSpace_coe

/-- The union of the finite-coordinate ranked spaces is dense in the
power norm. -/
theorem separableSpace_ellDec {p : ℝ} (hp : 1 ≤ p) : TopologicalSpace.SeparableSpace (EllDec p) := by
  let A (n : ℕ) := range (rankFamily p (J := ↥(Finset.range n)))
  have ha (n : ℕ) : TopologicalSpace.IsSeparable (A n) :=
    TopologicalSpace.isSeparable_range (continuous_rankFamily_fintype hp)
  have hc : closure (⋃ n, A n) = univ := by
    rw [← dense_iff_closure_eq]
    intro x
    have hp0 : 0 < p := zero_lt_one.trans_le hp
    have he : (ENNReal.ofReal (max 1 p)).toReal = p := by
      rw [max_eq_right hp, ENNReal.toReal_ofReal hp0.le]
    have hs : Summable fun i => x i ^ p := by
      have H := (lp.memℓp x.1).summable (show 0 < (ENNReal.ofReal (max 1 p)).toReal by rwa [he])
      refine H.congr (fun i => ?_)
      rw [he, Real.norm_of_nonneg (x.2.2 i)]
      rfl
    have hx : rankFamily p (fun i => x i) = x := rankFamily_eq_of_counts _ _ (fun _ _ => rfl)
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hlim : Tendsto (fun n => (∑' i, x i ^ p) - ∑ i ∈ Finset.range n, x i ^ p) atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := ∑' i, x i ^ p)).sub hs.hasSum.tendsto_sum_nat
    obtain ⟨n,hn⟩ := (hlim.eventually_lt_const (Real.rpow_pos_of_pos hε p)).exists
    let y := rankFamily p (fun i : ↥(Finset.range n) => x i)
    refine ⟨y,mem_iUnion.mpr ⟨n,mem_range_self _⟩,?_⟩
    rw [dist_comm]
    apply (Real.rpow_lt_rpow_iff dist_nonneg hε.le hp0).mp
    have H := dist_rankFamily_restrict_rpow_le hp (Finset.range n) (fun i => x i) x.2.2 hs
    rw [hx] at H
    exact H.trans_lt hn
  exact TopologicalSpace.isSeparable_univ_iff.mp
    (hc ▸ (TopologicalSpace.IsSeparable.iUnion ha).closure)

private theorem measure_dist_rankFamily_restrict_le
    {J Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → J → ℝ≥0 → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (F : Finset J) (T : ℝ≥0) {η : ℝ} (hη : 0 < η)
    (hX : ∀ᵐ w ∂μ, ∀ t, (∀ j, 0 ≤ X w j t) ∧ Summable (fun j => X w j t ^ p)) :
    μ {w | ∃ t ≤ T, η < dist (rankFamily p (fun j : F => X w j t))
      (rankFamily p (fun j => X w j t))} ≤
      μ {w | ∃ t ≤ T, η ^ p < (∑' j, X w j t ^ p) - ∑ j ∈ F, X w j t ^ p} := by
  refine measure_mono_ae ?_
  filter_upwards [hX] with w hw
  rintro ⟨t,ht,he⟩
  let x (j : J) := X w j t
  change η < dist (rankFamily p (fun j : F => x j)) (rankFamily p x) at he
  have H := (Real.rpow_lt_rpow_iff hη.le dist_nonneg (zero_lt_one.trans_le hp)).mpr he
  exact ⟨t,ht,H.trans_le (dist_rankFamily_restrict_rpow_le hp F x (hw t).1 (hw t).2)⟩

set_option maxHeartbeats 400000 in
/-- Joint convergence on a family of finite cutoffs transfers to the
ranked convergence when both power tails vanish uniformly on compact
time intervals. -/
theorem tendstoInLaw_rankFamily_of_cutoffs
    {J Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (μ n)] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] {Y : ℕ → Ω → J → ℝ≥0 → ℝ}
    {Z : Ω' → J → ℝ≥0 → ℝ} {p : ℝ} (hp : 1 ≤ p) (F : ℕ → Finset J)
    (hfinite : ∀ k, TendstoInLaw atTop μ (fun n w t (j : F k) => Y n w j t) ν
      (fun w t (j : F k) => Z w j t))
    (hY : ∀ n, AEPath (μ n) (fun w t => rankFamily p (fun j => Y n w j t)))
    (hZ : AEPath ν (fun w t => rankFamily p (fun j => Z w j t)))
    (hYsum : ∀ n, ∀ᵐ w ∂μ n, ∀ t, (∀ j, 0 ≤ Y n w j t) ∧ Summable (fun j => Y n w j t ^ p))
    (hZsum : ∀ᵐ w ∂ν, ∀ t, (∀ j, 0 ≤ Z w j t) ∧ Summable (fun j => Z w j t ^ p))
    (hYtail : ∀ T : ℝ≥0, ∀ η : ℝ, 0 < η →
      Tendsto (fun k => limsup (fun n => μ n {w | ∃ t ≤ T,
        η < (∑' j, Y n w j t ^ p) - ∑ j ∈ F k, Y n w j t ^ p}) atTop) atTop (𝓝 0))
    (hZtail : ∀ T : ℝ≥0, ∀ η : ℝ, 0 < η →
      Tendsto (fun k => ν {w | ∃ t ≤ T,
        η < (∑' j, Z w j t ^ p) - ∑ j ∈ F k, Z w j t ^ p}) atTop (𝓝 0)) :
    TendstoInLaw atTop μ (fun n w t => rankFamily p (fun j => Y n w j t)) ν
      (fun w t => rankFamily p (fun j => Z w j t)) := by
  let : CompleteSpace (EllDec p) := completeSpace_ellDec p
  let : TopologicalSpace.SeparableSpace (EllDec p) := separableSpace_ellDec hp
  let A k n w t := rankFamily p (fun j : F k => Y n w j t)
  let B k w t := rankFamily p (fun j : F k => Z w j t)
  refine tendstoInLawJoint_of_approx (m := atTop) (Y' := A) (Z' := B)
    (S' := fun _ _ _ => ()) (R' := fun _ _ => ()) hY (fun _ => aemeasurable_const) hZ
    aemeasurable_const (fun k => (hfinite k).postcomp (continuous_rankFamily_fintype hp))
    (fun T η hη => ?_) (fun η hη => ?_) (fun T η hη => ?_) (fun η hη => ?_)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hYtail T (η ^ p) (Real.rpow_pos_of_pos hη p)) (fun _ => bot_le) fun k => ?_
    exact limsup_le_limsup (Eventually.of_forall fun n =>
      measure_dist_rankFamily_restrict_le hp (F k) T hη (hYsum n))
  · have he (n : ℕ) : μ n {w : Ω | η < dist () ()} = 0 := by
      have hs : {w : Ω | η < dist () ()} = ∅ := by simp [hη.not_gt]
      rw [hs, measure_empty]
    change Tendsto (fun _ : ℕ => limsup (fun n => μ n {w : Ω | η < dist () ()}) atTop)
      atTop (𝓝 0)
    simp_rw [he]
    rw [show limsup (fun _ : ℕ => (0 : ℝ≥0∞)) atTop = 0 from
      (limsup_const_bot (f := (atTop : Filter ℕ)))]
    exact tendsto_const_nhds
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hZtail T (η ^ p) (Real.rpow_pos_of_pos hη p)) (fun _ => bot_le) fun k =>
        measure_dist_rankFamily_restrict_le hp (F k) T hη hZsum
  · change Tendsto (fun _ : ℕ => ν {w : Ω' | η < dist () ()}) atTop (𝓝 0)
    have hs : {w : Ω' | η < dist () ()} = ∅ := by simp [hη.not_gt]
    rw [hs,measure_empty]
    exact tendsto_const_nhds

end GrowthFragmentationMartingales.T68
