/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.RankedCutoff
public import PlanarMapsGrowthFragmentations.Paths.ClockPostcomp
public import PlanarMapsGrowthFragmentations.Paths.LawMapping

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped NNReal Topology

namespace GrowthFragmentationMartingales.T68

private theorem rankFamily_max_zero {J : Type*} (p : ℝ) (x : J → ℝ) :
    rankFamily p (fun j => max (x j) 0) = rankFamily p x := by
  classical
  let R (s : J → ℝ) (y : EllDec p) :=
    ∀ a : ℝ, 0 < a → {i | a < y i}.encard = {j | a < s j}.encard
  have H (a : ℝ) (ha : 0 < a) : {j | a < max (x j) 0} = {j | a < x j} := by
    ext j
    simp [lt_max_iff,not_lt_of_ge ha.le]
  have he : R (fun j => max (x j) 0) = R x := by
    funext y
    exact propext ⟨fun h a ha => (h a ha).trans (congrArg Set.encard (H a ha)),
      fun h a ha => (h a ha).trans (congrArg Set.encard (H a ha).symm)⟩
  change (if h : ∃ y, R (fun j => max (x j) 0) y then h.choose else 0) =
    (if h : ∃ y, R x y then h.choose else 0)
  rw [he]

/-- Ranking a fixed finite set of coordinates is continuous in the
target power norm of Theorem 6.8. -/
theorem continuous_rankFamily_fintype {J : Type*} [Fintype J] {p : ℝ} (hp : 1 ≤ p) :
    Continuous (rankFamily p (J := J)) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  let U (y : J → ℝ) (j : J) := max (max (x j) 0) (max (y j) 0)
  let T (y : J → ℝ) := ∑ j : J, (U y j)^p
  let S (y : J → ℝ) := ∑ j : J, (max (y j) 0)^p
  have hT : Continuous T := continuous_finsetSum _ (fun j _ =>
    (continuous_const.max ((continuous_apply j).max continuous_const)).rpow_const (fun _ => Or.inr hp0.le))
  have hS : Continuous S := continuous_finsetSum _ (fun j _ =>
    ((continuous_apply j).max continuous_const).rpow_const (fun _ => Or.inr hp0.le))
  have hTS : T x = S x := by simp [T,S,U]
  have hlim1 : Tendsto (fun y => T y - S x) (𝓝 x) (𝓝 0) := by
    have H : ContinuousAt (fun y => T y - S x) x := hT.continuousAt.sub continuousAt_const
    simpa only [ContinuousAt,hTS,sub_self] using H
  have hlim2 : Tendsto (fun y => T y - S y) (𝓝 x) (𝓝 0) := by
    have H : ContinuousAt (fun y => T y - S y) x := hT.continuousAt.sub hS.continuousAt
    simpa only [ContinuousAt,hTS,sub_self] using H
  have htol : 0 < (ε/2)^p := Real.rpow_pos_of_pos (half_pos hε) _
  filter_upwards [hlim1.eventually_lt_const htol,hlim2.eventually_lt_const htol] with y hy1 hy2
  have hd1 := dist_rankFamily_rpow_le_of_le hp (U y) (fun j => max (x j) 0)
    (fun _ => le_max_right _ _) (fun _ => le_max_left _ _) (hasSum_fintype _).summable
  have hd2 := dist_rankFamily_rpow_le_of_le hp (U y) (fun j => max (y j) 0)
    (fun _ => le_max_right _ _) (fun _ => le_max_right _ _) (hasSum_fintype _).summable
  rw [rankFamily_max_zero,tsum_fintype,tsum_fintype] at hd1 hd2
  have H1 : dist (rankFamily p (U y)) (rankFamily p x) < ε/2 :=
    (Real.rpow_lt_rpow_iff dist_nonneg (half_pos hε).le hp0).mp (hd1.trans_lt hy1)
  have H2 : dist (rankFamily p (U y)) (rankFamily p y) < ε/2 :=
    (Real.rpow_lt_rpow_iff dist_nonneg (half_pos hε).le hp0).mp (hd2.trans_lt hy2)
  exact (dist_triangle_left _ _ (rankFamily p (U y))).trans_lt
    (by linarith [H1,H2])

/-- Joint finite-family convergence transfers to the ranked paths with
the same Skorokhod topology. -/
theorem j1Tendsto_rankFamily_fintype {J : Type*} [Fintype J] {p : ℝ} (hp : 1 ≤ p)
    {f : ℕ → ℝ≥0 → J → ℝ} {g : ℝ≥0 → J → ℝ}
    (hg : IsCadlag g) (h : J1Tendsto f g) :
    J1Tendsto (fun n t => rankFamily p (f n t)) (fun t => rankFamily p (g t)) :=
  h.comp hg (continuous_rankFamily_fintype hp)

/-- A joint finite-family path limit gives its ranked path limit in the
power norm, while retaining the joint marks. -/
theorem tendstoInLawJoint_rankFamily_fintype
    {J M Ω Ω' : Type*} [Fintype J] [MeasurableSpace Ω] [MeasurableSpace Ω']
    [TopologicalSpace M] [PolishSpace M] [MeasurableSpace M] [BorelSpace M]
    {μ : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (μ n)] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] {Y : ℕ → Ω → ℝ≥0 → J → ℝ} {S : ℕ → Ω → M}
    {Z : Ω' → ℝ≥0 → J → ℝ} {R : Ω' → M} {p : ℝ} (hp : 1 ≤ p)
    (h : TendstoInLawJoint atTop μ Y S ν Z R) :
    TendstoInLawJoint atTop μ (fun n w t => rankFamily p (Y n w t)) S ν
      (fun w t => rankFamily p (Z w t)) R :=
  h.postcomp (continuous_rankFamily_fintype hp)

end GrowthFragmentationMartingales.T68
