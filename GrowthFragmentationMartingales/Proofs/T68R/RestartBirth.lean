/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.BirthClock
public import PlanarMapsGrowthFragmentations.Proofs.Corollary19BirthShift
public import PlanarMapsGrowthFragmentations.Paths.ClockScaling
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import PlanarMapsGrowthFragmentations.Statements.Scaling

public section

open Set Filter PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

open Corollary19Node

theorem j1Tendsto_mul_scalar {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ}
    (h : J1Tendsto f g) (hg : IsCadlag g) {x : ℕ → ℝ} {z : ℝ}
    (hx : Tendsto x atTop (𝓝 z)) :
    J1Tendsto (fun n t => x n * f n t) (fun t => z * g t) := by
  obtain ⟨clock, hc, hfg⟩ := h
  refine ⟨clock, hc, fun T => ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hT : IsCompact (Iic T) := by
    rw [← Icc_bot]
    exact isCompact_Icc
  obtain ⟨b, hb⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
    (isBounded_image_of_isCadlag_of_isCompact hg (s := Iic T) hT)
  let K := max b 1
  have hK : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
  let M := |z| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have h₁ := Metric.tendstoUniformlyOn_iff.mp (hfg T) (ε / (2 * M)) (by positivity)
  have h₂ := Metric.tendsto_nhds.mp hx (ε / (2 * K)) (by positivity)
  have h₃ := Metric.tendsto_nhds.mp hx 1 zero_lt_one
  filter_upwards [h₁, h₂, h₃] with n hn hn' hn'' t ht
  have H := hb (mem_image_of_mem g ht)
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at H
  have hxM : |x n| ≤ M := by
    have hs := abs_add_le (x n - z) z
    rw [sub_add_cancel] at hs
    rw [Real.dist_eq] at hn''
    dsimp [M]
    linarith
  have ht' := hn t ht
  rw [dist_comm, Real.dist_eq] at ht'
  rw [Real.dist_eq] at hn'
  rw [dist_comm, Real.dist_eq]
  calc
    _ = |x n * (f n (clock n t) - g t) + (x n - z) * g t| := by
      congr 1
      ring
    _ ≤ _ := abs_add_le _ _
    _ = |x n| * |f n (clock n t) - g t| + |x n - z| * |g t| := by rw [abs_mul, abs_mul]
    _ ≤ M * |f n (clock n t) - g t| + |x n - z| * K :=
      add_le_add (mul_le_mul_of_nonneg_right hxM (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (H.trans (le_max_left _ _)) (abs_nonneg _))
    _ < M * (ε / (2 * M)) + (ε / (2 * K)) * K :=
      add_lt_add (mul_lt_mul_of_pos_left ht' hM) (mul_lt_mul_of_pos_right hn' hK)
    _ = ε := by field_simp; ring

/-- A restarted daughter of converging relative mass can be put on the
parent height axis. The alignment sends the limiting birth to the
discrete split and the resulting jump sizes converge at those times. -/
theorem tendsto_restart_from_matched_birth
    {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ} (h : J1Tendsto f g) (hg : IsCadlag g)
    {x : ℕ → ℝ} {z : ℝ} (hx : Tendsto x atTop (𝓝 z))
    {a : ℕ → ℝ≥0} {A : ℝ≥0} (ha : Tendsto a atTop (𝓝 A)) (hA : 0 < A)
    {d : ℕ → ℝ≥0} {b : ℝ≥0} (hd : Tendsto d atTop (𝓝 b)) (hb : 0 < b) :
    let Y (n : ℕ) := fromBirth (d n) (fun t => x n * f n (a n * t))
    let Z := fromBirth b (fun t => z * g (A * t))
    (∃ clock : ℕ → ℝ≥0 ≃o ℝ≥0, TendstoUniformly (fun n t => clock n t) id atTop ∧
      (∀ T : ℝ≥0, TendstoUniformlyOn (fun n t => Y n (clock n t)) Z atTop (Iic T)) ∧
      ∀ᶠ n in atTop, clock n b = d n) ∧
      Tendsto (fun n => drop (Y n) (d n)) atTop (𝓝 (drop Z b)) := by
  intro Y Z
  have H := (j1Tendsto_mul_scalar h hg hx).timeScale hA ha
  refine ⟨j1Tendsto_fromBirth H hb hd, ?_⟩
  have hzero : Tendsto (fun n => f n 0) atTop (𝓝 (g 0)) := by
    obtain ⟨clock, _, hfg⟩ := h
    have H0 := hfg 0 |>.tendsto_at (show (0 : ℝ≥0) ∈ Iic 0 from le_rfl)
    have hc0 (n : ℕ) : clock n 0 = 0 := (clock n).map_bot
    simpa only [hc0] using H0
  rw [show drop Z b = -(z * g 0) by exact (drop_fromBirth_at hb _).trans (by rw [mul_zero])]
  refine ((hx.mul hzero).neg).congr' ?_
  filter_upwards [hd.eventually (Ioi_mem_nhds hb)] with n hn
  rw [show Y n = fromBirth (d n) (fun t => x n * f n (a n * t)) from rfl,
    drop_fromBirth_at (show 0 < d n from hn), mul_zero]


/-- The restarted unit path is observed at the parent height scale by
multiplying the age by the relative half-perimeter to the power
`1 - θ`. The birth alignment and the jump convergence use this same
normalized daughter path. -/
theorem tendsto_restart_from_normalized_perimeter
    {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ} (h : J1Tendsto f g) (hg : IsCadlag g)
    {x : ℕ → ℝ≥0} {z : ℝ≥0} (hz : 0 < z) (hx : Tendsto x atTop (𝓝 z))
    (θ : ℝ) {d : ℕ → ℝ≥0} {b : ℝ≥0} (hd : Tendsto d atTop (𝓝 b)) (hb : 0 < b) :
    let Y (n : ℕ) := fromBirth (d n) (fun t => (x n : ℝ) * f n (x n ^ (1 - θ) * t))
    let Z := fromBirth b (fun t => (z : ℝ) * g (z ^ (1 - θ) * t))
    (∃ clock : ℕ → ℝ≥0 ≃o ℝ≥0, TendstoUniformly (fun n t => clock n t) id atTop ∧
      (∀ T : ℝ≥0, TendstoUniformlyOn (fun n t => Y n (clock n t)) Z atTop (Iic T)) ∧
      ∀ᶠ n in atTop, clock n b = d n) ∧
      Tendsto (fun n => drop (Y n) (d n)) atTop (𝓝 (drop Z b)) :=
  tendsto_restart_from_matched_birth h hg (NNReal.continuous_coe.continuousAt.tendsto.comp hx)
    ((NNReal.continuousAt_rpow_const (y := 1 - θ) (Or.inl hz.ne')).tendsto.comp hx)
    (NNReal.rpow_pos hz) hd hb


/-- A parent and its restarted daughter converge jointly when their
common jump is the birth and the parent's clock matches the discrete
activation. The daughter's rescaling preserves that same activation. -/
theorem j1Tendsto_parent_and_restarted_daughter
    {P : ℕ → ℝ≥0 → ℝ} {Q : ℝ≥0 → ℝ} (hP : ∀ n, IsCadlag (P n)) (hQ : IsCadlag Q)
    {clock : ℕ → ℝ≥0 ≃o ℝ≥0} (hclock : TendstoUniformly (fun n t => clock n t) id atTop)
    (hparent : ∀ T : ℝ≥0, TendstoUniformlyOn (fun n t => P n (clock n t)) Q atTop (Iic T))
    {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ} (h : J1Tendsto f g) (hg : IsCadlag g)
    {x : ℕ → ℝ≥0} {z : ℝ≥0} (hz : 0 < z) (hx : Tendsto x atTop (𝓝 z))
    (θ : ℝ) {d : ℕ → ℝ≥0} {b : ℝ≥0} (hd : Tendsto d atTop (𝓝 b)) (hb : 0 < b)
    (hmatch : ∀ᶠ n in atTop, clock n b = d n) :
    let Y (n : ℕ) := fromBirth (d n) (fun t => (x n : ℝ) * f n (x n ^ (1 - θ) * t))
    let Z := fromBirth b (fun t => (z : ℝ) * g (z ^ (1 - θ) * t))
    (∀ n, IsCadlag (Y n)) → IsCadlag Z →
    (∀ t, drop Q t ≠ 0 → drop Z t ≠ 0 → t = b) →
    J1Tendsto (fun n t (daughter : Bool) => if daughter then Y n t else P n t)
      (fun t (daughter : Bool) => if daughter then Z t else Q t) := by
  intro Y Z hY hZ hcommon
  obtain ⟨⟨align, ha, halign, _⟩, hdrop⟩ :=
    tendsto_restart_from_normalized_perimeter h hg hz hx θ hd hb
  have hdaughter : J1Tendsto Y Z := ⟨align, ha, halign⟩
  have hpdrop := tendsto_drop_of_clock hP hQ hparent hmatch
  apply j1Tendsto_pi_of_shared_activation
  · intro j n
    cases j
    · exact hP n
    · exact hY n
  · intro j
    cases j
    · exact hQ
    · exact hZ
  · intro j
    cases j
    · exact ⟨clock, hclock, hparent⟩
    · exact hdaughter
  · intro i j t hij hi hj
    have H (hp : drop Q t ≠ 0) (hy : drop Z t ≠ 0) :
        ∃ ε : ℝ, 0 < ε ∧ Tendsto d atTop (𝓝 t) ∧
          (∀ᶠ n in atTop, ε < |drop (P n) (d n)| ∧ ε < |drop (Y n) (d n)|) := by
      have ht := hcommon t hp hy
      subst t
      let ε := min |drop Q b| |drop Z b| / 2
      have hpos : 0 < min |drop Q b| |drop Z b| :=
        lt_min (abs_pos.mpr hp) (abs_pos.mpr hy)
      have hlt : ε < min |drop Q b| |drop Z b| := half_lt_self hpos
      exact ⟨ε, half_pos hpos, hd,
        (hpdrop.abs.eventually_const_lt (hlt.trans_le (min_le_left _ _))).and
          (hdrop.abs.eventually_const_lt (hlt.trans_le (min_le_right _ _)))⟩
    cases i <;> cases j
    · exact (hij rfl).elim
    · obtain ⟨ε, hε, hdt, hY⟩ := H hi hj
      exact ⟨d, ε, hε, hdt, hY⟩
    · obtain ⟨ε, hε, hdt, hY⟩ := H hj hi
      exact ⟨d, ε, hε, hdt, hY.mono fun _ hn => hn.symm⟩
    · exact (hij rfl).elim


private theorem entrance_eq_of_jump_passage {b : ℝ} {f : ℝ≥0 → ℝ} {s : ℝ≥0}
    (hbefore : ∀ t < s, b < f t) (hs : f s ≤ b) :
    entrance b f (fun t => (t : ℝ≥0∞)) = s := by
  unfold entrance
  exact le_antisymm (iInf_le_of_le s (iInf_le _ hs)) (le_iInf fun t => le_iInf fun ht =>
    ENNReal.coe_le_coe.mpr (le_of_not_gt fun h => (hbefore t h).not_ge ht))

/-- The first lower cutoff is preserved exactly by the aligning clock
when the limit crosses it by a jump with a gap on each side. The
erased parent path converges with the same clock, so a daughter
born at the crossing can share the cutoff activation. -/
theorem tendsto_entrance_and_j1Tendsto_erased_of_jump_passage
    {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ} (h : J1Tendsto f g)
    {b : ℕ → ℝ} {a : ℝ} (hb : Tendsto b atTop (𝓝 a))
    {s : ℝ≥0} {δ : ℝ} (hδ : 0 < δ)
    (hbefore : ∀ t < s, a + δ ≤ g t) (hcross : g s < a - δ) :
    let τ (n : ℕ) := entrance (b n) (f n) (fun t => (t : ℝ≥0∞))
    Tendsto τ atTop (𝓝 (s : ℝ≥0∞)) ∧
      J1Tendsto (fun n t => if (t : ℝ≥0∞) < τ n then f n t else 0)
        (fun t => if t < s then g t else 0) := by
  intro τ
  obtain ⟨clock, hc, hfg⟩ := h
  have H : ∀ᶠ n in atTop, τ n = (clock n s : ℝ≥0∞) := by
    have H₁ := Metric.tendstoUniformlyOn_iff.mp (hfg s) (δ / 3) (by positivity)
    have H₂ := Metric.tendsto_nhds.mp hb (δ / 3) (by positivity)
    filter_upwards [H₁, H₂] with n hn hn'
    rw [Real.dist_eq, abs_lt] at hn'
    apply entrance_eq_of_jump_passage
    · intro t ht
      let v := (clock n).symm t
      have hv : v < s := (clock n).strictMono.lt_iff_lt.mp (by simpa [v] using ht)
      have hh := hn v hv.le
      rw [show clock n v = t from (clock n).apply_symm_apply t, Real.dist_eq, abs_lt] at hh
      linarith [hbefore v hv, hh.2, hn'.2]
    · have hh := hn s le_rfl
      rw [Real.dist_eq, abs_lt] at hh
      linarith [hh.1, hn'.1]
  constructor
  · have H' := hc.tendsto_at s
    exact (ENNReal.continuous_coe.continuousAt.tendsto.comp H').congr' (H.mono fun _ hn => hn.symm)
  · refine ⟨clock, hc, fun T => ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [H, Metric.tendstoUniformlyOn_iff.mp (hfg T) ε hε] with n hn hn' t ht
    rw [hn]
    by_cases hs : t < s
    · rw [ite_eq_left hs, ite_eq_left (ENNReal.coe_lt_coe.mpr ((clock n).strictMono hs))]
      exact hn' t ht
    · have hnot : ¬ (clock n t : ℝ≥0∞) < (clock n s : ℝ≥0∞) :=
        fun h => hs ((clock n).strictMono.lt_iff_lt.mp (ENNReal.coe_lt_coe.mp h))
      rw [ite_eq_right hs, ite_eq_right hnot, dist_self]
      exact hε

end GrowthFragmentationMartingales.T68R
