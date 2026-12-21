/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.RestartBirth
public import GrowthFragmentationMartingales.Proofs.T68R.CellPaths
public import PlanarMapsGrowthFragmentations.Paths.LawApprox

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

private noncomputable def heldClockFun (c : ℝ≥0 ≃o ℝ≥0) (r d : ℝ≥0) (t : ℝ≥0) : ℝ≥0 :=
  if t < r then (d + c r) / r * t else d + c t

private theorem heldClockFun_lt {c : ℝ≥0 ≃o ℝ≥0} {r d t : ℝ≥0} (ht : t < r) :
    heldClockFun c r d t < d + c r := by
  have hr := zero_le.trans_lt ht
  have hc : 0 < c r := c.map_bot.symm.trans_lt (c.strictMono hr)
  rw [heldClockFun, ite_eq_left ht]
  simpa only [div_mul_cancel₀ _ hr.ne'] using
    mul_lt_mul_of_pos_left ht (div_pos (zero_le.trans_lt (lt_add_of_pos_right d hc)) hr)

private theorem heldClockFun_strictMono (c : ℝ≥0 ≃o ℝ≥0) {r : ℝ≥0} (hr : 0 < r)
    (d : ℝ≥0) : StrictMono (heldClockFun c r d) := by
  intro t s hts
  by_cases hs : s < r
  · have hc : 0 < c r := c.map_bot.symm.trans_lt (c.strictMono hr)
    simp only [heldClockFun, ite_eq_left hs, ite_eq_left (hts.trans hs)]
    exact mul_lt_mul_of_pos_left hts (div_pos (zero_le.trans_lt (lt_add_of_pos_right d hc)) hr)
  · rw [show heldClockFun c r d s = d + c s by rw [heldClockFun, ite_eq_right hs]]
    by_cases ht : t < r
    · exact (heldClockFun_lt ht).trans_le (add_le_add_right (c.monotone (le_of_not_gt hs)) d)
    · rw [heldClockFun, ite_eq_right ht]
      exact add_lt_add_right (c.strictMono hts) d

private theorem heldClockFun_surjective (c : ℝ≥0 ≃o ℝ≥0) {r : ℝ≥0} (hr : 0 < r)
    (d : ℝ≥0) : Function.Surjective (heldClockFun c r d) := by
  intro s
  have hc : 0 < c r := c.map_bot.symm.trans_lt (c.strictMono hr)
  have hd : 0 < d + c r := zero_le.trans_lt (lt_add_of_pos_right d hc)
  by_cases hs : s < d + c r
  · refine ⟨r / (d + c r) * s, ?_⟩
    have H : r / (d + c r) * s < r := by
      simpa only [div_mul_cancel₀ _ hd.ne'] using mul_lt_mul_of_pos_left hs (div_pos hr hd)
    rw [heldClockFun, ite_eq_left H]
    field_simp
  · have hr' : r ≤ c.symm (s - d) :=
      (c.le_iff_le).mp (by rw [c.apply_symm_apply]; exact le_tsub_of_add_le_left (le_of_not_gt hs))
    refine ⟨c.symm (s - d), ?_⟩
    rw [heldClockFun, ite_eq_right hr'.not_gt, c.apply_symm_apply, add_tsub_cancel_of_le]
    exact (le_add_of_nonneg_right zero_le).trans (le_of_not_gt hs)

private noncomputable def heldClock (c : ℝ≥0 ≃o ℝ≥0) {r : ℝ≥0} (hr : 0 < r)
    (d : ℝ≥0) : ℝ≥0 ≃o ℝ≥0 :=
  (heldClockFun_strictMono c hr d).orderIsoOfSurjective _ (heldClockFun_surjective c hr d)

/-- A restarted coordinate may hold its initial size until the next
uniform layer. Removing a vanishing hold time in the age path preserves
the (J_1) limit. Its value at age zero is preserved exactly. -/
theorem j1Tendsto_hold_initial {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ}
    (h : J1Tendsto f g) (hg : IsCadlag g) {d : ℕ → ℝ≥0} (hd : Tendsto d atTop (𝓝 0)) :
    J1Tendsto (fun n t => f n (t - d n)) g := by
  obtain ⟨c, hc, hfg⟩ := h
  let r (n : ℕ) : ℝ≥0 := (↑(n + 1) : ℝ≥0)⁻¹
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr0 : Tendsto r atTop (𝓝 0) := by
    apply NNReal.tendsto_coe.mp
    simpa [r, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto
      (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hcr : Tendsto (fun n => c n (r n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hc (ε / 2) (half_pos hε),
      Metric.tendsto_nhds.mp hr0 (ε / 2) (half_pos hε)] with n hcn hrn
    have H : dist (c n (r n)) (r n) < ε / 2 := by
      simpa only [id_eq, dist_comm] using hcn (r n)
    exact (dist_triangle _ (r n) _).trans_lt (by linarith)
  have hdc : Tendsto (fun n => d n + c n (r n)) atTop (𝓝 0) := by simpa using hd.add hcr
  let C (n : ℕ) := heldClock (c n) (hr n) (d n)
  have hC (n : ℕ) (t : ℝ≥0) : C n t = heldClockFun (c n) (r n) (d n) t := rfl
  refine ⟨C, ?_, ?_⟩
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨e, he, heε⟩ : ∃ e : ℝ≥0, 0 < e ∧ (e : ℝ) ≤ ε / 3 :=
      ⟨⟨ε / 3, by positivity⟩, NNReal.coe_pos.mp (show 0 < ε / 3 by positivity), le_rfl⟩
    filter_upwards [Metric.tendstoUniformly_iff.mp hc e (by exact_mod_cast he),
      hr0.eventually (gt_mem_nhds he), hd.eventually (gt_mem_nhds he), hdc.eventually (gt_mem_nhds he)]
      with n hc' hr' hd' hdc' t
    rw [hC, id_eq]
    by_cases ht : t < r n
    · have hsmall := (heldClockFun_lt (c := c n) (d := d n) ht).trans hdc'
      have ht' : t < e := ht.trans hr'
      have H₁ : dist t 0 < (e : ℝ) := by simpa [NNReal.dist_eq] using NNReal.coe_lt_coe.mpr ht'
      have H₂ : dist 0 (heldClockFun (c n) (r n) (d n) t) < (e : ℝ) := by
        rw [dist_comm]
        simpa [NNReal.dist_eq] using NNReal.coe_lt_coe.mpr hsmall
      exact (dist_triangle _ 0 _).trans_lt (by linarith)
    · rw [heldClockFun, ite_eq_right ht]
      have h := dist_triangle t (c n t) (d n + c n t)
      have hc'' : dist t (c n t) < (e : ℝ) := hc' t
      have hd' : dist (c n t) (d n + c n t) < e := by
        rw [dist_comm (c n t), NNReal.dist_eq, NNReal.coe_add, add_sub_cancel_right,
          abs_of_nonneg (show 0 ≤ (d n : ℝ) from (d n).2)]
        exact NNReal.coe_lt_coe.mpr hd'
      exact h.trans_lt (by linarith)
  · intro T
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨s, hs, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      ((hg.isRightContinuous 0).tendsto (Metric.ball_mem_nhds (g 0) (show 0 < ε / 3 by positivity)))
    have hnear (u : ℝ≥0) (hu : u < s) : dist (g u) (g 0) < ε / 3 := by
      rcases eq_or_lt_of_le (show 0 ≤ u from zero_le) with h | h
      · rw [← h]
        rw [dist_self]
        positivity
      · exact hsmall ⟨h, hu⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hfg (max T 1)) (ε / 3) (by positivity),
      hr0.eventually (gt_mem_nhds (lt_min hs zero_lt_one))] with n hn hrn t ht
    rw [hC]
    by_cases ht' : t < r n
    · let u := (c n).symm (heldClockFun (c n) (r n) (d n) t - d n)
      have hh := heldClockFun_lt (c := c n) (d := d n) ht'
      have hu : u ≤ r n := (c n).le_iff_le.mp (by
        rw [show (c n) u = _ from (c n).apply_symm_apply _]
        exact tsub_le_iff_right.mpr (hh.le.trans_eq (add_comm _ _)))
      have H := hn u (hu.trans ((hrn.trans_le (min_le_right _ _)).le.trans (le_max_right _ _)))
      have h₁ := hnear u (hu.trans_lt (hrn.trans_le (min_le_left _ _)))
      have h₂ := hnear t (ht'.trans (hrn.trans_le (min_le_left _ _)))
      have he : c n u = heldClockFun (c n) (r n) (d n) t - d n := (c n).apply_symm_apply _
      rw [he] at H
      have h₃ := dist_triangle (g 0) (g u) (f n (heldClockFun (c n) (r n) (d n) t - d n))
      rw [dist_comm (g 0) (g u)] at h₃
      exact (dist_triangle _ (g 0) _).trans_lt (by linarith)
    · rw [heldClockFun, ite_eq_right ht', add_tsub_cancel_left]
      exact (hn t (ht.trans (le_max_left _ _))).trans (by linarith)

/-- A uniformly negligible error on each compact interval preserves the
same (J_1) limit. -/
theorem j1Tendsto_of_compact_uniform_error {E : Type*} [PseudoMetricSpace E]
    {f y : ℕ → ℝ≥0 → E} {g : ℝ≥0 → E} (hf : J1Tendsto f g)
    (h : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε →
      ∀ᶠ n in atTop, ∀ t ≤ T, dist (f n t) (y n t) < ε) :
    J1Tendsto y g := by
  obtain ⟨clock, hc, hfg⟩ := hf
  refine ⟨clock, hc, fun T => ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [h (T + 1) (ε / 2) (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp (hfg T) (ε / 2) (half_pos hε),
    Metric.tendstoUniformly_iff.mp hc 1 zero_lt_one] with n hn hfg' hct t ht
  have H := hct t
  rw [id_eq, NNReal.dist_eq, abs_lt] at H
  have ht' : clock n t ≤ T + 1 := by
    have H' : (t : ℝ) ≤ T := NNReal.coe_le_coe.mpr ht
    apply NNReal.coe_le_coe.mp
    push_cast
    linarith [H.1]
  exact (dist_triangle _ (f n (clock n t)) _).trans_lt (by linarith [hn _ ht', hfg' _ ht])

open Corollary19Node

/-- Apply the partial-prefix estimate on its own coordinate and
preserve the mother's split activation. The uniform-layer restart
is delayed within the daughter age, whereas the daughter enters the
ranked sample at the peel's matched activation. -/
theorem j1Tendsto_parent_and_daughter_of_partialPrefix
    {P : ℕ → ℝ≥0 → ℝ} {Q : ℝ≥0 → ℝ} (hP : ∀ n, IsCadlag (P n)) (hQ : IsCadlag Q)
    {clock : ℕ → ℝ≥0 ≃o ℝ≥0} (hclock : TendstoUniformly (fun n t => clock n t) id atTop)
    (hparent : ∀ T : ℝ≥0, TendstoUniformlyOn (fun n t => P n (clock n t)) Q atTop (Iic T))
    {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ}
    (h : J1Tendsto f g) (hf : ∀ n, IsCadlag (f n)) (hg : IsCadlag g)
    {x : ℕ → ℝ≥0} {z : ℝ≥0} (hz : 0 < z) (hx : Tendsto x atTop (𝓝 z))
    (θ : ℝ) {d delay : ℕ → ℝ≥0} {b : ℝ≥0} (hd : Tendsto d atTop (𝓝 b)) (hb : 0 < b)
    (hdelay : Tendsto delay atTop (𝓝 0)) (hmatch : ∀ᶠ n in atTop, clock n b = d n)
    {Y : ℕ → ℝ≥0 → ℝ}
    (hbefore : ∀ n t, t < d n → Y n t = 0)
    (hafter : ∀ n t, d n ≤ t → delay n < x n ^ (1 - θ) * (t - d n) →
      Y n t = (x n : ℝ) * f n (x n ^ (1 - θ) * (t - d n) - delay n))
    (hpartial : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ t ≤ T,
      d n ≤ t → x n ^ (1 - θ) * (t - d n) ≤ delay n →
      dist ((x n : ℝ) * f n 0) (Y n t) < ε)
    (hcommon : ∀ t, drop Q t ≠ 0 →
      drop (fromBirth b (fun u => (z : ℝ) * g (z ^ (1 - θ) * u))) t ≠ 0 → t = b) :
    J1Tendsto (fun n t (daughter : Bool) => if daughter then Y n t else P n t)
      (fun t (daughter : Bool) => if daughter then
        fromBirth b (fun u => (z : ℝ) * g (z ^ (1 - θ) * u)) t else Q t) := by
  let f' (n : ℕ) (u : ℝ≥0) := f n (u - delay n)
  have hc' (n : ℕ) : IsCadlag (f' n) := by
    have H := isCadlag_fromBirth (delay n) (f := fun t => f n t - f n 0)
      ((hf n).sub IsCadlag.const)
    have H' := H.add (IsCadlag.const (c := f n 0))
    convert H' using 1
    funext t
    by_cases ht : delay n ≤ t
    · simp [f', fromBirth, ht]
    · simp [f', fromBirth, ht, tsub_eq_zero_of_le (le_of_not_ge ht)]
  let Y' (n : ℕ) := fromBirth (d n) (fun t => (x n : ℝ) * f' n (x n ^ (1 - θ) * t))
  have hJ' : J1Tendsto f' g := j1Tendsto_hold_initial h hg hdelay
  have hY' (n : ℕ) : IsCadlag (Y' n) := isCadlag_fromBirth _ (IsCadlag.const.mul
    (isCadlag_mul_time (hc' n) _))
  have hZ : IsCadlag (fromBirth b (fun u => (z : ℝ) * g (z ^ (1 - θ) * u))) :=
    isCadlag_fromBirth _ (IsCadlag.const.mul (isCadlag_mul_time hg _))
  have H := j1Tendsto_parent_and_restarted_daughter hP hQ hclock hparent hJ' hg hz hx θ hd hb hmatch
    hY' hZ hcommon
  refine j1Tendsto_of_compact_uniform_error H fun T ε hε => ?_
  filter_upwards [hpartial T (ε / 2) (half_pos hε)] with n hn t ht
  refine lt_of_le_of_lt ((dist_pi_le_iff (half_pos hε).le).mpr fun j => ?_) (half_lt_self hε)
  cases j
  · simp [le_of_lt (half_pos hε)]
  · change dist (Y' n t) (Y n t) ≤ ε / 2
    by_cases hd' : d n ≤ t
    · by_cases hdelay' : x n ^ (1 - θ) * (t - d n) ≤ delay n
      · simpa only [Y', fromBirth, ite_eq_left hd', f', tsub_eq_zero_of_le hdelay'] using
          (hn t ht hd' hdelay').le
      · rw [hafter n t hd' (lt_of_not_ge hdelay')]
        simp [Y', fromBirth, hd', f', le_of_lt (half_pos hε)]
    · rw [hbefore n t (lt_of_not_ge hd')]
      simp [Y', fromBirth, hd', le_of_lt (half_pos hε)]

/-- Uniform-in-probability partial-prefix estimates suffice at a law
step. On the good event the actual path agrees with the held restarted
path outside the partial prefix. No independence of the prefix error,
the birth data, or the rest of the history is needed. -/
theorem tendstoInLaw_of_partialPrefix_error
    {W W' E : Type*} [MeasurableSpace W] [MeasurableSpace W']
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    {μ : ℕ → Measure W} {ν : Measure W'} [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    {Y A : ℕ → W → ℝ≥0 → E} {Z : W' → ℝ≥0 → E}
    (hY : TendstoInLaw atTop μ Y ν Z) (hA : ∀ n, AEPath (μ n) (A n))
    (inPrefix : ℕ → W → ℝ≥0 → Prop) (bad : ℕ → Set W)
    (hagree : ∀ n, ∀ᵐ w ∂μ n, w ∉ bad n → ∀ t, ¬ inPrefix n w t → A n w t = Y n w t)
    (hbad : Tendsto (fun n => μ n (bad n)) atTop (𝓝 0))
    (hprefix : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε →
      Tendsto (fun n => μ n {w | ∃ t ≤ T, inPrefix n w t ∧ ε < dist (Y n w t) (A n w t)})
        atTop (𝓝 0)) :
    TendstoInLaw atTop μ A ν Z := by
  refine TendstoInLaw.slutsky hY hA fun T ε hε => ?_
  let B (n : ℕ) := {w | ∃ t ≤ T, inPrefix n w t ∧ ε < dist (Y n w t) (A n w t)}
  have H := hbad.add (hprefix T ε hε)
  rw [zero_add] at H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ => zero_le) fun n => ?_
  refine (measure_mono_ae ?_).trans (measure_union_le (bad n) (B n))
  filter_upwards [hagree n] with w hw ⟨t, ht, hdist⟩
  by_cases hb : w ∈ bad n
  · exact Or.inl hb
  · refine Or.inr ⟨t, ht, ?_, hdist⟩
    by_contra hn
    rw [hw hb t hn, dist_self] at hdist
    exact hε.not_gt hdist

end GrowthFragmentationMartingales.T68R
