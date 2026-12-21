/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.CellPaths
public import GrowthFragmentationMartingales.Proofs.S42.Extinction
public import Mathlib.MeasureTheory.Integral.Indicator

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology Classical

namespace GrowthFragmentationMartingales.T68R

/-- If every discarded label in a chosen finite set is small, the
ranking error is bounded by the size of that set and the power tail
outside it. The labels erased outside the finite set are arbitrary. -/
theorem dist_rankFamily_mask_rpow_le_finset {J : Type*} {p : ℝ} (hp : 1 ≤ p)
    (F : Finset J) (x : J → ℝ) (hx : ∀ j, 0 ≤ x j) (hs : Summable fun j => x j ^ p)
    (keep : J → Prop) [DecidablePred keep] {b : ℝ} (hb : 0 ≤ b)
    (hkeep : ∀ j ∈ F, ¬ keep j → x j ≤ b) :
    dist (rankFamily p (fun j => if keep j then x j else 0)) (rankFamily p x) ^ p ≤
      (F.card : ℝ) * b ^ p + ∑' j : {j // j ∉ F}, x j.val ^ p := by
  let z (j : J) := if keep j then x j else 0
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hz (j : J) : 0 ≤ z j := by unfold z; split <;> simp [hx]
  have hzx (j : J) : z j ≤ x j := by unfold z; split <;> simp [hx]
  have hzp (j : J) : z j ^ p ≤ x j ^ p := Real.rpow_le_rpow (hz j) (hzx j) hp0.le
  have hZ : Summable (fun j => z j ^ p) :=
    hs.of_nonneg_of_le (fun j => Real.rpow_nonneg (hz j) _) hzp
  have H := T68.dist_rankFamily_rpow_le_of_le hp x z hz hzx hs
  rw [dist_comm, ← hs.tsum_sub hZ, ← (hs.sub hZ).sum_add_tsum_subtype_compl F] at H
  refine H.trans (add_le_add ?_ ?_)
  · rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro j hj
    by_cases h : keep j
    · simp [z, h, Real.rpow_nonneg hb]
    · simpa only [z, ite_eq_right h, Real.zero_rpow hp0.ne', sub_zero] using
        Real.rpow_le_rpow (hx j) (hkeep j hj h) hp0.le
  · exact (hs.sub hZ).subtype _ |>.tsum_le_tsum
      (fun j => sub_le_self _ (Real.rpow_nonneg (hz j.val) _)) (hs.subtype _)

/-- Finite-label retention and small complementary power imply uniform
approximation by erased paths on each bounded time interval. -/
theorem tendstoUniformlyOn_rankFamily_mask {J : Type*} {p : ℝ} (hp : 1 ≤ p)
    (x : J → ℝ≥0 → ℝ) (keep : ℕ → J → ℝ≥0 → Prop)
    [∀ k j t, Decidable (keep k j t)] (T : ℝ≥0)
    (hx : ∀ j t, 0 ≤ x j t) (hs : ∀ t ≤ T, Summable fun j => x j t ^ p)
    (htail : ∀ b : ℝ, 0 < b → ∃ F : Finset J, ∀ t ≤ T, (∑' j : {j // j ∉ F}, x j.val t ^ p) ≤ b)
    (hkeep : ∀ (F : Finset J) (b : ℝ), 0 < b →
      ∀ᶠ k in atTop, ∀ t ≤ T, ∀ j ∈ F, ¬ keep k j t → x j t ≤ b) :
    TendstoUniformlyOn (fun k t => rankFamily p fun j => if keep k j t then x j t else 0)
      (fun t => rankFamily p fun j => x j t) atTop (Iic T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨F, hF⟩ := htail (ε ^ p / 3) (by positivity)
  let a := ε ^ p / (3 * ((F.card : ℝ) + 1))
  have ha : 0 < a := by dsimp [a]; positivity
  let b := a ^ p⁻¹
  have hb : 0 < b := Real.rpow_pos_of_pos ha _
  have hb' : b ^ p = a := Real.rpow_inv_rpow ha.le hp0.ne'
  filter_upwards [hkeep F b hb] with k hk t ht
  rw [dist_comm]
  apply (Real.rpow_lt_rpow_iff dist_nonneg hε.le hp0).mp
  have H := dist_rankFamily_mask_rpow_le_finset hp F (fun j => x j t) (fun j => hx j t) (hs t ht)
    (fun j => keep k j t) hb.le (hk t ht)
  refine H.trans_lt ?_
  have hB : ((F.card : ℝ) + 1) * a = ε ^ p / 3 := by dsimp [a]; field_simp
  rw [hb']
  linarith [hF t ht, Real.rpow_pos_of_pos hε p]


/-- Every cell prefix ending at a living time has a positive uniform
lower bound. The relevant driver times lie in a compact interval. -/
theorem exists_cellProcess_pos_lower_bound {α x : ℝ} {y : Path} {ζ : ℝ≥0∞}
    (hy : IsCadlag y) {T : ℝ≥0} (hT : 0 < cellProcess α x y ζ T) :
    ∃ b : ℝ, 0 < b ∧ ∀ t ≤ T, b ≤ cellProcess α x y ζ t := by
  have hx : 0 < x := by
    by_contra hn
    simp [cellProcess, hn] at hT
  let a := N5.clockScale α x
  let V := LampertiPath.inverseClock (-α) y (a * T)
  have ht := (N5.cellProcess_pos_iff hy hx T).mp hT
  have H := N5.inverseClock_lt_lifetime hy ht
  obtain ⟨L, hL⟩ := (isBounded_iff_bddBelow_bddAbove.mp
    (isBounded_image_of_isCadlag_of_isCompact hy (isCompact_Icc (a := 0) (b := V)))).1
  refine ⟨x * Real.exp L, mul_pos hx (Real.exp_pos _), fun t ht' => ?_⟩
  have hs : a * t ≤ a * T := mul_le_mul_of_nonneg_left ht' (by positivity)
  have hlive : ((a * t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y ζ :=
    (ENNReal.coe_le_coe.mpr hs).trans_lt ht
  have hv := (LampertiPath.strictMonoOn_inverseClock hy).monotoneOn
    (N5.inverseClock_lt_lifetime hy hlive) H hs
  rw [N5.cellProcess_eq_inverse hy hx, ite_eq_left hlive]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hL (mem_image_of_mem y ⟨zero_le, hv⟩))) hx.le

/-- A cell is retained until the observation age if it and each
ancestor stayed above the cutoff up to the corresponding birth. -/
@[expose] def cellRetainedAtAge (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (b : ℝ) :
    Ulam → ℝ≥0 → Prop
  | [], t => ∀ s ≤ t, b < cell α x y ζ [] s
  | j :: u, t =>
    (∀ s ≤ t, b < cell α x y ζ (j :: u) s) ∧
      cellRetainedAtAge α x y ζ b u (negJumpTime (cell α x y ζ u) j).toNNReal

/-- At each living observation, the whole ancestral chain is retained
by every sufficiently small positive cutoff. -/
theorem exists_cellRetainedAtAge_of_pos {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    (hy : ∀ u, IsCadlag (y u)) (u : Ulam) {t : ℝ≥0} (ht : 0 < cell α x y ζ u t) :
    ∃ b : ℝ, 0 < b ∧ ∀ a ≤ b, cellRetainedAtAge α x y ζ a u t := by
  classical
  induction u generalizing t with
  | nil =>
    obtain ⟨b, hb, H⟩ := exists_cellProcess_pos_lower_bound (hy []) ht
    exact ⟨b / 2, half_pos hb, fun a ha s hs => (ha.trans_lt (half_lt_self hb)).trans_le (H s hs)⟩
  | cons j u ih =>
    let f := cell α x y ζ u
    have H₀ : 0 < cellProcess α (negJumpSize f j) (y (j :: u)) (ζ (j :: u)) t := ht
    obtain ⟨b, hb, H⟩ := exists_cellProcess_pos_lower_bound (hy (j :: u)) H₀
    have hj : negJumpTime f j ≠ ⊤ := by
      intro he
      have hh : ¬ ∃ s, IsRankedNegJump f j s := fun hs =>
        (N6.negJumpTime_ne_top_iff.mpr hs) he
      rw [negJumpSize, ite_eq_right hh] at H₀
      simp [cellProcess] at H₀
    obtain ⟨b', hb', H'⟩ := ih (N28.pos_at_negJumpTime (ENNReal.coe_toNNReal hj).symm)
    refine ⟨min (b / 2) b', lt_min (half_pos hb) hb', fun a ha => ?_⟩
    exact ⟨fun s hs => ((ha.trans (min_le_left _ _)).trans_lt (half_lt_self hb)).trans_le (H s hs),
      H' a (ha.trans (min_le_right _ _))⟩


private theorem exists_cellProcess_lower_bound_before_large
    {α x : ℝ} {y : Path} {ζ : ℝ≥0∞} (hy : IsCadlag y) (hd : Tendsto y atTop atBot)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ t, ε ≤ cellProcess α x y ζ t →
      ∀ s ≤ t, b ≤ cellProcess α x y ζ s := by
  by_cases hx : 0 < x
  · obtain ⟨U, hU⟩ := eventually_atTop.mp (hd.eventually_lt_atBot (Real.log (ε / x)))
    obtain ⟨L, hL⟩ := (isBounded_iff_bddBelow_bddAbove.mp
      (isBounded_image_of_isCadlag_of_isCompact hy (isCompact_Icc (a := 0) (b := U)))).1
    refine ⟨x * Real.exp L, mul_pos hx (Real.exp_pos _), fun t ht s hs => ?_⟩
    let a := N5.clockScale α x
    have H := (N5.cellProcess_pos_iff hy hx t).mp (hε.trans_le ht)
    have hV : LampertiPath.inverseClock (-α) y (a * t) < U := by
      by_contra! hV
      have h := Real.exp_lt_exp.mpr (hU _ hV)
      rw [Real.exp_log (div_pos hε hx)] at h
      rw [N5.cellProcess_eq_inverse hy hx, ite_eq_left H] at ht
      exact ht.not_gt ((mul_lt_mul_of_pos_left h hx).trans_eq (mul_div_cancel₀ _ hx.ne'))
    have hst : a * s ≤ a * t := mul_le_mul_of_nonneg_left hs (by positivity)
    have hS : ((a * s : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y ζ :=
      (ENNReal.coe_le_coe.mpr hst).trans_lt H
    have hv := (LampertiPath.strictMonoOn_inverseClock hy).monotoneOn
      (N5.inverseClock_lt_lifetime hy hS) (N5.inverseClock_lt_lifetime hy H) hst
    rw [N5.cellProcess_eq_inverse hy hx, ite_eq_left hS]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (hL (mem_image_of_mem y ⟨zero_le, hv.trans hV.le⟩))) hx.le
  · refine ⟨1, one_pos, fun t ht => ?_⟩
    have he : cellProcess α x y ζ t = 0 := by simp [cellProcess, hx]
    exact (hε.not_ge (he ▸ ht)).elim

/-- For drivers drifting to minus infinity, a label of size at least
`ε` is protected by a positive cutoff uniformly over its observation
ages. Earlier generations are tested at their fixed birth ages. -/
theorem exists_cellRetainedAtAge_before_large {α x : ℝ} {y : Ulam → Path}
    {ζ : Ulam → ℝ≥0∞} (hy : ∀ u, IsCadlag (y u)) (hd : ∀ u, Tendsto (y u) atTop atBot)
    (u : Ulam) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ t, ε ≤ cell α x y ζ u t → ∀ a ≤ b, cellRetainedAtAge α x y ζ a u t := by
  classical
  cases u with
  | nil =>
    obtain ⟨b, hb, H⟩ := exists_cellProcess_lower_bound_before_large (α := α) (x := x)
      (ζ := ζ []) (hy []) (hd []) hε
    exact ⟨b / 2, half_pos hb, fun t ht a ha s hs =>
      (ha.trans_lt (half_lt_self hb)).trans_le (H t ht s hs)⟩
  | cons j u =>
    let f := cell α x y ζ u
    by_cases hj : negJumpTime f j = ⊤
    · refine ⟨1, one_pos, fun t ht => ?_⟩
      have hh : ¬ ∃ s, IsRankedNegJump f j s := fun hs =>
        (N6.negJumpTime_ne_top_iff.mpr hs) hj
      change ε ≤ cellProcess α (negJumpSize f j) (y (j :: u)) (ζ (j :: u)) t at ht
      rw [negJumpSize, ite_eq_right hh] at ht
      have he : cellProcess α 0 (y (j :: u)) (ζ (j :: u)) t = 0 := by simp [cellProcess]
      exact (hε.not_ge (he ▸ ht)).elim
    · obtain ⟨b, hb, H⟩ := exists_cellProcess_lower_bound_before_large
        (α := α) (x := negJumpSize f j) (ζ := ζ (j :: u)) (hy (j :: u)) (hd (j :: u)) hε
      obtain ⟨b', hb', H'⟩ := exists_cellRetainedAtAge_of_pos hy u
        (N28.pos_at_negJumpTime (ENNReal.coe_toNNReal hj).symm)
      refine ⟨min (b / 2) b', lt_min (half_pos hb) hb', fun t ht a ha => ?_⟩
      exact ⟨fun s hs => ((ha.trans (min_le_left _ _)).trans_lt (half_lt_self hb)).trans_le (H t ht s hs),
        H' a (ha.trans (min_le_right _ _))⟩

/-- Uniform retention at large ages and compact power-tail control give
a locally uniform ranked approximation. -/
theorem tendstoUniformlyOn_rankFamily_cellRetainedAtAge_of_retention
    {α x p : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    (hprotect : ∀ (u : Ulam) (ε : ℝ), 0 < ε →
      ∃ a : ℝ, 0 < a ∧ ∀ t, ε ≤ cell α x y ζ u t → ∀ b ≤ a, cellRetainedAtAge α x y ζ b u t)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (T : ℝ≥0)
    (hs : ∀ t ≤ T, Summable fun u => cellAt α x y ζ u t ^ p)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ F : Finset Ulam, ∀ t ≤ T,
      (∑' u : {u // u ∉ F}, cellAt α x y ζ u.val t ^ p) ≤ ε) :
    TendstoUniformlyOn (fun k t => rankFamily p fun u : Ulam =>
      if cellRetainedAtAge α x y ζ (b k) u (t - (birthTime α x y ζ u).toNNReal)
      then cellAt α x y ζ u t else 0)
      (fun t => rankFamily p fun u : Ulam => cellAt α x y ζ u t) atTop (Iic T) := by
  classical
  refine tendstoUniformlyOn_rankFamily_mask hp
    (fun u t => cellAt α x y ζ u t)
    (fun k u t => cellRetainedAtAge α x y ζ (b k) u (t - (birthTime α x y ζ u).toNNReal))
    T (fun u t => N26.cellAt_nonneg hx y ζ u t) hs htail ?_
  intro F ε hε
  have H (u : Ulam) : ∀ᶠ k in atTop, ∀ t : ℝ≥0,
      ε ≤ cellAt α x y ζ u t →
        cellRetainedAtAge α x y ζ (b k) u (t - (birthTime α x y ζ u).toNNReal) := by
    obtain ⟨a, ha, h⟩ := hprotect u ε hε
    filter_upwards [hb.eventually_le_const ha] with k hk t ht
    apply h _ _ _ hk
    unfold cellAt at ht
    split at ht
    · exact ht
    · exact (hε.not_ge ht).elim
  have HF := (Filter.eventually_all_finite F.finite_toSet).mpr (fun u _ => H u)
  filter_upwards [HF] with k hk t _ u hu hu'
  exact le_of_lt (lt_of_not_ge fun hlarge => hu' (hk u hu t hlarge))


/-- Under drift to minus infinity and compact power-tail control, the
ancestry cutoff gives a locally uniform ranked approximation. -/
theorem tendstoUniformlyOn_rankFamily_cellRetainedAtAge
    {α x p : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    (hy : ∀ u, IsCadlag (y u)) (hd : ∀ u, Tendsto (y u) atTop atBot)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (T : ℝ≥0)
    (hs : ∀ t ≤ T, Summable fun u => cellAt α x y ζ u t ^ p)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ F : Finset Ulam, ∀ t ≤ T,
      (∑' u : {u // u ∉ F}, cellAt α x y ζ u.val t ^ p) ≤ ε) :
    TendstoUniformlyOn (fun k t => rankFamily p fun u : Ulam =>
      if cellRetainedAtAge α x y ζ (b k) u (t - (birthTime α x y ζ u).toNNReal)
      then cellAt α x y ζ u t else 0)
      (fun t => rankFamily p fun u : Ulam => cellAt α x y ζ u t) atTop (Iic T) := by
  exact tendstoUniformlyOn_rankFamily_cellRetainedAtAge_of_retention hp hx
    (fun u ε hε => exists_cellRetainedAtAge_before_large hy hd u hε) hb T hs htail

/-- The continuous ancestry cutoff evaluated at an absolute time. -/
@[expose] noncomputable def rankedRetainedCellPath (α x p b : ℝ)
    (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (t : ℝ≥0) : EllDec p :=
  rankFamily p fun u : Ulam =>
    if cellRetainedAtAge α x y ζ b u (t - (birthTime α x y ζ u).toNNReal)
    then cellAt α x y ζ u t else 0

/-- Under the ordinary law a summable lifetime bound gives uniform
convergence of the continuous ancestry cutoff for drifting drivers. -/
theorem ae_tendstoUniformlyOn_rankedRetainedCellPath_of_drift
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) {α x p : ℝ} (ha : c.IsAdmissible p) (hp : 1 ≤ p)
    (hx : 0 ≤ x) (hdec : ∀ᵐ w ∂μ, ∀ u, Tendsto (ξ w u) atTop atBot)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) :
    ∀ᵐ w ∂μ, ∀ T : ℝ≥0,
      TendstoUniformlyOn (fun k => rankedRetainedCellPath α x p (b k) (ξ w) (ζ w))
        (fun t => rankFamily p fun u => cellAt α x (ξ w) (ζ w) u t) atTop (Iic T) := by
  filter_upwards [hdec, ae_summable_cellAt_power_dominator hξ (α := α) ha hx,
    ae_exists_finset_cellAt_power_tail hξ (α := α) ha hx] with w hw ⟨d, hd, hD⟩ htail
  let a (t : ℝ≥0) (u : Ulam) : NNReal :=
    ⟨cellAt α x (ξ w) (ζ w) u t ^ p, Real.rpow_nonneg (N26.cellAt_nonneg hx _ _ _ _) _⟩
  have H (t : ℝ≥0) : Summable (fun u => cellAt α x (ξ w) (ζ w) u t ^ p) := by
    apply (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := a t)).mp
    exact ((ENNReal.tsum_le_tsum fun u => (ENNReal.coe_nnreal_eq (a t u)).le.trans (hD u t)).trans_lt hd).ne
  intro T
  apply tendstoUniformlyOn_rankFamily_cellRetainedAtAge hp hx
    (fun u => (hξ.isDriver u).cadlag w) hw hb T (fun t _ => H t)
  intro ε hε
  obtain ⟨F, hF⟩ := htail (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  refine ⟨F, fun t _ => (ENNReal.ofReal_le_ofReal_iff hε.le).mp ?_⟩
  rw [ENNReal.ofReal_tsum_of_nonneg
    (fun u : {u : Ulam // u ∉ F} => Real.rpow_nonneg (N26.cellAt_nonneg hx _ _ u.val t) _)
    ((H t).subtype {u | u ∉ F})]
  exact hF t

/-- All ordinary height-cell drivers with cumulant `κ_θ` drift to
minus infinity. This is the drift used for retention on large ages. -/
theorem ae_kappaTheta_drivers_tendsto_bot
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} (hξ : IsCellDriving cL ξ ζ μ) :
    ∀ᵐ w ∂μ, ∀ u, Tendsto (ξ w u) atTop atBot := by
  have hθ : θ ∈ Ioo (1 / 2 : ℝ) (3 / 2) := ⟨hq.2.2.2.1, hq.2.2.2.2.1⟩
  obtain ⟨hu, hl⟩ := P52.roots_of_kappaTheta hθ.1 hL.2.2
  have hfinite {ω : ℝ} (hω : ω ∈ Ioo θ (2 * θ + 1)) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Icc ω (ω + δ), cL.kappa x ≠ ⊤ := by
    refine ⟨(2 * θ + 1 - ω) / 2, by linarith [hω.2], fun x hx => ?_⟩
    rw [hL.2.2 _ ⟨hω.1.trans_le hx.1, by linarith [hx.2, hω.2]⟩]
    exact EReal.coe_ne_top _
  have hupper : θ + 3 / 2 ∈ Ioo θ (2 * θ + 1) := ⟨by linarith, by linarith [hθ.1]⟩
  have hlower : θ + 1 / 2 ∈ Ioo θ (2 * θ + 1) := ⟨by linarith, by linarith [hθ.1]⟩
  obtain ⟨cp, hp⟩ := existsShift_proof cL _ hu.1 hu.2.2.1 (hfinite hupper)
  obtain ⟨cm, hm⟩ := existsShift_proof cL _ hl.1 hl.2.2.1 (hfinite hlower)
  obtain ⟨_, hlevy, _⟩ := P66.perimeterJumpMeasure_eq_characteristics hq hL hp hm
  obtain ⟨hσ, _⟩ := P66.kappaThetaCell_data hθ hL
  obtain ⟨hneg, _⟩ := P66.largest_lower_Psi_neg hθ.1 hL hm
  let a := (cq c θ).toNNReal
  have ha : 0 < a := Real.toNNReal_pos.mpr (P66.cq_pos hq)
  have hc : Tendsto (fun t : ℝ≥0 => t / a) atTop atTop := by
    simpa only [div_eq_mul_inv, mul_comm, id_eq] using
      (tendsto_const_mul_atTop_of_pos (α := ℝ≥0) (inv_pos.mpr ha)).mpr tendsto_id
  rw [ae_all_iff]
  intro u
  have H : ∀ᵐ w ∂μ, Tendsto (fun t : ℝ≥0 => ξ w u (a * t)) atTop atBot :=
    P66.driver_driftsToBot_of_Psi_neg hq .largest hσ hL.1 hlevy
      (by linarith [hθ.1]) hneg (hξ.isDriver u)
  filter_upwards [H] with w hw
  simpa only [Function.comp_def, mul_div_cancel₀ _ ha.ne'] using hw.comp hc

/-- The ordinary continuous ancestry cutoff converges locally uniformly
for the cell characteristics of Theorem 6.8. -/
theorem ae_tendstoUniformlyOn_ordinary_rankedRetainedCellPath
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} (hξ : IsCellDriving cL ξ ζ μ)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) :
    ∀ᵐ w ∂μ, ∀ T : ℝ≥0,
      TendstoUniformlyOn (fun k => rankedRetainedCellPath (1 - θ) 1 (θ + 3 / 2) (b k) (ξ w) (ζ w))
        (fun t => rankFamily (θ + 3 / 2) fun u => cellAt (1 - θ) 1 (ξ w) (ζ w) u t) atTop (Iic T) := by
  have hθ : θ ∈ Ioc (1 / 2 : ℝ) (3 / 2) := ⟨hq.2.2.2.1, hq.2.2.2.2.1.le⟩
  obtain ⟨c', hc', had, _⟩ := P52.exists_admissible_kappaTheta_cell hθ
  have ha : cL.IsAdmissible (θ + 3 / 2) := (P66.kappaThetaCell_unique hθ.1 hL hc').symm ▸ had
  exact ae_tendstoUniformlyOn_rankedRetainedCellPath_of_drift hξ ha (by linarith [hθ.1])
    zero_le_one (ae_kappaTheta_drivers_tendsto_bot hq hL hξ) hb

/-- The area tilt preserves the same locally uniform ancestry
approximation. -/
theorem ae_tendstoUniformlyOn_areaTilted_rankedRetainedCellPath
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} (hξ : IsCellDriving cL ξ ζ μ)
    {Ar : Ω → Measure (ℕ → ℕ)} {P : Measure (Ω × (ℕ → ℕ))}
    (hP : IsAreaTiltedLaw 1 μ (θ + 1 / 2) Ar P)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) :
    ∀ᵐ w ∂P, ∀ T : ℝ≥0,
      TendstoUniformlyOn
        (fun k => rankedRetainedCellPath (1 - θ) 1 (θ + 3 / 2) (b k) (ξ w.1) (ζ w.1))
        (fun t => rankFamily (θ + 3 / 2) fun u => cellAt (1 - θ) 1 (ξ w.1) (ζ w.1) u t) atTop (Iic T) :=
  T68.ae_areaTilted_of_ae hP (ae_tendstoUniformlyOn_ordinary_rankedRetainedCellPath hq hL hξ hb)


/-- Almost-sure uniform approximation of càdlàg paths implies the
compact error bound in probability used by the ranked reductions. -/
theorem tendsto_measure_uniform_error_of_ae {E Ω : Type*} [MetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : ℕ → Ω → ℝ≥0 → E} {X : Ω → ℝ≥0 → E}
    (hY : ∀ n, AEPath (μ := μ) (Y n)) (hX : AEPath μ X)
    (T : ℝ≥0) (h : ∀ᵐ w ∂μ, TendstoUniformlyOn (fun n => Y n w) (X w) atTop (Iic T))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {w | ∃ t ≤ T, ε < dist (Y n w t) (X w t)}) atTop (𝓝 0) := by
  let Evt (n : ℕ) := {w | ∃ t ≤ T, ε < dist (Y n w t) (X w t)}
  let Q (n : ℕ) := ⋃ r : ℚ, {w | ε < dist (Y n w (min (Real.toNNReal r) T))
    (X w (min (Real.toNNReal r) T))}
  have hQ (n : ℕ) : NullMeasurableSet (Q n) μ :=
    .iUnion fun r => nullMeasurableSet_lt aemeasurable_const
      (((hY n).1 _).dist (hX.1 _))
  have hEq (n : ℕ) : Evt n =ᵐ[μ] Q n := by
    filter_upwards [(hY n).2, hX.2] with w hy hx
    apply propext
    constructor
    · rintro ⟨t, ht, hdist⟩
      by_cases he : t = T
      · obtain ⟨r, _, hr, _⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).mp (lt_add_one T)
        apply mem_iUnion.mpr
        exact ⟨r, by rwa [min_eq_right hr.le, ← he]⟩
      · have ht' : t < T := lt_of_le_of_ne ht he
        have hcont : Tendsto (fun s => dist (Y n w s) (X w s)) (𝓝[>] t)
            (𝓝 (dist (Y n w t) (X w t))) :=
          (hy.isRightContinuous t).tendsto.dist (hx.isRightContinuous t).tendsto
        obtain ⟨v, htv, hv⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hcont (Ioi_mem_nhds hdist))
        obtain ⟨r, _, hr, hr'⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).mp (lt_min htv ht')
        have hmin : (Real.toNNReal r) ≤ T := hr'.le.trans (min_le_right _ _)
        exact mem_iUnion.mpr ⟨r, by rw [min_eq_left hmin]; exact hv ⟨hr, hr'.trans_le (min_le_left _ _)⟩⟩
    · intro hw
      obtain ⟨r, hr⟩ := mem_iUnion.mp hw
      exact ⟨_, min_le_right _ _, hr⟩
  let M (n : ℕ) := toMeasurable μ (Q n)
  have he (n : ℕ) : Evt n =ᵐ[μ] M n := (hEq n).trans (hQ n).toMeasurable_ae_eq.symm
  have H := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (atTop : Filter ℕ)
    (μ := μ) (A := ∅) MeasurableSet.empty (fun n => measurableSet_toMeasurable μ (Q n)) ?_
  · rw [measure_empty] at H
    exact H.congr fun n => (measure_congr (he n)).symm
  · filter_upwards [h, ae_all_iff.mpr he] with w hw hw'
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hw ε hε] with n hn
    rw [← hw' n]
    refine ⟨fun ⟨t, ht, h⟩ => ?_, fun h => h.elim⟩
    exact h.not_ge (by rw [dist_comm]; exact (hn t ht).le)

end GrowthFragmentationMartingales.T68R
