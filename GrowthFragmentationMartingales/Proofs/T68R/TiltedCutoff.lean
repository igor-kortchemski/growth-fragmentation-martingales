/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.CellCutoff
public import GrowthFragmentationMartingales.Proofs.T68R.GenerationPaths

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

private theorem exists_small_pos_nat_inv {a : ℝ} (ha : 0 < a) :
    ∃ n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) < a :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const ha).exists

private theorem prefixLowerBound_of_rat {f : Path}
    (hf : ∀ t, ContinuousWithinAt f (Ioi t) t)
    {ε b : ℝ} (h : ∀ r q : ℚ, (r : ℝ).toNNReal ≤ (q : ℝ).toNNReal →
      ε < f ((q : ℝ).toNNReal) → b ≤ f ((r : ℝ).toNNReal))
    {t : ℝ≥0} (ht : ε < f t) :
    ∀ s ≤ t, b ≤ f s := by
  obtain ⟨v, htv, hv⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ((hf t).tendsto (Ioi_mem_nhds ht))
  obtain ⟨q, _, hq, hq'⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).mp htv
  have H := hv (show (q : ℝ).toNNReal ∈ Ioo t v from ⟨hq, hq'⟩)
  intro s hs
  by_contra! hbad
  obtain ⟨v', hsv', hv'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hf s).tendsto (Iio_mem_nhds hbad))
  obtain ⟨r, _, hr, hr'⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).mp
    (lt_min hsv' (hs.trans_lt hq))
  exact (not_lt_of_ge (h r q (hr'.le.trans (min_le_right _ _)) H))
    (hv' (show (r : ℝ).toNNReal ∈ Ioo s v' from ⟨hr, hr'.trans_le (min_le_left _ _)⟩))

/-- The uniform lower bound before a large age is preserved by the
upper tilt. A countable rational test uses only the history of the
specified generation. -/
theorem ae_upperTilted_cellPrefixLowerBound {Ω : Type} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {α p : ℝ} (hξ : IsCellDriving c ξ ζ μ) {P : Measure (Ω × (ℕ → ℕ))}
    (hP : IsTiltedLaw α 1 ξ ζ μ p P)
    (hdec : ∀ᵐ w ∂μ, ∀ u, Tendsto (ξ w u) atTop atBot) :
    ∀ᵐ w ∂P, ∀ (u : Ulam) (ε : ℝ), 0 < ε →
      ∃ b : ℝ, 0 < b ∧ ∀ t, ε ≤ cell α 1 (ξ w.1) (ζ w.1) u t →
        ∀ s ≤ t, b ≤ cell α 1 (ξ w.1) (ζ w.1) u s := by
  classical
  rw [ae_all_iff]
  intro u
  let X (w : Ω) := cell α 1 (ξ w) (ζ w) u
  let a (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let A (m n : ℕ) (r q : ℚ) : Set Ω := {w | (r : ℝ).toNNReal ≤ (q : ℝ).toNNReal →
    a m < X w (q : ℝ).toNNReal → a n ≤ X w (r : ℝ).toNNReal}
  let S := ⋂ m : ℕ, ⋃ n : ℕ, ⋂ r : ℚ, ⋂ q : ℚ, A m n r q
  have hS : MeasurableSet[genFiltration α 1 ξ ζ u.length] S := by
    refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n =>
      MeasurableSet.iInter fun r => MeasurableSet.iInter fun q => ?_
    have hX (t : ℝ≥0) : Measurable[genFiltration α 1 ξ ζ u.length] (fun w => X w t) :=
      @N21.measurable_cell_eval_generation Ω mΩ α 1 ξ ζ u.length u le_rfl t
    by_cases h : (r : ℝ).toNNReal ≤ (q : ℝ).toNNReal
    · have he : A m n r q = {w | X w (q : ℝ).toNNReal ≤ a m} ∪ {w | a n ≤ X w (r : ℝ).toNNReal} := by
        ext w
        constructor
        · intro H
          by_cases hq : a m < X w (q : ℝ).toNNReal
          · exact Or.inr (H h hq)
          · exact Or.inl (le_of_not_gt hq)
        · rintro (hn | hp) _ hq
          · exact (hq.not_ge hn).elim
          · exact hp
      rw [he]
      exact (measurableSet_le (hX _) measurable_const).union (measurableSet_le measurable_const (hX _))
    · have he : A m n r q = univ := by ext w; simp [A, h]
      rw [he]
      exact MeasurableSet.univ
  have hnull : μ Sᶜ = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hdec] with w hw
    have H (m : ℕ) : ∃ n : ℕ, ∀ r q : ℚ, w ∈ A m n r q := by
      obtain ⟨b, hb, H⟩ := exists_cellRetainedAtAge_before_large
        (α := α) (x := 1) (fun u => (hξ.isDriver u).cadlag w) hw u (ε := a m)
        (by dsimp [a]; positivity)
      obtain ⟨n, hn⟩ := exists_small_pos_nat_inv hb
      refine ⟨n, fun r q hr hq => ?_⟩
      have hh := H _ hq.le (a n) hn.le
      cases u with
      | nil => exact (hh _ hr).le
      | cons j u => exact (hh.1 _ hr).le
    exact fun h => h (by simpa only [S, mem_iInter, mem_iUnion] using H)
  filter_upwards [N28.ae_tilted_of_ae_generation hξ hP hS.compl hnull] with w hw
  have H : ∀ m : ℕ, ∃ n : ℕ, ∀ r q : ℚ, w.1 ∈ A m n r q := by
    have H' : w.1 ∈ S := not_not.mp hw
    simpa only [S, mem_iInter, mem_iUnion] using H'
  intro ε hε
  obtain ⟨m, hm⟩ := exists_small_pos_nat_inv hε
  obtain ⟨n, hn⟩ := H m
  refine ⟨a n, by dsimp [a]; positivity, fun t ht => ?_⟩
  exact prefixLowerBound_of_rat (fun t => N28.isRightContinuous_cell_all
    (fun j => (hξ.isDriver j).cadlag w.1) u t) (fun r q => hn r q) (hm.trans_le ht)


private theorem ae_upperTilted_compact_cellPowerTail {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {α p : ℝ} (ha : c.IsAdmissible p) (hα : α ≤ 0) (hξ : IsCellDriving c ξ ζ μ)
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsTiltedLaw α 1 ξ ζ μ p P) :
    ∀ᵐ w ∂P, ∀ (T : ℝ≥0) (ε : ℝ≥0∞), 0 < ε →
      ∃ F : Finset Ulam, ∀ t ≤ T,
        (∑' u : {u // u ∉ F}, ENNReal.ofReal (cellAt α 1 (ξ w.1) (ζ w.1) u.val t ^ p)) ≤ ε := by
  filter_upwards [ae_upperTilted_generationDominator ha hξ hP,
    ae_upperTilted_generationPowerTail_small ha hα hξ hP] with w hw ht
  intro T ε hε
  obtain ⟨n, hn⟩ := ht T (ε / 2) (ENNReal.div_pos hε.ne' (by simp))
  let d := generationDominator α p (ξ w.1) (ζ w.1) n
  obtain ⟨F, hF⟩ := ((ENNReal.tendsto_tsum_compl_atTop_zero (hw n).ne).eventually
    (Iio_mem_nhds (ENNReal.div_pos hε.ne' (by simp) : 0 < ε / 2))).exists
  refine ⟨F, fun t ht' => ?_⟩
  let z (u : Ulam) := ENNReal.ofReal (cellAt α 1 (ξ w.1) (ζ w.1) u t ^ p)
  let S : Set Ulam := {u | n < u.length}
  have Hz (u : Ulam) : z u ≤ S.indicator z u + d u := by
    by_cases h : u ∈ S
    · rw [indicator_of_mem h]
      exact le_self_add
    · rw [indicator_of_notMem h, zero_add]
      exact generationDominator_ge ha.2.1 (fun j => (hξ.isDriver j).cadlag w.1)
        (le_of_not_gt h) t
  change (∑' u : {u // u ∉ F}, z u.val) ≤ ε
  calc
    _ ≤ ∑' u : {u // u ∉ F}, (S.indicator z u.val + d u.val) :=
      ENNReal.tsum_le_tsum fun u => Hz u.val
    _ = _ := ENNReal.tsum_add
    _ ≤ (∑' u, S.indicator z u) + ε / 2 :=
      add_le_add (ENNReal.tsum_comp_le_tsum_of_injective Subtype.coe_injective (S.indicator z)) hF.le
    _ ≤ ε / 2 + ε / 2 := by
      rw [← tsum_subtype S z]
      exact add_le_add (hn t ht') le_rfl
    _ = ε := ENNReal.add_halves _

/-- On each bounded height interval a positive cutoff can retain only
finitely many cell labels under the upper-root tilt. -/
theorem ae_upperTilted_finite_labels_above_on_compact {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {α p : ℝ} (ha : c.IsAdmissible p) (hα : α ≤ 0) (hξ : IsCellDriving c ξ ζ μ)
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsTiltedLaw α 1 ξ ζ μ p P) :
    ∀ᵐ w ∂P, ∀ (T : ℝ≥0) (b : ℝ), 0 < b →
      {u : Ulam | ∃ t ≤ T, b ≤ cellAt α 1 (ξ w.1) (ζ w.1) u t}.Finite := by
  filter_upwards [ae_upperTilted_compact_cellPowerTail ha hα hξ hP] with w hw
  intro T b hb
  let a := ENNReal.ofReal (b ^ p)
  have ha₀ : 0 < a := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hb _)
  have haf : a ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨F, hF⟩ := hw T (a / 2) (ENNReal.div_pos ha₀.ne' (by simp))
  refine F.finite_toSet.subset ?_
  rintro u ⟨t, ht, hu⟩
  by_contra h
  have he : a ≤ ENNReal.ofReal (cellAt α 1 (ξ w.1) (ζ w.1) u t ^ p) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hb.le hu ha.2.1.le)
  have hm := ENNReal.le_tsum (f := fun v : {v : Ulam // v ∉ F} =>
      ENNReal.ofReal (cellAt α 1 (ξ w.1) (ζ w.1) v.val t ^ p)) ⟨u, h⟩
  exact (not_le_of_gt (ENNReal.half_lt_self ha₀.ne' haf)) (he.trans (hm.trans (hF t ht)))

/-- The area tilt preserves finiteness of the set of labels ever above
any specified positive cutoff. -/
theorem ae_areaTilted_finite_labels_ever_above {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) {α p r : ℝ} (ha : c.IsAdmissible p)
    {Ar : Ω → Measure (ℕ → ℕ)} {P : Measure (Ω × (ℕ → ℕ))}
    (hP : IsAreaTiltedLaw 1 μ r Ar P) {b : ℝ} (hb : 0 < b) :
    ∀ᵐ w ∂P, {u : Ulam | ∃ t, b ≤ cellAt α 1 (ξ w.1) (ζ w.1) u t}.Finite :=
  T68.ae_areaTilted_of_ae hP (ae_finite_labels_ever_above hξ ha zero_le_one hb)

private theorem cellRetainedAtAge_before_large_of_prefix {α : ℝ} {y : Ulam → Path}
    {ζ : Ulam → ℝ≥0∞} (hy : ∀ u, IsCadlag (y u))
    (h : ∀ (u : Ulam) (ε : ℝ), 0 < ε → ∃ b : ℝ, 0 < b ∧
      ∀ t, ε ≤ cell α 1 y ζ u t → ∀ s ≤ t, b ≤ cell α 1 y ζ u s)
    (u : Ulam) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ t, ε ≤ cell α 1 y ζ u t → ∀ a ≤ b, cellRetainedAtAge α 1 y ζ a u t := by
  classical
  obtain ⟨b, hb, H⟩ := h u ε hε
  cases u with
  | nil =>
    exact ⟨b / 2, half_pos hb, fun t ht a ha s hs =>
      (ha.trans_lt (half_lt_self hb)).trans_le (H t ht s hs)⟩
  | cons j u =>
    let f := cell α 1 y ζ u
    by_cases hj : negJumpTime f j = ⊤
    · refine ⟨1, one_pos, fun t ht => ?_⟩
      have hh : ¬ ∃ s, IsRankedNegJump f j s := fun hs =>
        (N6.negJumpTime_ne_top_iff.mpr hs) hj
      change ε ≤ cellProcess α (negJumpSize f j) (y (j :: u)) (ζ (j :: u)) t at ht
      rw [negJumpSize, ite_eq_right hh] at ht
      have he : cellProcess α 0 (y (j :: u)) (ζ (j :: u)) t = 0 := by simp [cellProcess]
      exact (hε.not_ge (he ▸ ht)).elim
    · obtain ⟨b', hb', H'⟩ := exists_cellRetainedAtAge_of_pos hy u
        (N28.pos_at_negJumpTime (ENNReal.coe_toNNReal hj).symm)
      refine ⟨min (b / 2) b', lt_min (half_pos hb) hb', fun t ht a ha => ?_⟩
      exact ⟨fun s hs => ((ha.trans (min_le_left _ _)).trans_lt (half_lt_self hb)).trans_le (H t ht s hs),
        H' a (ha.trans (min_le_right _ _))⟩

/-- The actual continuous ancestry cutoff converges locally uniformly
under the upper-root tilt. Generation observations control the total
discarded power and the finite-generation law protects each retained
label along its age and birth history. -/
theorem ae_tendstoUniformlyOn_upperTilted_rankedRetainedCellPath
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} (hξ : IsCellDriving cL ξ ζ μ)
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsTiltedLaw (1 - θ) 1 ξ ζ μ (θ + 3 / 2) P)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) :
    ∀ᵐ w ∂P, ∀ T : ℝ≥0,
      TendstoUniformlyOn
        (fun k => rankedRetainedCellPath (1 - θ) 1 (θ + 3 / 2) (b k) (ξ w.1) (ζ w.1))
        (fun t => rankFamily (θ + 3 / 2) fun u => cellAt (1 - θ) 1 (ξ w.1) (ζ w.1) u t) atTop (Iic T) := by
  have hθ' := hq.2.2.2.2.1
  have hhalf : 1 / 2 < θ := by linarith
  obtain ⟨c', hc', had, _⟩ := P52.exists_admissible_kappaTheta_cell ⟨hhalf, hθ'.le⟩
  have ha : cL.IsAdmissible (θ + 3 / 2) := (P66.kappaThetaCell_unique hhalf hL hc').symm ▸ had
  have hp : 1 ≤ θ + 3 / 2 := by linarith
  filter_upwards [ae_upperTilted_cellPrefixLowerBound hξ hP
    (ae_kappaTheta_drivers_tendsto_bot hq hL hξ),
    ae_upperTilted_compact_cellPowerTail ha (by linarith) hξ hP,
    T68.ae_upperTilted_kappaTheta_popSum_finite hθ hθ' hL hξ hP] with w hw htail hfin
  let α := 1 - θ
  let p := θ + 3 / 2
  let x (u : Ulam) (t : ℝ≥0) := cellAt α 1 (ξ w.1) (ζ w.1) u t
  let a (t : ℝ≥0) (u : Ulam) : NNReal := ⟨x u t ^ p,
    Real.rpow_nonneg (N26.cellAt_nonneg zero_le_one _ _ _ _) _⟩
  have H (t : ℝ≥0) : Summable (fun u => x u t ^ p) := by
    apply (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := a t)).mp
    have H' : (∑' u, (a t u : ℝ≥0∞)) = popSum α 1 (ξ w.1) (ζ w.1) p t := by
      unfold popSum
      apply tsum_congr
      intro u
      rw [ENNReal.coe_nnreal_eq, show (a t u : ℝ) = x u t ^ p from rfl]
      change _ = if 0 < x u t then _ else 0
      by_cases h : 0 < x u t
      · rw [ite_eq_left h]
      · have hz := le_antisymm (le_of_not_gt h) (N26.cellAt_nonneg zero_le_one (ξ w.1) (ζ w.1) u t)
        change x u t = 0 at hz
        rw [ite_eq_right h, hz,
          Real.zero_rpow (zero_lt_one.trans_le hp).ne', ENNReal.ofReal_zero]
    exact H' ▸ (hfin t).ne
  intro T
  unfold rankedRetainedCellPath
  apply tendstoUniformlyOn_rankFamily_cellRetainedAtAge_of_retention hp zero_le_one
    (fun u ε hε => cellRetainedAtAge_before_large_of_prefix
      (fun j => (hξ.isDriver j).cadlag w.1) hw u hε) hb T (fun t _ => H t)
  intro ε hε
  obtain ⟨F, hF⟩ := htail T (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  refine ⟨F, fun t ht => (ENNReal.ofReal_le_ofReal_iff hε.le).mp ?_⟩
  rw [ENNReal.ofReal_tsum_of_nonneg
    (fun u : {u : Ulam // u ∉ F} => Real.rpow_nonneg (N26.cellAt_nonneg zero_le_one _ _ u.val t) _)
    ((H t).subtype {u | u ∉ F})]
  exact hF t ht

end GrowthFragmentationMartingales.T68R
