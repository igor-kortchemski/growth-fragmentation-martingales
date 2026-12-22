/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.EntranceTransfer
public import GrowthFragmentationMartingales.Proofs.T42.TaggedMeasurable
public import GrowthFragmentationMartingales.Proofs.T42.RankHistory

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N28

open N5 N6 N21

private theorem exists_live_cut {α z : ℝ} {y : Path} {l : ℝ≥0∞}
    (hy : IsCadlag y) {s : ℝ≥0} (hs : 0 < cellProcess α z y l s) :
    ∃ r : ℚ, s ≤ Real.toNNReal (r : ℝ) ∧ 0 < cellProcess α z y l (Real.toNNReal (r : ℝ)) := by
  have hz : 0 < z := by by_contra hn; simp [cellProcess, hn] at hs
  let d := clockScale α z
  have hdiv {u : ℝ≥0} : (u : ℝ≥0∞) < lampertiTotal α y l / d ↔
      (↑(d * u) : ℝ≥0∞) < lampertiTotal α y l := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.coe_ne_zero.mpr (clockScale_pos hz).ne'))
      (Or.inl ENNReal.coe_ne_top), ENNReal.coe_mul, mul_comm]
  obtain ⟨r, _, hr, hr'⟩ := ENNReal.lt_iff_exists_rat_btwn.mp
    (hdiv.mpr ((cellProcess_pos_iff hy hz s).mp hs))
  exact ⟨r, (ENNReal.coe_lt_coe.mp hr).le, (cellProcess_pos_iff hy hz _).mpr (hdiv.mp hr')⟩

private theorem jumpPowerSum_eq_iSup_liveCut {α z q : ℝ} {y : Path} {l : ℝ≥0∞}
    (hy : IsCadlag y) :
    let X := cellProcess α z y l
    jumpPowerSum X q ⊤ = ⨆ r : ℚ,
      if 0 < X (Real.toNNReal (r : ℝ)) then
        jumpPowerSum (fun s => X (min s (Real.toNNReal (r : ℝ)))) q ⊤ else 0 := by
  classical
  intro X
  let F (t : ℝ≥0) (s : ℝ≥0) := if 0 < s ∧ s ≤ t ∧ 0 < negJump X s
    then ENNReal.ofReal ((negJump X s) ^ q) else 0
  have hcut (t : ℝ≥0) (ht : 0 < X t) :
      jumpPowerSum (fun s => X (min s t)) q ⊤ = ∑' s, F t s := by
    have hz : 0 < z := by by_contra hn; simp [X, cellProcess, hn] at ht
    unfold jumpPowerSum
    apply tsum_congr
    intro s
    rw [negJump_stop (isCadlag_cellProcess_stop hy hz ht)]
    by_cases h : s ≤ t <;> simp [F, h, X]
  apply le_antisymm
  · rw [jumpPowerSum, ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro A
    let B := A.filter fun s => 0 < negJump X s
    by_cases hB : B.Nonempty
    · let t := B.max' hB
      have htB : t ∈ B := Finset.max'_mem B hB
      have htJ := (Finset.mem_filter.mp htB).2
      have ht : 0 < X t := by
        unfold negJump at htJ
        split_ifs at htJ with hh
        · exact hh.1
        · exact (lt_irrefl _ htJ).elim
      obtain ⟨r, htr, hr⟩ := exists_live_cut hy ht
      refine le_trans ?_ (le_iSup (fun r : ℚ => if 0 < X (Real.toNNReal (r : ℝ)) then
        jumpPowerSum (fun s => X (min s (Real.toNNReal (r : ℝ)))) q ⊤ else 0) r)
      rw [ite_eq_left hr, hcut _ hr]
      refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum (s := A))
      apply Finset.sum_congr rfl
      intro s hs
      by_cases hj : 0 < negJump X s
      · have hb : s ≤ t := Finset.le_max' B s (Finset.mem_filter.mpr ⟨hs, hj⟩)
        simp [F, hj, hb.trans htr]
      · simp [F, hj]
    · have hJ (s : ℝ≥0) (hs : s ∈ A) : ¬ 0 < negJump X s :=
        fun h => hB ⟨s, Finset.mem_filter.mpr ⟨hs, h⟩⟩
      have hz : (∑ s ∈ A, if 0 < s ∧ 0 < negJump X s then
          ENNReal.ofReal ((negJump X s) ^ q) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro s hs
        simp [hJ s hs]
      simp only [le_top, true_and, hz, zero_le]
  · apply iSup_le
    intro r
    split_ifs with hr
    · rw [hcut _ hr, jumpPowerSum]
      apply ENNReal.tsum_le_tsum
      intro s
      by_cases hs : s ≤ Real.toNNReal (r : ℝ) <;> simp [F, hs]
    · exact zero_le

/-- The full negative jump-power sum is measurable from the cell evaluations. -/
theorem measurable_jumpPowerSum_of_cell_history {A : Type*} [MeasurableSpace A]
    {α : ℝ} {X : A → Path} (hX : ∀ s, Measurable (fun a => X a s))
    (hrealize : ∀ a, ∃ z y l, IsCadlag y ∧ X a = cellProcess α z y l) (q : ℝ) :
    Measurable (fun a => jumpPowerSum (X a) q ⊤) := by
  classical
  have hp (s : ℝ≥0) (a : A) (ha : 0 < X a s) : IsCadlag (fun t => X a (min t s)) := by
    obtain ⟨z, y, l, hy, he⟩ := hrealize a
    have hz : 0 < z := by by_contra hn; simp [he, cellProcess, hn] at ha
    simpa only [he] using isCadlag_cellProcess_stop hy hz (he ▸ ha)
  let C (s : ℝ≥0) (a : A) : DLoc := if ha : 0 < X a s then ⟨_, hp s a ha⟩ else ⟨0, IsCadlag.const⟩
  have hval (s : ℝ≥0) (a : A) (t : ℝ≥0) :
      (C s a).1 t = if 0 < X a s then X a (min t s) else 0 := by
    by_cases h : 0 < X a s <;> simp [C, h]
  have hC (s : ℝ≥0) : Measurable (C s) := measurable_dloc_of_eval fun t => by
    simp only [hval]
    exact (hX (min t s)).ite (measurableSet_lt measurable_const (hX s)) measurable_const
  have he (a : A) : jumpPowerSum (X a) q ⊤ = ⨆ r : ℚ,
      jumpPowerSum (C (Real.toNNReal (r : ℝ)) a).1 q ⊤ := by
    obtain ⟨z, y, l, hy, h⟩ := hrealize a
    have ht := jumpPowerSum_eq_iSup_liveCut (q := q) hy (z := z) (α := α) (l := l)
    rw [← h] at ht
    rw [ht]
    congr 1
    funext r
    by_cases hr : 0 < X a (Real.toNNReal (r : ℝ))
    · simp [C, hr]
    · simp [C, hr, jumpPowerSum, negJump]
  simp_rw [he]
  exact Measurable.iSup fun r => (measurable_jumpPowerSum_dloc q ⊤).comp (hC (Real.toNNReal (r : ℝ)))

/-- A null event determined by a finite generation remains null under the tilted law. -/
theorem ae_tilted_of_ae_generation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {α x ω : ℝ} {P : Measure (Ω × (ℕ → ℕ))}
    (h : IsCellDriving c ξ ζ μ) (hP : IsTiltedLaw α x ξ ζ μ ω P)
    {n : ℕ} {S : Set Ω} (hS : MeasurableSet[genFiltration α x ξ ζ n] S) (hnull : μ S = 0) :
    ∀ᵐ p ∂P, p.1 ∉ S := by
  let F : Ω → ℝ≥0∞ := S.indicator (fun _ => 1)
  have hF : Measurable[genFiltration α x ξ ζ n] F :=
    have := genFiltration α x ξ ζ n
    measurable_const.indicator hS
  have hzero : (∫⁻ p : Ω × (ℕ → ℕ), F p.1 ∂P) = 0 := by
    rw [lintegral_tiltedGeneration h hP n (F := fun _ => F) (fun _ => hF)]
    have he : F =ᵐ[μ] 0 := by
      have hn : ∀ᵐ w ∂μ, w ∉ S := by
        rw [ae_iff]
        simpa only [not_not, ofPred_mem_eq] using hnull
      filter_upwards [hn] with w hw
      exact indicator_of_notMem hw _
    simp_rw [show ∀ u : {u : Ulam // u.length = n + 1}, (∫⁻ w,
        (if 0 < cell α x (ξ w) (ζ w) u 0 then
          ENNReal.ofReal (cell α x (ξ w) (ζ w) u 0 ^ ω) else 0) * F w ∂μ) = 0 from
      fun u => (lintegral_congr_ae (he.mono fun w hw => by rw [hw]; simp)).trans lintegral_zero,
      mul_zero, tsum_zero]
  have hS' : MeasurableSet ((Prod.fst : Ω × (ℕ → ℕ) → Ω) ⁻¹' S) := measurable_fst (genFiltration_le h n S hS)
  rw [show (fun p : Ω × (ℕ → ℕ) => F p.1) = (Prod.fst ⁻¹' S).indicator (1 : (Ω × (ℕ → ℕ)) → ℝ≥0∞) from rfl,
    lintegral_indicator_one hS'] at hzero
  rw [ae_iff]
  convert hzero using 2
  ext p
  simp

/-- Every cell has finite full jump-power sum under the tilted law at a root. -/
theorem ae_tilted_jumpPowerSum_ne_top_of_isRoot {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {α x ω : ℝ} {P : Measure (Ω × (ℕ → ℕ))}
    (hroot : c.IsRoot ω) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) (h : IsCellDriving c ξ ζ μ) (hP : IsTiltedLaw α x ξ ζ μ ω P) :
    ∀ᵐ p ∂P, ∀ u, jumpPowerSum (cell α x (ξ p.1) (ζ p.1) u) ω ⊤ ≠ ⊤ := by
  apply ae_all_iff.mpr
  intro u
  let S := {w | jumpPowerSum (cell α x (ξ w) (ζ w) u) ω ⊤ = ⊤}
  have hnull : μ S = 0 := by
    simpa only [ae_iff, not_not] using (ae_cell_jumpPowerSum_ne_top h hroot hneg α x).mono
      (fun _ hw => hw u)
  have hm : Measurable[genFiltration α x ξ ζ u.length] (fun w =>
      jumpPowerSum (cell α x (ξ w) (ζ w) u) ω ⊤) :=
    @measurable_jumpPowerSum_of_cell_history Ω (genFiltration α x ξ ζ u.length) α _
      (fun t => measurable_cell_eval_generation le_rfl t)
      (fun w => ⟨initialSize α x (ξ w) (ζ w) u, ξ w u, ζ w u, (h.isDriver u).cadlag w,
        by cases u <;> rfl⟩) ω
  exact ae_tilted_of_ae_generation h hP (hm (measurableSet_singleton ⊤)) hnull

/-- Every cell has finite full jump-power sum under the tilted law at the upper root. -/
theorem ae_tilted_jumpPowerSum_ne_top {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {α x ω : ℝ} {P : Measure (Ω × (ℕ → ℕ))}
    (hc : c.IsAdmissible ω) (h : IsCellDriving c ξ ζ μ) (hP : IsTiltedLaw α x ξ ζ μ ω P) :
    ∀ᵐ p ∂P, ∀ u, jumpPowerSum (cell α x (ξ p.1) (ζ p.1) u) ω ⊤ ≠ ⊤ :=
  ae_tilted_jumpPowerSum_ne_top_of_isRoot ⟨hc.2.1.le, hc.2.2.2.1⟩ hc.1 h hP

end GrowthFragmentationMartingales.N28
