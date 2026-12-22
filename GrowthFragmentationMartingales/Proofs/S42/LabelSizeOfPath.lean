/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.TaggedIntervalRanks
public import GrowthFragmentationMartingales.Proofs.S42.TaggedCadlag
public import GrowthFragmentationMartingales.Proofs.S42.TiltedRegularity
public import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# The jump sizes are functions of the tagged path

For every label `(n, j)`, the size `labelJumpSize` of the jump of the tagged cell is almost surely a
measurable function of the tagged path. The path need not have a left limit at the leaf birth time
(it may explode), so it is stopped at the birth time of the generation `n + 1`, which is strictly
earlier. The stopped mass is càdlàg, its evaluations are limits of evaluations of the path at dyadic
times, and its ranked jumps are the labels by `taggedIntervalRank_readback_of_negJump`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N28

open N5 N6 N21

/-- A path with one-sided limits up to `B` is càdlàg once stopped at `B`. -/
theorem isCadlag_stop_of_le {F : Path} {B : ℝ≥0}
    (h : ∀ t ≤ B, Tendsto F (𝓝[>] t) (𝓝 (F t)) ∧ ∃ L, Tendsto F (𝓝[<] t) (𝓝 L)) :
    IsCadlag (fun t => F (min t B)) := by
  constructor
  · intro t
    change Tendsto (fun s => F (min s B)) (𝓝[>] t) (𝓝 (F (min t B)))
    rcases lt_or_ge t B with ht | ht
    · rw [min_eq_left ht.le]
      refine (h t ht.le).1.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds ht)] with s hs
      rw [min_eq_left (show s < B from hs).le]
    · rw [min_eq_right ht]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := Ioi t)] with s hs
      rw [min_eq_right (ht.trans (show t < s from hs).le)]
  · intro t
    rcases le_or_gt t B with ht | ht
    · obtain ⟨L, hL⟩ := (h t ht).2
      refine ⟨L, hL.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin (s := Iio t)] with s hs
      rw [min_eq_left ((show s < t from hs).le.trans ht)]
    · refine ⟨F B, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds ht)] with s hs
      rw [min_eq_right (show B < s from hs).le]

/-- Dyadic times strictly above `t`, converging to `t`. -/
noncomputable def dyadicAbove (k : ℕ) (t : ℝ≥0) : ℝ≥0 := ((⌊t * 2 ^ k⌋₊ : ℝ≥0) + 1) / 2 ^ k

theorem tendsto_dyadicAbove (t : ℝ≥0) :
    Tendsto (fun k => dyadicAbove k t) atTop (𝓝[>] t) := by
  have hp (k : ℕ) : (0 : ℝ≥0) < 2 ^ k := by positivity
  have hlt (k : ℕ) : t < dyadicAbove k t :=
    (lt_div_iff₀ (hp k)).mpr (Nat.lt_floor_add_one _)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hlt⟩
  have hle (k : ℕ) : dyadicAbove k t ≤ t + (1 / 2) ^ k := by
    rw [dyadicAbove, add_div, div_pow, one_pow]
    exact add_le_add ((div_le_iff₀ (hp k)).mpr (Nat.floor_le zero_le)) le_rfl
  have hlim : Tendsto (fun k : ℕ => t + (1 / 2 : ℝ≥0) ^ k) atTop (𝓝 t) := by
    have h := (tendsto_const_nhds (x := t)).add (tendsto_pow_atTop_nhds_zero_of_lt_one
      (zero_le (a := (1 / 2 : ℝ≥0))) (NNReal.half_lt_self one_ne_zero))
    rwa [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun k => (hlt k).le) hle

/-- The mass of a path at a dyadic time above a measurable time is measurable. -/
theorem measurable_eval_dyadicAbove (k : ℕ) {τ : (ℝ≥0 → ℝ × ℕ) → ℝ≥0} (hτ : Measurable τ) :
    Measurable (fun p : ℝ≥0 → ℝ × ℕ => (p (dyadicAbove k (τ p))).1) := by
  have hE : Measurable (fun a : (ℝ≥0 → ℝ × ℕ) × ℕ => (a.1 (((a.2 : ℝ≥0) + 1) / 2 ^ k)).1) :=
    measurable_from_prod_countable_left fun i =>
      (measurable_pi_apply (((i : ℝ≥0) + 1) / 2 ^ k)).fst
  exact hE.comp (measurable_id.prodMk (Nat.measurable_floor.comp (hτ.mul_const _)))

/-- Under the tilted law, each jump size of the tagged cell is almost surely a measurable
function of the tagged path. -/
theorem exists_labelJumpSize_eq {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} {α x q : ℝ}
    (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (h : IsCellDriving c ξ ζ μ) {P : Measure (Ω × (ℕ → ℕ))}
    (hP : IsTiltedLaw α x ξ ζ μ q P) (n r : ℕ) :
    ∃ J : (ℝ≥0 → ℝ × ℕ) → ℝ, Measurable J ∧
      ∀ᵐ p ∂P, labelJumpSize α x (ξ p.1) (ζ p.1) p.2 n r =
        J (taggedPath α x (ξ p.1) (ζ p.1) p.2) := by
  let A := Ω × (ℕ → ℕ)
  let T (p : A) := taggedPath α x (ξ p.1) (ζ p.1) p.2
  let good := {p : A | (∀ k, birthTime α x (ξ p.1) (ζ p.1) (leafAncestor p.2 k) ≠ ⊤) ∧
    ∀ u, jumpPowerSum (cell α x (ξ p.1) (ζ p.1) u) q ⊤ ≠ ⊤}
  have hgood : ∀ᵐ p ∂P, p ∈ good := by
    filter_upwards [ae_leafAncestor_birthTime_ne_top h hP, 
      ae_tilted_jumpPowerSum_ne_top_of_isRoot hq hneg h hP] with p h₁ h₂
    exact ⟨h₁, h₂⟩
  let B (p : ℝ≥0 → ℝ × ℕ) : ℝ≥0 := (taggedBirthFromPath p (n + 1)).toNNReal
  have hB : Measurable B := (measurable_taggedBirthFromPath (n + 1)).ennreal_toNNReal
  have hBe (p : good) : B (T p) = (birthTime α x (ξ p.1.1) (ζ p.1.1)
      (leafAncestor p.1.2 (n + 1))).toNNReal :=
    congrArg ENNReal.toNNReal (taggedBirthFromPath_eq p.2.1 (n + 1))
  have hlt (p : good) {t : ℝ≥0} (ht : t ≤ B (T p)) :
      (t : ℝ≥0∞) < leafBirthTime α x (ξ p.1.1) (ζ p.1.1) p.1.2 := by
    have hτ := p.2.1 (n + 2)
    have hs : birthTime α x (ξ p.1.1) (ζ p.1.1) (leafAncestor p.1.2 (n + 1)) <
        birthTime α x (ξ p.1.1) (ζ p.1.1) (leafAncestor p.1.2 (n + 2)) := by
      rw [leafAncestor_succ, birthTime, ENNReal.add_ne_top] at hτ
      rw [leafAncestor_succ (n := n + 1), birthTime]
      refine ENNReal.lt_add_right (p.2.1 (n + 1)) ?_
      obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp hτ.2
      rw [negJumpTime_of_rank hs]
      rintro h0
      rw [ENNReal.coe_eq_zero.mp h0] at hs
      exact (lt_irrefl _) (by simpa only [negJump_zero] using hs.1)
    refine lt_of_le_of_lt ?_ (hs.trans_le
      (le_iSup (fun k => birthTime α x (ξ p.1.1) (ζ p.1.1) (leafAncestor p.1.2 k)) (n + 2)))
    rw [← ENNReal.coe_toNNReal (p.2.1 (n + 1)), ← hBe p]
    exact ENNReal.coe_le_coe.mpr ht
  have hloc (p : good) (t : ℝ≥0) (ht : t ≤ B (T p)) :=
    taggedMass_cadlag_at (fun u => (h.isDriver u).cadlag p.1.1) p.2.1 (hlt p ht)
  have hc (p : good) := isCadlag_stop_of_le (hloc p)
  let D (p : good) : DLoc := ⟨fun t => (T p (min t (B (T p)))).1, hc p⟩
  let _ : MeasurableSpace good := MeasurableSpace.comap (fun p : good => T p) inferInstance
  have hT : Measurable (fun p : good => T p) := comap_measurable _
  have hD : Measurable D := by
    apply measurable_dloc_of_eval
    intro t
    refine measurable_of_tendsto_metrizable (fun k =>
      (measurable_eval_dyadicAbove k ((measurable_const (a := t)).min hB)).comp hT) (tendsto_pi_nhds.mpr ?_)
    intro p
    exact (hloc p _ (min_le_right t _)).1.comp (tendsto_dyadicAbove _)
  let R (p : DLoc × (ℝ≥0 → ℝ × ℕ)) := taggedIntervalRank p.1 p.2 n r
  let V (p : good) : ℝ := negJumpSize (intervalPath (D p) (taggedBirthFromPath (T p) n).toNNReal
    (taggedBirthFromPath (T p) (n + 1)).toNNReal).1 r
  have hV : Measurable V := (measurable_rankedNegJump_dloc r).2.comp
    (measurable_intervalPath hD
      ((measurable_taggedBirthFromPath n).comp hT).ennreal_toNNReal
      ((measurable_taggedBirthFromPath (n + 1)).comp hT).ennreal_toNNReal)
  obtain ⟨J, hJ, hVJ⟩ := hV.exists_eq_measurable_comp
  refine ⟨J, hJ, ?_⟩
  filter_upwards [hgood] with p hp
  let g : good := ⟨p, hp⟩
  refine Eq.trans ?_ (congrFun hVJ g)
  have hj (s : ℝ≥0) (hs : s ≤ B (T g)) :
      negJump (D g).1 s = negJump (fun t => (T g t).1) s := by
    exact (negJump_stop (f := fun t => (T g t).1) (hc g) s).trans (ite_eq_left hs)
  have hread := (taggedIntervalRank_readback_of_negJump (n := n) (r := r)
    (fun u => (h.isDriver u).cadlag p.1) (fun u => (h.isDriver u).zero p.1) hq.1 hp.1
    (hp.2 _) (D g) (fun s hs => hj s ((hs.2).trans_eq (hBe g).symm))).2
  rw [← hread]
  change _ = V g
  by_cases ht : taggedIntervalRank (D g) (T g) n r = ⊤
  · rw [ite_eq_left ht]
    unfold taggedIntervalRank at ht
    exact (ite_eq_right (mt negJumpTime_ne_top_iff.mpr (not_not_intro ht))).symm
  · rw [ite_eq_right ht]
    obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp ht
    have he : taggedIntervalRank (D g) (T g) n r = s := negJumpTime_of_rank hs
    have hp' := hs.1
    rw [he, ENNReal.toNNReal_coe]
    refine Eq.trans ?_ (negJumpSize_of_rank hs).symm
    rw [negJump_intervalPath] at hp' ⊢
    split_ifs at hp' ⊢ with hm
    · rfl
    · exact (lt_irrefl _ hp').elim

end GrowthFragmentationMartingales.N28
