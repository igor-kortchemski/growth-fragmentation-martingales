/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.CutDriverRows

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N6

/-- Rank the old daughters using the stopped path of a living mother. An
absorbed mother uses her original ranks. -/
@[expose] noncomputable def cutPrefix {α x : ℝ} (hx : 0 < x) (t : ℝ≥0)
    (d : KilledDriver) : Path :=
  open Classical in
  if 0 < motherPath α x d t then (stoppedMother (α := α) hx t d).1 else motherPath α x d

@[expose] noncomputable def cutPrefixRank {α x : ℝ} (hx : 0 < x) (t : ℝ≥0)
    (d : KilledDriver) (j : ℕ) : ℕ :=
  open Classical in
  if 0 < motherPath α x d t then pastRank (α := α) hx t d j else j

theorem measurable_cutPrefixRank {α x : ℝ} (hx : 0 < x) (t : ℝ≥0) (j : ℕ) :
    Measurable (fun d => cutPrefixRank (α := α) hx t d j) :=
  (measurable_pastRank hx t j).ite
    (measurableSet_lt measurable_const (measurable_motherEval α x t)) measurable_const

theorem measurable_cutPrefix_ranks {α x : ℝ} (hx : 0 < x) (t : ℝ≥0) (j : ℕ) :
    Measurable (fun d => negJumpTime (cutPrefix (α := α) hx t d) j) ∧
      Measurable (fun d => negJumpSize (cutPrefix (α := α) hx t d) j) := by
  classical
  have h : MeasurableSet {d | 0 < motherPath α x d t} :=
    measurableSet_lt measurable_const (measurable_motherEval α x t)
  have h₁ := measurable_rankedNegJump_dloc j
  have h₂ := measurable_ranked_cellProcess (x := fun (_ : KilledDriver) => x)
    measurable_const measurable_fst measurable_snd α j
  have hm₁ : Measurable (fun d =>
      if 0 < motherPath α x d t then negJumpTime (stoppedMother (α := α) hx t d).1 j
      else negJumpTime (motherPath α x d) j) :=
    (h₁.1.comp (measurable_stoppedMother hx t)).ite h h₂.1
  have hm₂ : Measurable (fun d =>
      if 0 < motherPath α x d t then negJumpSize (stoppedMother (α := α) hx t d).1 j
      else negJumpSize (motherPath α x d) j) :=
    (h₁.2.comp (measurable_stoppedMother hx t)).ite h h₂.2
  constructor
  · convert hm₁ using 1
    funext d
    by_cases hd : 0 < motherPath α x d t <;> simp [cutPrefix, hd]
  · convert hm₂ using 1
    funext d
    by_cases hd : 0 < motherPath α x d t <;> simp [cutPrefix, hd]

theorem cutPrefix_eval {α x : ℝ} (hx : 0 < x) (t : ℝ≥0) (d : KilledDriver)
    {s : ℝ≥0} (hs : s ≤ t) :
    cutPrefix (α := α) hx t d s = motherPath α x d s := by
  classical
  by_cases h : 0 < motherPath α x d t
  · rw [cutPrefix, ite_eq_left h, stoppedMother_val, ite_eq_left h, min_eq_left hs]
  · rw [cutPrefix, ite_eq_right h]

/-- Jointly preserve the age, size and original subtree address of every
daughter present in the mother's prefix. -/
theorem exists_equiv_cutPrefix {α x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    (t : ℝ≥0) (d : KilledDriver) (hf : jumpPowerSum (motherPath α x d) q ⊤ ≠ ⊤) :
    let f := motherPath α x d
    let g := cutPrefix (α := α) hx t d
    ∃ e : {j : ℕ // negJumpTime g j ≤ (t : ℝ≥0∞)} ≃
        {j : ℕ // negJumpTime f j ≤ (t : ℝ≥0∞)},
      ∀ j, negJumpTime f (e j) = negJumpTime g j ∧
        negJumpSize f (e j) = negJumpSize g j ∧
        (e j : ℕ) = cutPrefixRank (α := α) hx t d j := by
  classical
  dsimp only
  by_cases h : 0 < motherPath α x d t
  · let f := motherPath α x d
    let g := (stoppedMother (α := α) hx t d).1
    rw [show cutPrefix (α := α) hx t d = g by rw [cutPrefix, ite_eq_left h]]
    have hg : g = fun s => f (min s t) := by
      funext s
      change (stoppedMother (α := α) hx t d).1 s = _
      rw [stoppedMother_val, ite_eq_left h]
    have hcad : IsCadlag (fun s => f (min s t)) :=
      hg ▸ (stoppedMother (α := α) hx t d).2
    let Match (g : Path) := ∃ e : {j : ℕ // negJumpTime g j ≠ ⊤} ≃
        {j : ℕ // negJumpTime f j ≤ (t : ℝ≥0∞)},
        ∀ j, negJumpTime f (e j) = negJumpTime g j ∧ negJumpSize f (e j) = negJumpSize g j
    have hmatch : Match g := Eq.mpr (congrArg Match hg) (exists_equiv_prefix_ranks hq hf hcad)
    obtain ⟨e, he⟩ := hmatch
    have hm (j : ℕ) : negJumpTime g j ≤ (t : ℝ≥0∞) ↔ negJumpTime g j ≠ ⊤ := by
      refine ⟨ne_top_of_le_ne_top ENNReal.coe_ne_top, fun hj => ?_⟩
      let i : {j : ℕ // negJumpTime g j ≠ ⊤} := ⟨j, hj⟩
      exact (he i).1 ▸ (e i).2
    let e₀ := Equiv.subtypeEquivRight hm
    refine ⟨e₀.trans e, fun j => ⟨(he (e₀ j)).1, (he (e₀ j)).2, ?_⟩⟩
    have hj : pastRankSelected (α := α) hx t d j :=
      ⟨(e₀ j).2, e (e₀ j), (he (e₀ j)).1⟩
    apply rank_eq_of_time_eq (ne_top_of_le_ne_top ENNReal.coe_ne_top ((e₀.trans e) j).2)
    rw [cutPrefixRank, ite_eq_left h]
    exact (he (e₀ j)).1.trans (pastRank_spec hj).symm
  · rw [show cutPrefix (α := α) hx t d = motherPath α x d by rw [cutPrefix, ite_eq_right h]]
    exact ⟨Equiv.refl _, fun j => ⟨rfl, rfl, by rw [cutPrefixRank, ite_eq_right h]; rfl⟩⟩

/-- A sum of old-daughter contributions may use either ranking of the prefix. -/
theorem sum_cutPrefix {α x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    (t : ℝ≥0) (d : KilledDriver) (hf : jumpPowerSum (motherPath α x d) q ⊤ ≠ ⊤)
    (F : ℝ≥0∞ → ℝ → ℕ → Measure (ℝ × ℕ)) :
    let f := motherPath α x d
    let g := cutPrefix (α := α) hx t d
    (Measure.sum fun j : ℕ => open Classical in
      if negJumpTime f j ≤ (t : ℝ≥0∞) then F (negJumpTime f j) (negJumpSize f j) j else 0) =
    Measure.sum fun j : ℕ => open Classical in
      if negJumpTime g j ≤ (t : ℝ≥0∞) then
        F (negJumpTime g j) (negJumpSize g j) (cutPrefixRank (α := α) hx t d j) else 0 := by
  classical
  let f := motherPath α x d
  let g := cutPrefix (α := α) hx t d
  let S (v : Path) := {j : ℕ | negJumpTime v j ≤ (t : ℝ≥0∞)}
  obtain ⟨e, he⟩ := exists_equiv_cutPrefix hx hq t d hf
  ext B hB
  simp only [Measure.sum_apply _ hB]
  have hsum (v : Path) (G : ℕ → Measure (ℝ × ℕ)) :
      (∑' j, (if j ∈ S v then G j else 0) B) = ∑' j : S v, G j B := by
    rw [tsum_subtype (S v) (fun j => G j B)]
    apply tsum_congr
    intro j
    by_cases hj : j ∈ S v <;> simp [hj]
  change (∑' j, (if j ∈ S f then F (negJumpTime f j) (negJumpSize f j) j else 0) B) =
    ∑' j, (if j ∈ S g then F (negJumpTime g j) (negJumpSize g j) (cutPrefixRank (α := α) hx t d j) else 0) B
  rw [hsum f (fun j => F (negJumpTime f j) (negJumpSize f j) j),
    hsum g (fun j => F (negJumpTime g j) (negJumpSize g j) (cutPrefixRank (α := α) hx t d j))]
  change (∑' j : {j : ℕ // negJumpTime f j ≤ (t : ℝ≥0∞)}, F (negJumpTime f j) (negJumpSize f j) j B) =
    ∑' j : {j : ℕ // negJumpTime g j ≤ (t : ℝ≥0∞)},
      F (negJumpTime g j) (negJumpSize g j) (cutPrefixRank (α := α) hx t d j) B
  rw [← e.tsum_eq (fun j => F (negJumpTime f j) (negJumpSize f j) j B)]
  exact tsum_congr fun j => by rw [(he j).1, (he j).2.1, (he j).2.2]

end GrowthFragmentationMartingales.N6
