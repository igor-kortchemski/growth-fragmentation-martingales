/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.SpineReadback
public import GrowthFragmentationMartingales.Proofs.T42.LawTransfer

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N21

open N4 (preJumpPath)

theorem exists_ranked_cell_observation (α : ℝ) (j : ℕ) :
    ∃ B : Path → ℝ≥0∞, ∃ Z : Path → ℝ, Measurable B ∧ Measurable Z ∧
      ∀ x y l, IsCadlag y →
        B (cellProcess α x y l) = negJumpTime (cellProcess α x y l) j ∧
          Z (cellProcess α x y l) = negJumpSize (cellProcess α x y l) j := by
  let R := {f : Path // ∃ z y l, IsCadlag y ∧ f = cellProcess α z y l}
  let π (f : R) : Path := f.1
  let : MeasurableSpace R := (inferInstance : MeasurableSpace Path).comap π
  have hp : Measurable π := Measurable.of_comap_le le_rfl
  obtain ⟨hb, hz⟩ := measurable_ranked_birth_of_cell_history
    (α := α) (X := π) (fun t => (measurable_pi_apply t).comp hp) (fun f => f.2) j
  obtain ⟨B, hB, hBe⟩ := hb.exists_eq_measurable_comp
  obtain ⟨Z, hZ, hZe⟩ := hz.exists_eq_measurable_comp
  refine ⟨B, Z, hB, hZ, fun x y l hy => ?_⟩
  let f : R := ⟨cellProcess α x y l, ⟨x, y, l, hy, rfl⟩⟩
  exact ⟨(congrFun hBe f).symm, (congrFun hZe f).symm⟩

/-- Physical duration, strict path and next daughter's mass at each
generation of a given tagged leaf. -/
@[expose] noncomputable def taggedSegment (α x : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞)
    (ℓ : ℕ → ℕ) (n : ℕ) : TagSegment :=
  let f := cell α x y l (leafAncestor ℓ n)
  let b := (negJumpTime f (ℓ n)).toNNReal
  ((b, preJumpPath f b), negJumpSize f (ℓ n))

/-- The sequence of physical segments is a measurable observation of the
cell paths and the coordinates of the selected leaf. -/
theorem exists_taggedSegment_observation (α : ℝ) :
    ∃ A : TaggedCells → (ℕ → TagSegment), Measurable A ∧
      ∀ x y l ℓ, (∀ u, IsCadlag (y u)) →
        A (cell α x y l, ℓ) = taggedSegment α x y l ℓ := by
  choose B Z hB hZ hrep using exists_ranked_cell_observation α
  let select (p : TaggedCells) (n : ℕ) := p.1 (leafAncestor p.2 n)
  have hselect (n : ℕ) : Measurable (fun p => select p n) := by
    let : MeasurableSpace Ulam := ⊤
    exact N20.measurable_row_eval.comp ((N20.measurable_leafAncestor n).comp measurable_snd |>.prodMk
      measurable_fst)
  let birth (p : TaggedCells) (n : ℕ) := (B (p.2 n) (select p n)).toNNReal
  let segment (p : TaggedCells) (n : ℕ) : TagSegment :=
    ((birth p n, preJumpPath (select p n) (birth p n)), Z (p.2 n) (select p n))
  have hBirth : Measurable (fun p : Path × ℕ => B p.2 p.1) :=
    measurable_from_prod_countable_left hB
  have hSize : Measurable (fun p : Path × ℕ => Z p.2 p.1) :=
    measurable_from_prod_countable_left hZ
  have hsegment (n : ℕ) : Measurable (fun p => segment p n) := by
    have hpar := (hselect n).prodMk ((measurable_pi_apply n).comp measurable_snd)
    have hbirth : Measurable (fun p => birth p n) := (hBirth.comp hpar).ennreal_toNNReal
    have hhistory : Measurable (fun p => preJumpPath (select p n) (birth p n)) :=
      Measurable.of_eval fun t =>
        ((measurable_pi_apply t).comp (hselect n)).ite
          (measurableSet_lt measurable_const hbirth) measurable_const
    exact (hbirth.prodMk hhistory).prodMk (hSize.comp hpar)
  refine ⟨segment, Measurable.of_eval hsegment, ?_⟩
  intro x y l ℓ hy
  funext n
  let f := cell α x y l (leafAncestor ℓ n)
  let b := negJumpTime f (ℓ n)
  have hc : f = cellProcess α (N6.initialSize α x y l (leafAncestor ℓ n))
      (y (leafAncestor ℓ n)) (l (leafAncestor ℓ n)) := by
    unfold f
    cases leafAncestor ℓ n <;> rfl
  have hbZ : B (ℓ n) f = b ∧ Z (ℓ n) f = negJumpSize f (ℓ n) := by
    rw [show b = negJumpTime f (ℓ n) from rfl, hc]
    exact hrep (ℓ n) _ _ _ (hy _)
  change (((B (ℓ n) f).toNNReal, preJumpPath f (B (ℓ n) f).toNNReal), Z (ℓ n) f) = _
  rw [hbZ.1, hbZ.2]
  rfl

/-- Concatenation reconstructs the tagged path when the successive births
are finite. -/
theorem concat_taggedSegment_eq (α x : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞)
    (ℓ : ℕ → ℕ) (hy : ∀ u, IsCadlag (y u))
    (hf : ∀ n, birthTime α x y l (leafAncestor ℓ n) ≠ ⊤)
    (E : Path × ℝ≥0 → ℝ) (hEe : ∀ (d : DLoc) t, E (d.1, t) = d.1 t) :
    concatPath E (taggedSegment α x y l ℓ) = taggedPath α x y l ℓ := by
  let u (n : ℕ) := leafAncestor ℓ n
  let f (n : ℕ) := cell α x y l (u n)
  let r := taggedSegment α x y l ℓ
  let b (n : ℕ) := negJumpTime (f n) (ℓ n)
  have hc' (v : Ulam) : cell α x y l v =
      cellProcess α (N6.initialSize α x y l v) (y v) (l v) := by
    cases v <;> rfl
  have hc (n : ℕ) :
      f n = cellProcess α (N6.initialSize α x y l (u n)) (y (u n)) (l (u n)) := hc' (u n)
  have hr (n : ℕ) : r n = (((b n).toNNReal, preJumpPath (f n) (b n).toNNReal), negJumpSize (f n) (ℓ n)) :=
    rfl
  have hb (n : ℕ) : birthTime α x y l (u (n + 1)) = birthTime α x y l (u n) + b n := by
    change birthTime α x y l (leafAncestor ℓ (n + 1)) = _
    rw [leafAncestor_succ, birthTime]
  have hbf (n : ℕ) : b n ≠ ⊤ :=
    (ENNReal.add_ne_top.mp (hb n ▸ hf (n + 1))).2
  have htimes (n : ℕ) : (segmentTime r n : ℝ≥0∞) = birthTime α x y l (u n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [segmentTime_succ, ENNReal.coe_add, ih, hr n, ENNReal.coe_toNNReal (hbf n), hb n]
  apply concatPath_eq_taggedPath htimes
  intro n t hlo hhi
  let a := segmentTime r n
  have hd : t - a < (b n).toNNReal := by
    rw [segmentTime_succ, hr n] at hhi
    exact (tsub_lt_iff_right hlo).mpr (by simpa only [add_comm] using hhi)
  obtain ⟨s, hs⟩ := N6.negJumpTime_ne_top_iff.mp (hbf n)
  have hbs : (b n).toNNReal = s := by
    change (negJumpTime (f n) (ℓ n)).toNNReal = s
    rw [N6.negJumpTime_of_rank hs, ENNReal.toNNReal_coe]
  have hpos : 0 < f n s := by
    have hh := hs.1
    unfold negJump at hh
    split_ifs at hh with hp
    · exact hp.1
    · exact (lt_irrefl _ hh).elim
  have hx : 0 < N6.initialSize α x y l (u n) := by
    by_contra ht
    rw [hc n] at hpos
    simp [cellProcess, ht] at hpos
  let d : DLoc := ⟨y (u n), hy _⟩
  have hd' : IsCadlag (preJumpPath (f n) (b n).toNNReal) := by
    rw [hbs, hc n]
    exact isCadlag_liveHistory (y := d) hx (by rwa [hc n] at hpos)
  rw [hr n, hEe (⟨_, hd'⟩ : DLoc) (t - a)]
  change preJumpPath (f n) (b n).toNNReal (t - a) = cellAt α x y l (u n) t
  rw [preJumpPath, ite_eq_left hd, cellAt, ← htimes n, ENNReal.toNNReal_coe,
    ite_eq_left (ENNReal.coe_le_coe.mpr hlo)]

/-- On realized ancestral births, the tagged path is a measurable observation
of just the cell paths and the coordinates of the selected leaf. -/
theorem exists_taggedPath_observation (α : ℝ) :
    ∃ A : TaggedCells → (ℝ≥0 → ℝ × ℕ), Measurable A ∧
      ∀ x y l ℓ, (∀ u, IsCadlag (y u)) →
        (∀ n, birthTime α x y l (leafAncestor ℓ n) ≠ ⊤) →
        A (cell α x y l, ℓ) = taggedPath α x y l ℓ := by
  obtain ⟨A, hA, hAe⟩ := exists_taggedSegment_observation α
  obtain ⟨E, hE, hEe⟩ := exists_measurable_cadlag_eval
  refine ⟨concatPath E ∘ A, (measurable_concatPath hE).comp hA, ?_⟩
  intro x y l ℓ hy hf
  rw [Function.comp_apply, hAe x y l ℓ hy, concat_taggedSegment_eq α x y l ℓ hy hf E hEe]

end GrowthFragmentationMartingales.N21
