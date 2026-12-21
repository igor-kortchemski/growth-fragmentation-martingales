/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P41.RootCut

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N20

open N6

/-- Birth weights at the terminal generation, weighted by the size test of the ancestor
at the cut. The first term assigns future daughters to the mother and the second term
continues the cut into daughters already born. -/
noncomputable def cutBirthMass (α q : ℝ) (f : ℝ → ℝ≥0∞) :
    ℕ → ℝ → ℝ≥0 → DrivingArray → ℝ≥0∞
  | 0, _, _, _ => 0
  | n + 1, x, t, D =>
    let X := motherPath α x (D [])
    let b := negJumpTime X
    let z := negJumpSize X
    liveTest f (X t) * (∑' j, if (t : ℝ≥0∞) < b j then
      generationBirthMass α (z j) q (fun u => D (u ++ [j])) n else 0) +
      ∑' j, if b j ≤ (t : ℝ≥0∞) then
        cutBirthMass α q f n (z j) (t - (b j).toNNReal) (fun u => D (u ++ [j])) else 0

/-- The living power mass with generations strictly below a terminal generation. -/
noncomputable def cutLiveMass (α q : ℝ) (f : ℝ → ℝ≥0∞) :
    ℕ → ℝ → ℝ≥0 → DrivingArray → ℝ≥0∞
  | 0, _, _, _ => 0
  | n + 1, x, t, D =>
    let X := motherPath α x (D [])
    let b := negJumpTime X
    let z := negJumpSize X
    liveTest f (X t) * birthWeight q (X t) +
      ∑' j, if b j ≤ (t : ℝ≥0∞) then
        cutLiveMass α q f n (z j) (t - (b j).toNNReal) (fun u => D (u ++ [j])) else 0

theorem measurable_cutBirthMass {A : Type*} [MeasurableSpace A]
    {x : A → ℝ} {t : A → ℝ≥0} {D : A → DrivingArray}
    (hx : Measurable x) (ht : Measurable t) (hD : Measurable D)
    (α q : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) (n : ℕ) :
    Measurable (fun a => cutBirthMass α q f n (x a) (t a) (D a)) := by
  induction n generalizing x t D with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [cutBirthMass, motherPath]
    have hroot := measurable_cellProcess_eval hx (hD.eval (a := [])).fst (hD.eval (a := [])).snd ht α
    have hb (j : ℕ) := measurable_ranked_cellProcess hx
      (hD.eval (a := [])).fst (hD.eval (a := [])).snd α j
    have hD' (j : ℕ) : Measurable (fun a u => D a (u ++ [j])) :=
      Measurable.of_eval fun u => hD.eval (a := u ++ [j])
    have htc := measurable_coe_nnreal_ennreal.comp ht
    exact (((measurable_liveTest hf).comp hroot).mul (Measurable.tsum fun j =>
      (measurable_generationBirthMass (hb j).2 (hD' j) α q n).ite
        (measurableSet_lt htc (hb j).1) measurable_const)).add (Measurable.tsum fun j =>
      (ih (hb j).2 (ht.sub (hb j).1.ennreal_toNNReal) (hD' j)).ite
        (measurableSet_le (hb j).1 htc) measurable_const)

theorem measurable_cutLiveMass {A : Type*} [MeasurableSpace A]
    {x : A → ℝ} {t : A → ℝ≥0} {D : A → DrivingArray}
    (hx : Measurable x) (ht : Measurable t) (hD : Measurable D)
    (α q : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) (n : ℕ) :
    Measurable (fun a => cutLiveMass α q f n (x a) (t a) (D a)) := by
  induction n generalizing x t D with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [cutLiveMass, motherPath]
    have hroot := measurable_cellProcess_eval hx (hD.eval (a := [])).fst (hD.eval (a := [])).snd ht α
    have hb (j : ℕ) := measurable_ranked_cellProcess hx
      (hD.eval (a := [])).fst (hD.eval (a := [])).snd α j
    have hD' (j : ℕ) : Measurable (fun a u => D a (u ++ [j])) :=
      Measurable.of_eval fun u => hD.eval (a := u ++ [j])
    have htc := measurable_coe_nnreal_ennreal.comp ht
    exact (((measurable_liveTest hf).comp hroot).mul ((measurable_birthWeight q).comp hroot)).add
      (Measurable.tsum fun j => (ih (hb j).2 (ht.sub (hb j).1.ennreal_toNNReal) (hD' j)).ite
        (measurableSet_le (hb j).1 htc) measurable_const)

/-- Generalize a sum over all addresses by separating the root from the daughter rows. -/
theorem tsum_root_add_rows (F : Ulam → ℝ≥0∞) :
    (∑' u : Ulam, F u) = F [] + ∑' j : ℕ, ∑' u : Ulam, F (u ++ [j]) := by
  classical
  let M (u : Ulam) := F u • Measure.dirac ()
  have he (u : Ulam) : M u univ = F u := by simp [M, Measure.smul_apply, smul_eq_mul]
  have h := congrArg (fun m : Measure Unit => m univ) (N6.sum_daughters M)
  simpa only [Measure.sum_apply _ MeasurableSet.univ, Measure.add_apply, he] using h

/-- The recursive live mass is the size test summed over all cells below the terminal generation. -/
theorem cutLiveMass_eq_tsum (α x q : ℝ) (f : ℝ → ℝ≥0∞) (n : ℕ) (D : DrivingArray) (t : ℝ≥0) :
    cutLiveMass α q f n x t D = ∑' u : Ulam, if u.length < n then
      let z := cellAt α x (fun u => (D u).1.1) (fun u => (D u).2) u t
      liveTest f z * birthWeight q z else 0 := by
  classical
  induction n generalizing x D t with
  | zero => simp [cutLiveMass]
  | succ n ih =>
    let y (u : Ulam) := (D u).1.1
    let l (u : Ulam) := (D u).2
    let W (u : Ulam) := if u.length < n + 1 then
      liveTest f (cellAt α x y l u t) * birthWeight q (cellAt α x y l u t) else 0
    change _ = ∑' u, W u
    rw [tsum_root_add_rows W, cutLiveMass]
    have he : W [] = liveTest f (motherPath α x (D []) t) * birthWeight q (motherPath α x (D []) t) := by
      simp [W, cellAt, birthTime, cell, y, l, motherPath]
    rw [he]
    congr 1
    apply tsum_congr
    intro j
    let b := birthTime α x y l [j]
    have hb : b = negJumpTime (motherPath α x (D [])) j := by simp [b, birthTime, cell, motherPath, y, l]
    rw [← hb]
    by_cases hj : b ≤ (t : ℝ≥0∞)
    · rw [ite_eq_left hj, ih]
      have hfin : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hj
      have hbt : b.toNNReal ≤ t := (ENNReal.coe_le_coe.mp (by simpa only [ENNReal.coe_toNNReal hfin] using hj))
      apply tsum_congr
      intro u
      have hs := cellAt_subtree α x y l [j] u hfin (t - b.toNNReal)
      rw [show (birthTime α x y l [j]).toNNReal + (t - b.toNNReal) = t from add_tsub_cancel_of_le hbt] at hs
      simp only [W, List.length_append, List.length_singleton, Nat.add_lt_add_iff_right, hs]
      rfl
    · rw [ite_eq_right hj]
      symm
      apply ENNReal.tsum_eq_zero.mpr
      intro u
      have hu : ¬ birthTime α x y l (u ++ [j]) ≤ (t : ℝ≥0∞) := by
        rw [birthTime_subtree]
        exact fun h => hj (le_self_add.trans h)
      simp [W, cellAt, hu, liveTest]

end GrowthFragmentationMartingales.N20
