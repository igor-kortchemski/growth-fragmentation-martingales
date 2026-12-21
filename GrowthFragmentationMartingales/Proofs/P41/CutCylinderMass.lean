/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P41.CutMass

public section

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace GrowthFragmentationMartingales.N20

open N6

/-- The finite cut test in a daughter cylinder either observes the root or is the cut test
in that daughter's own system. -/
theorem cylinderCutTest_append_daughter (α x : ℝ) (D : DrivingArray) (t : ℝ≥0)
    (f : ℝ → ℝ≥0∞) (u : Ulam) (j : ℕ) :
    let y (v : Ulam) := (D v).1.1
    let l (v : Ulam) := (D v).2
    let e := motherPath α x (D [])
    let b := negJumpTime e j
    cylinderCutTest α x y l t u.length f (u ++ [j]) =
      if (t : ℝ≥0∞) < b then liveTest f (e t) else
        if u = [] then 0 else
          cylinderCutTest α (negJumpSize e j) (fun v => y (v ++ [j])) (fun v => l (v ++ [j]))
            (t - b.toNNReal) (u.length - 1) f u := by
  classical
  let y (v : Ulam) := (D v).1.1
  let l (v : Ulam) := (D v).2
  let e := motherPath α x (D [])
  let b := negJumpTime e j
  let z := negJumpSize e j
  let s := t - b.toNNReal
  let Y (v : Ulam) := y (v ++ [j])
  let L (v : Ulam) := l (v ++ [j])
  have hb : birthTime α x y l [j] = b := by simp [birthTime, cell, b, e, y, l, motherPath]
  have hz : initialSize α x y l [j] = z := rfl
  let F (i : ℕ) :=
    let v := (u ++ [j]).drop (u.length + 1 - i)
    let v' := (u ++ [j]).drop (u.length - i)
    if birthTime α x y l v ≤ t ∧ (t : ℝ≥0∞) < birthTime α x y l v' then
      liveTest f (cellAt α x y l v t) else 0
  let G (i : ℕ) :=
    let v := u.drop (u.length - i)
    let v' := u.drop (u.length - 1 - i)
    if birthTime α z Y L v ≤ s ∧ (s : ℝ≥0∞) < birthTime α z Y L v' then
      liveTest f (cellAt α z Y L v s) else 0
  have h0 : F 0 = if (t : ℝ≥0∞) < b then liveTest f (e t) else 0 := by
    have he : (u ++ [j]).drop (u.length + 1) = [] := by
      rw [← show (u ++ [j]).length = u.length + 1 by simp, List.drop_length]
    simp [F, he, hb, cellAt, birthTime, cell, e, y, l, motherPath]
  change (if (u ++ [j]).length = u.length + 1 then ∑ i ∈ Finset.range (u.length + 1), F i else 0) = _
  change (if (u ++ [j]).length = u.length + 1 then ∑ i ∈ Finset.range (u.length + 1), F i else 0) =
    if (t : ℝ≥0∞) < b then liveTest f (e t) else
      if u = [] then 0 else cylinderCutTest α z Y L s (u.length - 1) f u
  rw [ite_eq_left (by simp), Finset.sum_range_succ', h0]
  have hbsub (v : Ulam) : birthTime α x y l (v ++ [j]) = b + birthTime α z Y L v := by
    rw [birthTime_subtree, hb, hz]
  have hd (i : ℕ) : (u ++ [j]).drop (u.length + 1 - (i + 1)) = u.drop (u.length - i) ++ [j] := by
    rw [show u.length + 1 - (i + 1) = u.length - i by omega,
      List.drop_append_of_le_length (Nat.sub_le _ _)]
  have hd' (i : ℕ) : (u ++ [j]).drop (u.length - (i + 1)) = u.drop (u.length - 1 - i) ++ [j] := by
    rw [show u.length - (i + 1) = u.length - 1 - i by omega]
    exact List.drop_append_of_le_length (by omega)
  by_cases ht : (t : ℝ≥0∞) < b
  · simp only [ht, ite_true]
    have he (i : ℕ) : F (i + 1) = 0 := by
      simp only [F, hd, hd', hbsub]
      exact ite_eq_right fun h => ht.not_ge (le_self_add.trans h.1)
    simp [he]
  · simp only [ht, ite_false, add_zero]
    have hfin : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (not_lt.mp ht)
    have hbt : b.toNNReal ≤ t := ENNReal.coe_le_coe.mp (by simpa only [ENNReal.coe_toNNReal hfin] using not_lt.mp ht)
    have ht' : b + (s : ℝ≥0∞) = t := by
      rw [← ENNReal.coe_toNNReal hfin, ← ENNReal.coe_add]
      exact congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) (add_tsub_cancel_of_le hbt)
    have hle (d : ℝ≥0∞) : b + d ≤ (t : ℝ≥0∞) ↔ d ≤ (s : ℝ≥0∞) := by
      rw [← ht', ENNReal.add_le_add_iff_left hfin]
    have hc (v : Ulam) : cellAt α x y l (v ++ [j]) t = cellAt α z Y L v s := by
      have he := cellAt_subtree α x y l [j] v (hb ▸ hfin) s
      rwa [hb, add_tsub_cancel_of_le hbt, hz] at he
    have hfg (i : ℕ) : F (i + 1) = G i := by
      simp only [F, G, hd, hd', hbsub, hle, hc, lt_iff_not_ge]
    simp_rw [hfg]
    by_cases hu : u = []
    · simp [hu]
    · have hlen : u.length - 1 + 1 = u.length := by
        have hne : u.length ≠ 0 := mt List.length_eq_zero_iff.mp hu
        omega
      simp only [hu, ite_false, cylinderCutTest, hlen, ite_true]
      rfl

private theorem cutBirthMass_eq_cylinderCut_aux (α x q : ℝ) (f : ℝ → ℝ≥0∞) (n : ℕ)
    (D : DrivingArray) (t : ℝ≥0) :
    cutBirthMass α q f n x t D = ∑' v : {v : Ulam // v.length = n},
      birthWeight q (initialSize α x (fun u => (D u).1.1) (fun u => (D u).2) v) *
        (if v.val = [] then 0 else cylinderCutTest α x (fun u => (D u).1.1) (fun u => (D u).2) t (n - 1) f v) := by
  classical
  induction n generalizing x D t with
  | zero =>
    symm
    apply ENNReal.tsum_eq_zero.mpr
    intro v
    simp [List.length_eq_zero_iff.mp v.property]
  | succ n ih =>
    let y (u : Ulam) := (D u).1.1
    let l (u : Ulam) := (D u).2
    let W (u : Ulam) := birthWeight q (initialSize α x y l u) *
      (if u = [] then 0 else cylinderCutTest α x y l t n f u)
    change _ = ∑' v : {v : Ulam // v.length = n + 1}, W v
    rw [tsum_generation_succ n W, cutBirthMass, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    apply tsum_congr
    intro j
    let d := D []
    let Z := negJumpSize (motherPath α x d) j
    let T := negJumpTime (motherPath α x d) j
    let U (v : Ulam) := D (v ++ [j])
    change liveTest f (motherPath α x d t) *
        (if (t : ℝ≥0∞) < T then generationBirthMass α Z q U n else 0) +
        (if T ≤ (t : ℝ≥0∞) then cutBirthMass α q f n Z (t - T.toNNReal) U else 0) = _
    have he (v : {v : Ulam // v.length = n}) : cylinderCutTest α x y l t n f (v.val ++ [j]) =
        if (t : ℝ≥0∞) < T then liveTest f (motherPath α x d t) else
          if v.val = [] then 0 else cylinderCutTest α Z (fun u => (U u).1.1) (fun u => (U u).2)
            (t - T.toNNReal) (n - 1) f v := by
      simpa only [v.property] using cylinderCutTest_append_daughter α x D t f v j
    by_cases hj : (t : ℝ≥0∞) < T
    · rw [ite_eq_left hj, ite_eq_right hj.not_ge, add_zero, generationBirthMass, ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro v
      have hne : v.val ++ [j] ≠ [] := by simp
      simp only [W, hne, ite_false, he, hj, ite_true]
      rw [initialSize_subtree]
      exact mul_comm _ _
    · rw [ite_eq_right hj, ite_eq_left (not_lt.mp hj), mul_zero, zero_add, ih]
      apply tsum_congr
      intro v
      have hne : v.val ++ [j] ≠ [] := by simp
      simp only [W, hne, ite_false, he, hj, initialSize_subtree]
      rfl

/-- At each finite depth the cylinder sum is exactly the recursively cut birth mass. -/
theorem cutBirthMass_eq_cylinderCut (α x q : ℝ) (f : ℝ → ℝ≥0∞) (n : ℕ)
    (D : DrivingArray) (t : ℝ≥0) :
    cutBirthMass α q f (n + 1) x t D = ∑' v : {v : Ulam // v.length = n + 1},
      birthWeight q (initialSize α x (fun u => (D u).1.1) (fun u => (D u).2) v) *
        cylinderCutTest α x (fun u => (D u).1.1) (fun u => (D u).2) t n f v := by
  classical
  rw [cutBirthMass_eq_cylinderCut_aux]
  apply tsum_congr
  intro v
  have hv : v.val ≠ [] := by
    intro h
    have hp := v.property
    rw [h, List.length_nil] at hp
    omega
  simp [hv]

end GrowthFragmentationMartingales.N20
