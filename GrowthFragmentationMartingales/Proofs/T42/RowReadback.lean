/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.SpineReadback
public import GrowthFragmentationMartingales.Proofs.T42.RowSegments

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N21

open N4 (preJumpPath)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
    {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}

/-- Concatenation reconstructs the frozen tagged path of the assembled row
transcript when all selected births are realized. -/
theorem concatPath_eq_taggedPath_rows (hξ : IsDriver c ξ ζ μ) (α x : ℝ)
    (r : ℕ → TagRow Ω) {E : Path × ℝ≥0 → ℝ}
    (hE : ∀ (f : DLoc) (t : ℝ≥0), E (f.1, t) = f.1 t)
    (hfin : ∀ n, birthTime α x (fun u => ξ ((r u.length).1 u))
      (fun u => ζ ((r u.length).1 u)) (N20.rowAddress r n) ≠ ⊤) :
    concatPath E (rowSegment hξ α x r) =
      taggedPath α x (fun u => ξ ((r u.length).1 u)) (fun u => ζ ((r u.length).1 u))
        (fun i => (r i).2) := by
  let y (u : Ulam) := ξ ((r u.length).1 u)
  let l (u : Ulam) := ζ ((r u.length).1 u)
  let ℓ (i : ℕ) := (r i).2
  let u (n : ℕ) := leafAncestor ℓ n
  let f (n : ℕ) := cell α x y l (u n)
  have hc (v : Ulam) : cell α x y l v = cellProcess α (N6.initialSize α x y l v) (y v) (l v) := by
    cases v <;> rfl
  have hn (n : ℕ) : (u n).length = n := length_leafAncestor ℓ n
  have hs (n : ℕ) : (u (n + 1)) = ℓ n :: u n := leafAncestor_succ ℓ n
  have hrow (n : ℕ) : f n =
      cellProcess α (N20.rowStart α x ξ ζ r n) (ξ ((r n).1 (u n))) (ζ ((r n).1 (u n))) := by
    unfold f
    rw [hc, N20.rowStart_eq_initialSize]
    change cellProcess α (N6.initialSize α x y l (u n))
      (ξ ((r (u n).length).1 (u n))) (ζ ((r (u n).length).1 (u n))) = _
    rw [hn]
    rfl
  let b (n : ℕ) := negJumpTime (f n) (ℓ n)
  have hb (n : ℕ) : birthTime α x y l (u (n + 1)) = birthTime α x y l (u n) + b n := by
    rw [hs, birthTime]
  have hbf (n : ℕ) : b n ≠ ⊤ :=
    (ENNReal.add_ne_top.mp (hb n ▸ hfin (n + 1))).2
  have hseg (n : ℕ) : rowSegment hξ α x r n =
      (((b n).toNNReal, preJumpPath (f n) (b n).toNNReal), negJumpSize (f n) (ℓ n)) := by
    dsimp only [rowSegment, rowBirthSegment, birthSegment, N4.driverPath, b, ℓ]
    rw [hrow n]
    rfl
  have htimes (n : ℕ) :
      (segmentTime (rowSegment hξ α x r) n : ℝ≥0∞) = birthTime α x y l (u n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [segmentTime_succ, ENNReal.coe_add, ih, hseg n, ENNReal.coe_toNNReal (hbf n), hb n]
  apply concatPath_eq_taggedPath htimes
  intro n t hlo hhi
  let a := segmentTime (rowSegment hξ α x r) n
  have hd : t - a < (b n).toNNReal := by
    rw [segmentTime_succ, hseg n] at hhi
    exact (tsub_lt_iff_right hlo).mpr (by simpa only [add_comm] using hhi)
  obtain ⟨s, hsn⟩ := N6.negJumpTime_ne_top_iff.mp (hbf n)
  have hbs : (b n).toNNReal = s := by
    change (negJumpTime (f n) (ℓ n)).toNNReal = s
    rw [N6.negJumpTime_of_rank hsn, ENNReal.toNNReal_coe]
  have hpos : 0 < f n s := by
    have hh := hsn.1
    unfold negJump at hh
    split_ifs at hh with hp
    · exact hp.1
    · exact (lt_irrefl _ hh).elim
  have hhx : 0 < N20.rowStart α x ξ ζ r n := by
    by_contra ht
    rw [hrow] at hpos
    simp [cellProcess, ht] at hpos
  let d : DLoc := N4.driverPath hξ ((r n).1 (u n))
  have hd' : IsCadlag (preJumpPath (f n) (b n).toNNReal) := by
    rw [hbs, hrow]
    exact isCadlag_liveHistory (y := d) hhx (by rwa [hrow] at hpos)
  rw [hseg n, hE (⟨_, hd'⟩ : DLoc) (t - a)]
  change preJumpPath (f n) (b n).toNNReal (t - a) = cellAt α x y l (u n) t
  rw [preJumpPath, ite_eq_left hd, cellAt, ← htimes n, ENNReal.toNNReal_coe,
    ite_eq_left (ENNReal.coe_le_coe.mpr hlo)]

end GrowthFragmentationMartingales.N21
