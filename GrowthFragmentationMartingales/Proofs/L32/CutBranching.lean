/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.CutRelabel

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N6

/-- Assemble the restarted daughter rows in the prescribed ranking of the
mother's past. -/
@[expose] noncomputable def branchRowsAtCut (α : ℝ) (t : ℝ≥0) (n : ℕ)
    (g : Path) (r : Iic t → ℝ) (C : PopulationPath)
    (D : ℕ → DrivingArray × (Ulam → DrivingArray)) : CutObservation t :=
  joinCutRows (negJumpTime g) r C (fun j =>
    branchingCutRow α (cutRowSize g j) t (negJumpTime g j).toNNReal n (D j))

theorem measurable_branchRowsAtCut {A : Type*} [MeasurableSpace A] {α : ℝ} {t : ℝ≥0}
    {n : ℕ} {g : A → Path} {r : A → Iic t → ℝ} {C : A → PopulationPath}
    {D : A → ℕ → DrivingArray × (Ulam → DrivingArray)}
    (hb : ∀ j, Measurable (fun a => negJumpTime (g a) j))
    (hz : ∀ j, Measurable (fun a => negJumpSize (g a) j))
    (hr : Measurable r) (hC : Measurable C) (hD : ∀ j, Measurable (fun a => D a j)) :
    Measurable (fun a => branchRowsAtCut α t n (g a) (r a) (C a) (D a)) :=
  measurable_joinCutRows hb hr hC (fun j => measurable_branchingCutRow
    (measurable_cutRowSize (hz j)) (hb j).ennreal_toNNReal (hD j) α t n)

/-- Change the rank convention for the observed daughters and their coupled
fresh copies together. -/
theorem branchRowsAtCut_reindex {α x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    (t : ℝ≥0) (d : KilledDriver) (hf : jumpPowerSum (motherPath α x d) q ⊤ ≠ ⊤)
    (n : ℕ) (r : Iic t → ℝ) (C : PopulationPath)
    (D : ℕ → DrivingArray × (Ulam → DrivingArray)) :
    branchRowsAtCut α t n (motherPath α x d) r C D =
      branchRowsAtCut α t n (cutPrefix (α := α) hx t d) r C
        (fun j => D (cutPrefixRank (α := α) hx t d j)) := by
  classical
  let f := motherPath α x d
  let g := cutPrefix (α := α) hx t d
  let F (b : ℝ≥0∞) (z : ℝ) (j : ℕ) :=
    branchingCutRow α (if 0 < z then z else 1) t b.toNNReal n (D j)
  exact Prod.ext
    (funext fun s => congrArg (rootAtom (r s) + ·)
      (sum_cutPrefix hx hq t d hf (fun b z j => (F b z j).1 s)))
    (funext fun s => congrArg (C s + ·)
      (sum_cutPrefix hx hq t d hf (fun b z j => (F b z j).2 s)))

/-- Once the mother is fixed, replacing the old daughter continuations
preserves the history and future observation jointly. -/
theorem lintegral_cutRows_daughters {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) {α : ℝ} {t : ℝ≥0} {n : ℕ}
    (ih : ∀ z > 0, ∀ b, GenerationBranchingLaw α z ξ ζ μ b n)
    (g : Path) (r : Iic t → ℝ) (C : PopulationPath) (H : CutObservation t → ℝ≥0∞)
    (hH : Measurable H) :
    let ν := μ.map (drivingArray hξ)
    (∫⁻ D, H (joinCutRows (negJumpTime g) r C (fun j =>
      actualCutRow α (cutRowSize g j) t (negJumpTime g j).toNNReal n (D j)))
      ∂Measure.infinitePi (fun _ : ℕ => ν)) =
    ∫⁻ D, H (branchRowsAtCut α t n g r C D)
      ∂Measure.infinitePi (fun _ : ℕ => ν.prod (Measure.infinitePi fun _ : Ulam => ν)) := by
  let ν := μ.map (drivingArray hξ)
  let N := Measure.infinitePi fun _ : ℕ => ν
  let M := Measure.infinitePi fun _ : ℕ => ν.prod (Measure.infinitePi fun _ : Ulam => ν)
  let A (D : ℕ → DrivingArray) (j : ℕ) :=
    actualCutRow α (cutRowSize g j) t (negJumpTime g j).toNNReal n (D j)
  let B (D : ℕ → DrivingArray × (Ulam → DrivingArray)) (j : ℕ) :=
    branchingCutRow α (cutRowSize g j) t (negJumpTime g j).toNNReal n (D j)
  let K (Y : ℕ → CutObservation t) := H (joinCutRows (negJumpTime g) r C Y)
  have hK : Measurable K := hH.comp (measurable_joinCutRows (fun _ => measurable_const)
    measurable_const measurable_const fun j => measurable_pi_apply j)
  have hA : Measurable A := Measurable.of_eval fun j =>
    measurable_actualCutRow measurable_const measurable_const (measurable_pi_apply j) α t n
  have hB : Measurable B := Measurable.of_eval fun j =>
    measurable_branchingCutRow measurable_const measurable_const (measurable_pi_apply j) α t n
  have h : N.map A = M.map B := GenerationBranchingLaw.map_cutRows hξ
    (fun j => (negJumpTime g j).toNNReal) (cutRowSize g)
    (fun j => ih _ (cutRowSize_pos g j) _)
  change (∫⁻ D, K (A D) ∂N) = ∫⁻ D, K (B D) ∂M
  rw [← lintegral_map hK hA, h, lintegral_map hK hB]

end GrowthFragmentationMartingales.N6
