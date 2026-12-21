/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.FiniteCellSuprema
public import GrowthFragmentationMartingales.Proofs.T42.ReassembledTilt
public import GrowthFragmentationMartingales.Proofs.T42.LawTransfer
public import GrowthFragmentationMartingales.Proofs.T42.TaggedDataLaw
public import GrowthFragmentationMartingales.Proofs.P41.CutMass

@[expose] public section

open MeasureTheory Set List
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N28

open N6 N21
open N20 (tsum_root_add_rows)

/-- Power of lifetime suprema outside the subtree rooted at a prescribed ancestor. -/
noncomputable def offBranchSupPower (q : ℝ) (n : ℕ) (p : TaggedCells) : ℝ≥0∞ :=
  ∑' u : Ulam, if leafAncestor p.2 n <:+ u then 0 else cellSupPower q (p.1 u)

private theorem measurable_offBranchSupPower (q : ℝ) (n : ℕ) :
    Measurable (offBranchSupPower q n) := by
  classical
  unfold offBranchSupPower
  apply Measurable.tsum
  intro u
  have he : {p : TaggedCells | leafAncestor p.2 n <:+ u} =
      ⋃ a : {a : Ulam // a <:+ u}, {p | leafAncestor p.2 n = a} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨a, ha⟩ => ha.symm ▸ a.2⟩
  have hm : MeasurableSet {p : TaggedCells | leafAncestor p.2 n <:+ u} := by
    rw [he]
    exact MeasurableSet.iUnion fun a =>
      measurable_snd (measurableSet_leafCylinder n a.1)
  exact measurable_const.ite hm ((measurable_cellSupPower q).comp
    ((measurable_pi_apply u).comp measurable_fst))

private theorem ae_offBranch_transfer {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    {μ : Measure Ω} {ν : Measure A} {c : Characteristics} {α x ω q : ℝ}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {y : A → Ulam → Path} {l : A → Ulam → ℝ≥0∞}
    {P : Measure (Ω × (ℕ → ℕ))} {Q : Measure (A × (ℕ → ℕ))}
    (hx : 0 < x) (hω : c.IsRoot ω) (hn : c.levy (Iio 0) ≠ 0)
    (h : IsCellDriving c ξ ζ μ) (h' : IsCellDriving c y l ν)
    (hP : IsTiltedLaw α x ξ ζ μ ω P) (hQ : IsTiltedLaw α x y l ν ω Q)
    (n : ℕ) (hae : ∀ᵐ p ∂Q, offBranchSupPower q n (observe α x y l p) ≠ ⊤) :
    ∀ᵐ p ∂P, offBranchSupPower q n (observe α x ξ ζ p) ≠ ⊤ := by
  let S := {p : TaggedCells | offBranchSupPower q n p ≠ ⊤}
  have hS : MeasurableSet S := ((measurable_offBranchSupPower q n) (measurableSet_singleton ⊤)).compl
  apply (ae_map_iff (measurable_observe h α x).aemeasurable hS).mp
  rw [map_taggedCells_eq_of_isCellDriving hx hω hn h h' hP hQ]
  exact (ae_map_iff (measurable_observe h' α x).aemeasurable hS).mpr hae

private theorem cell_assembleSamples_eq (α x : ℝ) {E : Type*} (ξ : E → Path) (ζ : E → ℝ≥0∞)
    (d : E) (D : ℕ → Ulam → E) (u : Ulam) (j : ℕ) :
    let Y := assembleTreeSamples d D
    cell α x (fun v => ξ (Y v)) (fun v => ζ (Y v)) (u ++ [j]) =
      cell α (negJumpSize (cellProcess α x (ξ d) (ζ d)) j)
        (fun v => ξ (D j v)) (fun v => ζ (D j v)) u := by
  dsimp only
  rw [cell_subtree]
  simp only [initialSize, cell, assembleTreeSamples_nil, assembleTreeSamples_append]

private theorem offBranchSupPower_reassemble_le {E : Type*} (ξ : E → Path) (ζ : E → ℝ≥0∞)
    (α x q : ℝ) (n j : ℕ) (d : E) (D : ℕ → Ulam → E) (v : TaggedTree E) :
    let Y := assembleTreeSamples d D
    let z := negJumpSize (cellProcess α x (ξ d) (ζ d)) j
    offBranchSupPower q (n + 1)
      (observe α x (fun W u => ξ (W u)) (fun W u => ζ (W u)) (reassembleTaggedTree j (d, D, v))) ≤
      (∑' u, cellSupPower q (cell α x (fun w => ξ (Y w)) (fun w => ζ (Y w)) u)) +
        offBranchSupPower q n (observe α z (fun W u => ξ (W u)) (fun W u => ζ (W u)) v) := by
  classical
  dsimp only
  let z := negJumpSize (cellProcess α x (ξ d) (ζ d)) j
  let Y := assembleTreeSamples d D
  let D' (k : ℕ) := if k = j then v.1 else D k
  let Y' := assembleTreeSamples d D'
  let a := leafAncestor v.2 n
  let A (u : Ulam) := cellSupPower q (cell α x (fun w => ξ (Y w)) (fun w => ζ (Y w)) u)
  let B (u : Ulam) := if a <:+ u then 0 else cellSupPower q (cell α z
    (fun w => ξ (v.1 w)) (fun w => ζ (v.1 w)) u)
  let C (u : Ulam) := if a ++ [j] <:+ u then 0 else
    cellSupPower q (cell α x (fun w => ξ (Y' w)) (fun w => ζ (Y' w)) u)
  have he : offBranchSupPower q (n + 1)
      (observe α x (fun W u => ξ (W u)) (fun W u => ζ (W u)) (reassembleTaggedTree j (d, D, v))) =
      ∑' u, C u := by
    simp only [offBranchSupPower, observe, reassembleTaggedTree, leafAncestor_prependTag, C, a, Y', D']
  rw [he]
  change (∑' u, C u) ≤ (∑' u, A u) + ∑' u, B u
  rw [tsum_root_add_rows C, tsum_root_add_rows A]
  have hs : C [] = A [] := by simp [C, A, Y, Y', cell, D']
  rw [hs, add_assoc]
  apply add_le_add_right
  rw [← tsum_ite_eq j (fun _ : ℕ => ∑' u, B u), ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro k
  by_cases hk : k = j
  · subst k
    simp only [ite_true]
    apply le_add_left
    apply ENNReal.tsum_le_tsum
    intro u
    have hsuf : a ++ [j] <:+ u ++ [j] ↔ a <:+ u := by
      constructor
      · rintro ⟨w, hw⟩
        exact ⟨w, List.append_cancel_right (by simpa only [List.append_assoc] using hw)⟩
      · rintro ⟨w, rfl⟩
        exact ⟨w, (List.append_assoc w a [j]).symm⟩
    simp only [C, B, hsuf, Y', cell_assembleSamples_eq, D', ite_true, z, le_rfl]
  · simp only [hk, ite_false, add_zero]
    apply ENNReal.tsum_le_tsum
    intro u
    simp only [C, A, Y', Y, cell_assembleSamples_eq, D', hk, ite_false]
    split_ifs
    · exact zero_le
    · exact le_rfl

/-- The full side-cell suprema off any finite ancestral prefix are summable
under the tilted law. -/
theorem ae_tilted_offBranchSupPower_ne_top {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {α x p r ω : ℝ} (hx : 0 < x) (hp : 0 < p) (hpr : p < r)
    (hk : c.kappa p < 0) (hr : c.kappa r < 0)
    (hω : c.IsRoot ω) (hn : c.levy (Iio 0) ≠ 0)
    (h : IsCellDriving c ξ ζ μ) {P : Measure (Ω × (ℕ → ℕ))}
    (hP : IsTiltedLaw α x ξ ζ μ ω P) (n : ℕ) :
    ∀ᵐ w ∂P, offBranchSupPower p n (observe α x ξ ζ w) ≠ ⊤ := by
  let hξ := h.isDriver []
  let _ := hξ.isProbabilityMeasure
  let ξ₀ (W : Ulam → Ω) (u : Ulam) := ξ (W u) []
  let ζ₀ (W : Ulam → Ω) (u : Ulam) := ζ (W u) []
  let M := Measure.infinitePi fun _ : Ulam => μ
  let Q := Measure.infinitePi fun _ : ℕ => M
  let T (a : PositiveMass) := tiltedTreeKernel hξ α hω hn a
  let D := T ⟨1, one_pos⟩
  have h₀ : IsCellDriving c ξ₀ ζ₀ M := isCellDriving_iidTree hξ
  have hT (a : PositiveMass) : IsTiltedLaw α a.1 ξ₀ ζ₀ M ω (T a) :=
    isTiltedLaw_tiltedTreeKernel hξ α a hω hn
  let _ : IsProbabilityMeasure D :=
    (isMarkovKernel_tiltedTreeKernel hξ α hω hn).isProbabilityMeasure _
  have aux (n : ℕ) (a : PositiveMass) : ∀ᵐ w ∂T a, offBranchSupPower p n
      (observe α a.1 ξ₀ ζ₀ w) ≠ ⊤ := by
    induction n generalizing a with
    | zero => exact ae_of_all _ fun w => by simp [offBranchSupPower]
    | succ n ih =>
      let R := reassembledTilt hξ α a hω hn
      have hR : IsTiltedLaw α a.1 ξ₀ ζ₀ M ω R :=
        isTiltedLaw_reassembledTilt hξ α a hω hn
      apply ae_offBranch_transfer a.2 hω hn h₀ h₀ (hT a) hR (n + 1)
      let S := {w : TaggedTree Ω | offBranchSupPower p (n + 1) (observe α a.1 ξ₀ ζ₀ w) = ⊤}
      have hS : MeasurableSet S :=
        (measurable_offBranchSupPower p (n + 1)).comp (measurable_observe h₀ α a.1)
          (measurableSet_singleton ⊤)
      let F : TaggedTree Ω → ℝ≥0∞ := S.indicator 1
      have hF : Measurable F := measurable_const.indicator hS
      have hOrd : ∀ᵐ z ∂μ.prod Q, (∑' u, cellSupPower p
          (cell α a.1 (ξ₀ (assembleTreeSamples z.1 z.2)) (ζ₀ (assembleTreeSamples z.1 z.2)) u)) ≠ ⊤ := by
        have hmap := map_assembleTreeSamples μ
        have hg := ae_tsum_cellSupPower_ne_top (α := α) (x := a.1) hp hpr hk hr hn h₀
        change ∀ᵐ w ∂(Measure.infinitePi fun _ : Ulam => μ),
          (∑' u, cellSupPower p (cell α a.1 (ξ₀ w) (ζ₀ w) u)) ≠ ⊤ at hg
        rw [← hmap] at hg
        exact ae_of_ae_map measurable_assembleTreeSamples.aemeasurable hg
      have hOrd' := Measure.ae_ae_of_ae_prod hOrd
      have hz : (∫⁻ w, F w ∂R) = 0 := by
        rw [lintegral_reassembledTilt hξ α a hω hn hF]
        refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.mpr fun j => ?_)
        refine (lintegral_congr_ae ?_).trans lintegral_zero
        filter_upwards [hOrd'] with d hd
        refine (lintegral_congr_ae ?_).trans lintegral_zero
        filter_upwards [hd] with D' hD'
        by_cases hw : N20.daughterBirthWeight α ω a.1 (N4.driverPath hξ d, ζ d []) j = 0
        · rw [hw, zero_mul]
        have hsize := (daughterBirthWeight_live (N4.driverPath hξ d, ζ d []) hw).1
        let z := negJumpSize (cellProcess α a.1 (ξ d []) (ζ d [])) j
        have hz' : 0 < z := hsize
        let u : PositiveMass := ⟨z, hz'⟩
        have hD₀ : IsTiltedLaw α z ξ₀ ζ₀ M ω D := isTiltedLaw_of_unit h₀ hz' (hT ⟨1, one_pos⟩)
        have hTail := ae_offBranch_transfer hz' hω hn h₀ h₀ hD₀ (hT u) n (ih u)
        have hIZ : (∫⁻ w, F (reassembleTaggedTree j (d, D', w)) ∂D) = 0 := by
          refine (lintegral_congr_ae ?_).trans lintegral_zero
          filter_upwards [hTail] with v hv
          apply indicator_of_notMem
          exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hD', hv⟩)
            (offBranchSupPower_reassemble_le (fun w => ξ w []) (fun w => ζ w []) α a.1 p n j d D' v)
        rw [hIZ, mul_zero]
      rw [lintegral_indicator_one hS] at hz
      exact ae_iff.mpr (by simpa only [not_not] using hz)
  exact ae_offBranch_transfer hx hω hn h h₀ hP (hT ⟨x, hx⟩) n (aux n ⟨x, hx⟩)

end GrowthFragmentationMartingales.N28
