/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.SegmentTransition
public import GrowthFragmentationMartingales.Proofs.ExistsTiltedLaw

public section

open MeasureTheory ProbabilityTheory Preorder Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

open N20 (rowStart rowAddress rowSelectionKernel daughterSelectionKernel extendRowPrefix
  taggedRowTrajectory measurable_rowStart measurable_rowAddress measurable_row_eval
  measurable_extendRowPrefix rowStart_congr rowAddress_congr)

local instance : MeasurableSpace Ulam := ⊤

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}

/-- One row of the transcript and its choice of daughter. -/
abbrev TagRow (Ω : Type*) := (Ulam → Ω) × ℕ

/-- Apply the segment observation to a row at its current address and starting mass. -/
@[expose] noncomputable def rowBirthSegment (hξ : IsDriver c ξ ζ μ) (α x : ℝ)
    (u : Ulam) (p : TagRow Ω) : TagSegment :=
  birthSegment α x (N4.driverPath hξ (p.1 u), ζ (p.1 u)) p.2

theorem measurable_rowBirthSegment (hξ : IsDriver c ξ ζ μ) (α : ℝ) :
    Measurable (fun p : (ℝ × Ulam) × TagRow Ω => rowBirthSegment hξ α p.1.1 p.1.2 p.2) := by
  have he : Measurable (fun p : (ℝ × Ulam) × TagRow Ω => p.2.1 p.1.2) :=
    measurable_row_eval.comp (measurable_fst.snd.prodMk measurable_snd.fst)
  let input (p : (ℝ × Ulam) × TagRow Ω) : (ℝ × N6.KilledDriver) × ℕ :=
    ((p.1.1, (N4.driverPath hξ (p.2.1 p.1.2), ζ (p.2.1 p.1.2))), p.2.2)
  have hm : Measurable (fun v : Ω => (N4.driverPath hξ v, ζ v)) :=
    (N4.measurable_driverPath hξ).prodMk hξ.measurable_lifetime
  have hi : Measurable input :=
    (measurable_fst.fst.prodMk (hm.comp he)).prodMk measurable_snd.snd
  let segment (p : (ℝ × N6.KilledDriver) × ℕ) := birthSegment α p.1.1 p.1.2 p.2
  have hs : Measurable segment := measurable_birthSegment α
  change Measurable (segment ∘ input)
  exact hs.comp hi

/-- Read the segment actually revealed at a generation. -/
@[expose] noncomputable def rowSegment (hξ : IsDriver c ξ ζ μ) (α x : ℝ)
    (r : ℕ → TagRow Ω) (n : ℕ) : TagSegment :=
  rowBirthSegment hξ α (rowStart α x ξ ζ r n) (rowAddress r n) (r n)

theorem measurable_rowSegment (hξ : IsDriver c ξ ζ μ) (α x : ℝ) (n : ℕ) :
    Measurable (fun r : ℕ → TagRow Ω => rowSegment hξ α x r n) := by
  let input (r : ℕ → TagRow Ω) : (ℝ × Ulam) × TagRow Ω :=
    ((rowStart α x ξ ζ r n, rowAddress r n), r n)
  have hi : Measurable input :=
    (((measurable_rowStart hξ α x n).prodMk (measurable_rowAddress n)).prodMk (measurable_pi_apply n))
  let segment (p : (ℝ × Ulam) × TagRow Ω) := rowBirthSegment hξ α p.1.1 p.1.2 p.2
  have hs : Measurable segment := measurable_rowBirthSegment hξ α
  change Measurable (segment ∘ input)
  exact hs.comp hi

theorem rowSegment_nextSize (hξ : IsDriver c ξ ζ μ) (α x : ℝ) (r : ℕ → TagRow Ω) (n : ℕ) :
    (rowSegment hξ α x r n).2 = rowStart α x ξ ζ r (n + 1) := rfl

theorem rowSegment_congr (hξ : IsDriver c ξ ζ μ) (α x : ℝ) {r r' : ℕ → TagRow Ω}
    {n : ℕ} (h : ∀ i ≤ n, r i = r' i) :
    rowSegment hξ α x r n = rowSegment hξ α x r' n := by
  have hlt : ∀ i < n, r i = r' i := fun i hi => h i hi.le
  unfold rowSegment
  rw [rowStart_congr α x ξ ζ n hlt, rowAddress_congr n hlt, h n le_rfl]

private theorem lintegral_rowBirthSegment (hξ : IsDriver c ξ ζ μ) (α q x : ℝ) (u : Ulam)
    {F : TagSegment → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (rowBirthSegment hξ α x u p) ∂rowSelectionKernel hξ α q (u, x)) =
      ∫⁻ p, F (birthSegment α x (N4.driverPath hξ p.1, ζ p.1) p.2)
        ∂daughterSelectionKernel hξ α q x := by
  let π (p : TagRow Ω) := (p.1 u, p.2)
  let input (p : Ω × ℕ) : (ℝ × N6.KilledDriver) × ℕ :=
    ((x, (N4.driverPath hξ p.1, ζ p.1)), p.2)
  have hd : Measurable (fun v : Ω => (N4.driverPath hξ v, ζ v)) :=
    (N4.measurable_driverPath hξ).prodMk hξ.measurable_lifetime
  have hi : Measurable input :=
    (measurable_const.prodMk (hd.comp measurable_fst)).prodMk measurable_snd
  let g (p : (ℝ × N6.KilledDriver) × ℕ) := birthSegment α p.1.1 p.1.2 p.2
  let f := F ∘ g ∘ input
  have hg : Measurable g := measurable_birthSegment α
  have hf : Measurable f := hF.comp (hg.comp hi)
  have hπ : Measurable π := ((measurable_pi_apply u).comp measurable_fst).prodMk measurable_snd
  change (∫⁻ p, f (π p) ∂rowSelectionKernel hξ α q (u, x)) = _
  rw [← lintegral_map hf hπ, map_rowSelection_daughter hξ α q x u]
  rfl

/-- The first segment of the transcript is sampled from the one-parent kernel. -/
theorem lintegral_rowSegment_zero (hξ : IsDriver c ξ ζ μ) (α x : ℝ)
    {q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    {F : TagSegment → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ r, F (rowSegment hξ α x r 0) ∂taggedRowTrajectory hξ α x hq hneg) =
      ∫⁻ p, F (birthSegment α x (N4.driverPath hξ p.1, ζ p.1) p.2)
        ∂daughterSelectionKernel hξ α q x := by
  let input (p : TagRow Ω) : (ℝ × Ulam) × TagRow Ω := ((x, []), p)
  have hi : Measurable input := measurable_const.prodMk measurable_id
  let segment (p : (ℝ × Ulam) × TagRow Ω) := rowBirthSegment hξ α p.1.1 p.1.2 p.2
  have hs : Measurable segment := measurable_rowBirthSegment hξ α
  let G := F ∘ segment ∘ input
  have hG : Measurable G := hF.comp (hs.comp hi)
  change (∫⁻ r, G (r 0) ∂taggedRowTrajectory hξ α x hq hneg) = _
  rw [N20.lintegral_taggedRowTrajectory_zero hξ α x hq hneg hG]
  exact lintegral_rowBirthSegment hξ α q x [] hF

/-- Conditional integral of the next segment against any test of all earlier
segments. The kernel starts from the daughter mass of the last segment. -/
theorem lintegral_rowSegment_succ (hξ : IsDriver c ξ ζ μ) (α x : ℝ)
    {q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (n : ℕ) {F : (Finset.Iic n → TagSegment) × TagSegment → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ r, F (frestrictLe n (rowSegment hξ α x r), rowSegment hξ α x r (n + 1))
        ∂taggedRowTrajectory hξ α x hq hneg) =
      ∫⁻ r, ∫⁻ s, F (frestrictLe n (rowSegment hξ α x r), s)
        ∂segmentTransition hξ α hq hneg (rowSegment hξ α x r n).2
        ∂taggedRowTrajectory hξ α x hq hneg := by
  have hR : Measurable (fun p : (Finset.Iic n → TagRow Ω) × TagRow Ω => extendRowPrefix n p.1) :=
    (measurable_extendRowPrefix n).comp measurable_fst
  let select (p : (Finset.Iic n → TagRow Ω) × TagRow Ω) : (ℝ × Ulam) × TagRow Ω :=
    let r := extendRowPrefix n p.1
    ((rowStart α x ξ ζ r (n + 1), rowAddress r (n + 1)), p.2)
  have hselect : Measurable select :=
    ((((measurable_rowStart hξ α x (n + 1)).prodMk (measurable_rowAddress (n + 1))).comp
      hR).prodMk measurable_snd)
  let segment (p : (ℝ × Ulam) × TagRow Ω) := rowBirthSegment hξ α p.1.1 p.1.2 p.2
  have hs : Measurable segment := measurable_rowBirthSegment hξ α
  let past (p : (Finset.Iic n → TagRow Ω) × TagRow Ω) :=
    frestrictLe n (rowSegment hξ α x (extendRowPrefix n p.1))
  have hprefix : Measurable past :=
    Measurable.of_eval fun i => (measurable_rowSegment hξ α x i.1).comp hR
  let F' := F ∘ (fun p => (past p, (segment ∘ select) p))
  have hF' : Measurable F' := hF.comp (hprefix.prodMk (hs.comp hselect))
  have he (r : ℕ → TagRow Ω) (p : TagRow Ω) :
      F' (frestrictLe n r, p) =
        F (frestrictLe n (rowSegment hξ α x r),
          rowBirthSegment hξ α (rowStart α x ξ ζ r (n + 1)) (rowAddress r (n + 1)) p) := by
    have hr (i : ℕ) (hi : i ≤ n) : extendRowPrefix n (frestrictLe n r) i = r i := by
      simp [extendRowPrefix, hi, frestrictLe_apply]
    have hpre : frestrictLe n (rowSegment hξ α x (extendRowPrefix n (frestrictLe n r))) =
        frestrictLe n (rowSegment hξ α x r) := by
      funext i
      exact rowSegment_congr hξ α x (fun j hj => hr j (hj.trans (Finset.mem_Iic.mp i.2)))
    have hlat : ∀ i < n + 1, extendRowPrefix n (frestrictLe n r) i = r i :=
      fun i hi => hr i (Nat.le_of_lt_succ hi)
    simp only [F', Function.comp_apply, past, segment, select, hpre, rowStart_congr α x ξ ζ _ hlat,
      rowAddress_congr _ hlat]
  calc
    _ = ∫⁻ r, F' (frestrictLe n r, r (n + 1)) ∂taggedRowTrajectory hξ α x hq hneg := by
      apply lintegral_congr
      intro r
      exact (he r (r (n + 1))).symm
    _ = _ := by
      rw [N20.lintegral_taggedRowTrajectory_succ hξ α x hq hneg n hF']
      apply lintegral_congr
      intro r
      let J (s : TagSegment) := F (frestrictLe n (rowSegment hξ α x r), s)
      have hJ : Measurable J := hF.comp (measurable_const.prodMk measurable_id)
      rw [rowSegment_nextSize, lintegral_segmentTransition hξ α _ hq hneg hJ,
        ← lintegral_rowBirthSegment hξ α q _ (rowAddress r (n + 1)) hJ]
      exact lintegral_congr (he r)

end GrowthFragmentationMartingales.N21
