/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.P41.CellObservations
public import GrowthFragmentationMartingales.Proofs.ExistsCellDriving
public import GrowthFragmentationMartingales.Proofs.P41.RowMarginals

/-!
# Proof of `ExistsTiltedLaw`

1. `N20.lintegral_tsum_daughterBirthWeight` computes the mean of the sum of ranked daughter
   weights. Normalize the resulting joint density for the fresh driver and daughter index.
2. `N20.isMarkovKernel_rowSelectionKernel` includes the other independent drivers in the fresh
   row. Iterate the row kernel with `Kernel.trajMeasure`.
3. `N20.lintegral_taggedRowTrajectory_prefix` identifies the finite marginals at a prescribed tag
   prefix. The successive factors telescope by `N20.birthWeight_rowStart_mul_rowSelectionDensity`.
4. `N20.isTiltedLaw_tiltedRows` gives the rectangle identity on the ordinary row space, for every
   `x > 0`. Export `existsTiltedLaw_proof : ExistsTiltedLaw`.
-/

public section

open MeasureTheory ProbabilityTheory Preorder Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales

namespace N20

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}

omit [MeasurableSpace Ω] in
private theorem cell_rows_congr (ξ : Ω → Path) (ζ : Ω → ℝ≥0∞) (α x : ℝ)
    {r r' : ℕ → Ulam → Ω} {n : ℕ} (hr : ∀ i ≤ n, r i = r' i) (u : Ulam) (hu : u.length ≤ n) :
    cell α x (fun v => ξ (r v.length v)) (fun v => ζ (r v.length v)) u =
      cell α x (fun v => ξ (r' v.length v)) (fun v => ζ (r' v.length v)) u := by
  induction u with
  | nil => simp only [cell, List.length_nil, hr 0 (Nat.zero_le n)]
  | cons j u ih =>
    rw [cell, cell, ih (Nat.le_of_succ_le hu), hr (j :: u).length hu]

private theorem genFiltration_ordinaryRows_le (hξ : IsDriver c ξ ζ μ) (α x : ℝ) (n : ℕ) :
    genFiltration α x (fun (r : ℕ → Ulam → Ω) u => ξ (r u.length u))
        (fun r u => ζ (r u.length u)) n ≤
      MeasurableSpace.comap (frestrictLe (π := fun _ => Ulam → Ω) n) inferInstance := by
  let E (p : Finset.Iic n → Ulam → Ω) (i : ℕ) := (extendRowPrefix n (fun j => (p j, 0)) i).1
  have hE : Measurable E := Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp ((measurable_extendRowPrefix n).comp
      (Measurable.of_eval fun j => (measurable_pi_apply j).prodMk measurable_const))).fst
  apply iSup₂_le
  intro u hu
  apply iSup_le
  intro s
  let h := isCellDriving_ordinaryRows hξ
  have hm := (measurable_cell_eval h α x u s).comp hE
  have he (r : ℕ → Ulam → Ω) :
      cell α x (fun v => ξ (r v.length v)) (fun v => ζ (r v.length v)) u s =
        cell α x (fun v => ξ (E (frestrictLe n r) v.length v))
          (fun v => ζ (E (frestrictLe n r) v.length v)) u s := by
    apply congrFun (cell_rows_congr ξ ζ α x (n := n) (r := r) (r' := E (frestrictLe n r)) ?_ u hu)
    intro i hi
    simp [E, extendRowPrefix, hi, frestrictLe_apply]
  let F (p : Finset.Iic n → Ulam → Ω) := cell α x (fun v => ξ (E p v.length v))
    (fun v => ζ (E p v.length v)) u s
  rw [show (fun r : ℕ → Ulam → Ω => cell α x (fun v => ξ (r v.length v)) (fun v => ζ (r v.length v)) u s) =
    F ∘ frestrictLe n from funext he, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (show Measurable F from hm).comap_le

/-- The probability law of the transcript, split into the array of drivers and its tag. -/
noncomputable def tiltedRows (hξ : IsDriver c ξ ζ μ) (α x : ℝ)
    {q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) :
    Measure ((ℕ → Ulam → Ω) × (ℕ → ℕ)) :=
  (taggedRowTrajectory hξ α x hq hneg).map (fun r => (fun i => (r i).1, fun i => (r i).2))

private theorem measurable_splitRows :
    Measurable (fun r : ℕ → (Ulam → Ω) × ℕ => (fun i => (r i).1, fun i => (r i).2)) :=
  (Measurable.of_eval fun i => (measurable_pi_apply i).fst).prodMk
    (Measurable.of_eval fun i => (measurable_pi_apply i).snd)

theorem isProbabilityMeasure_tiltedRows (hξ : IsDriver c ξ ζ μ) (α x : ℝ)
    {q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) :
    IsProbabilityMeasure (tiltedRows hξ α x hq hneg) := by
  let := isProbabilityMeasure_taggedRowTrajectory hξ α x hq hneg
  exact (Measure.isProbabilityMeasure_map_iff measurable_splitRows.aemeasurable).mpr inferInstance

/-- The finite marginal of the transcript gives `eqlam` on the ordinary driving realization. -/
theorem isTiltedLaw_tiltedRows (hξ : IsDriver c ξ ζ μ) (α : ℝ) {x q : ℝ}
    (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) :
    let _ := hξ.isProbabilityMeasure
    IsTiltedLaw α x (fun (r : ℕ → Ulam → Ω) u => ξ (r u.length u))
      (fun r u => ζ (r u.length u))
      (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : Ulam => μ) q
      (tiltedRows hξ α x hq hneg) := by
  classical
  let := hξ.isProbabilityMeasure
  let M := Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : Ulam => μ
  let Y (r : ℕ → Ulam → Ω) (u : Ulam) := ξ (r u.length u)
  let L (r : ℕ → Ulam → Ω) (u : Ulam) := ζ (r u.length u)
  dsimp only
  intro n Γ hΓ v hv
  obtain ⟨S, hS, rfl⟩ := genFiltration_ordinaryRows_le hξ α x n Γ hΓ
  obtain ⟨ℓ, hℓ⟩ := exists_leafAncestor_eq v
  rw [hv] at hℓ
  let F : (Finset.Iic n → Ulam → Ω) → ℝ≥0∞ := S.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hS
  have ht := lintegral_taggedRowTrajectory_prefix hξ α hx hq hneg ℓ n hF
  have hΓ' : MeasurableSet (frestrictLe (π := fun _ => Ulam → Ω) n ⁻¹' S) :=
    (measurable_frestrictLe (X := fun _ => Ulam → Ω) n) hS
  have hLeaf : MeasurableSet {l | leafAncestor l (n + 1) = v} := by
    simpa only [leafCylinder, hv] using measurableSet_leafCylinder v
  have hSet := hΓ'.prod hLeaf
  rw [tiltedRows, Measure.map_apply measurable_splitRows hSet,
    ← lintegral_indicator_one (measurable_splitRows hSet)]
  have he (r : ℕ → (Ulam → Ω) × ℕ) :
      (∀ i : Finset.Iic n, (r i).2 = ℓ i) ↔ leafAncestor (fun i => (r i).2) (n + 1) = v := by
    rw [← hℓ, leafAncestor_eq_iff]
    constructor
    · intro h i
      exact h ⟨i.val, Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.isLt)⟩
    · intro h i
      exact h ⟨i.val, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2)⟩
  have htest (r : ℕ → (Ulam → Ω) × ℕ) :
      ((fun d : ℕ → (Ulam → Ω) × ℕ => (fun i => (d i).1, fun i => (d i).2)) ⁻¹'
        ((frestrictLe n ⁻¹' S) ×ˢ {l | leafAncestor l (n + 1) = v})).indicator (1 : (ℕ → (Ulam → Ω) × ℕ) → ℝ≥0∞) r =
        if ∀ i : Finset.Iic n, (r i).2 = ℓ i then F (frestrictLe n (fun i => (r i).1)) else 0 := by
    simp only [indicator_apply, mem_preimage, mem_prod, mem_ofPred_eq, Pi.one_apply,
      ← he r, ite_and, F]
    split_ifs <;> rfl
  rw [lintegral_congr htest, ht, Real.rpow_neg hx.le, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hx q)]
  congr 1
  rw [← lintegral_indicator hΓ']
  change (∫⁻ r, birthWeight q (rowStart α x ξ ζ (fun i => (r i, ℓ i)) (n + 1)) *
      F (frestrictLe n r) ∂M) =
    ∫⁻ r, (frestrictLe n ⁻¹' S).indicator (fun d => birthWeight q (cell α x (Y d) (L d) v 0)) r ∂M
  apply lintegral_congr_ae
  filter_upwards [ae_birthWeight_cell_zero (isCellDriving_ordinaryRows hξ) α x q v] with r hr
  rw [rowStart_eq_initialSize]
  change birthWeight q (N6.initialSize α x (Y r) (L r) (leafAncestor ℓ (n + 1))) *
    F (frestrictLe n r) = _
  rw [hℓ]
  by_cases hs : frestrictLe n r ∈ S <;> simp [F, hs, Y, L, hr]

end N20

/-- The upper-root tilt exists on the same ordinary driving space for every positive size. -/
theorem existsTiltedLaw_proof : ExistsTiltedLaw := by
  intro c q α hc
  obtain ⟨Ω, mΩ, μ, ξ, ζ, hξ⟩ := exists_driver c
  let := hξ.isProbabilityMeasure
  refine ⟨ℕ → Ulam → Ω, inferInstance, _, _, _, N20.isCellDriving_ordinaryRows hξ, ?_⟩
  intro x hx
  have hq : c.IsRoot q := ⟨hc.2.1.le, hc.2.2.2.1⟩
  exact ⟨N20.tiltedRows hξ α x hq hc.1, N20.isProbabilityMeasure_tiltedRows hξ α x hq hc.1,
    N20.isTiltedLaw_tiltedRows hξ α hx hq hc.1⟩

end GrowthFragmentationMartingales
