/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P41.RowMarginals
public import GrowthFragmentationMartingales.Proofs.P41.CellObservations

public section

open MeasureTheory ProbabilityTheory Preorder Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

open N20 (extendRowPrefix measurable_extendRowPrefix isCellDriving_ordinaryRows measurable_cell_eval
  exists_leafAncestor_eq measurableSet_leafCylinder leafAncestor_eq_iff leafCylinder birthWeight
  ae_birthWeight_cell_zero rowStart_eq_initialSize rowStart taggedRowTrajectory
  lintegral_taggedRowTrajectory_prefix)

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

private theorem measurable_splitRows :
    Measurable (fun r : ℕ → (Ulam → Ω) × ℕ => (fun i => (r i).1, fun i => (r i).2)) :=
  (Measurable.of_eval fun i => (measurable_pi_apply i).fst).prodMk
    (Measurable.of_eval fun i => (measurable_pi_apply i).snd)

/-- The finite marginal of the transcript gives `eqlam` on the ordinary driving realization. -/
theorem isTiltedLaw_splitTrajectory (hξ : IsDriver c ξ ζ μ) (α : ℝ) {x q : ℝ}
    (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) :
    let _ := hξ.isProbabilityMeasure
    IsTiltedLaw α x (fun (r : ℕ → Ulam → Ω) u => ξ (r u.length u))
      (fun r u => ζ (r u.length u))
      (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : Ulam => μ) q
      ((taggedRowTrajectory hξ α x hq hneg).map
        (fun r => (fun i => (r i).1, fun i => (r i).2))) := by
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
  rw [Measure.map_apply measurable_splitRows hSet,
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


end GrowthFragmentationMartingales.N21
