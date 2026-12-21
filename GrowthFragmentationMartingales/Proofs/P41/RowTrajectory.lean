/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P41.RowKernel
public import GrowthFragmentationMartingales.Proofs.P41.Cylinders
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

public section

open MeasureTheory ProbabilityTheory Set Preorder
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N20

local instance : MeasurableSpace Ulam := ⊤

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}

/-- The selected address just before sampling row `n`. -/
@[expose] def rowAddress (r : ℕ → (Ulam → Ω) × ℕ) (n : ℕ) : Ulam :=
  leafAncestor (fun i => (r i).2) n

theorem measurable_rowAddress (n : ℕ) :
    Measurable (fun r : ℕ → (Ulam → Ω) × ℕ => rowAddress r n) :=
  (measurable_leafAncestor n).comp (Measurable.of_eval fun i => (measurable_pi_apply i).snd)

/-- The selected parent's starting size, obtained from the preceding rows and tags. -/
@[expose] noncomputable def rowStart (α x : ℝ) (ξ : Ω → Path) (ζ : Ω → ℝ≥0∞)
    (r : ℕ → (Ulam → Ω) × ℕ) : ℕ → ℝ
  | 0 => x
  | n + 1 =>
    let d := (r n).1 (rowAddress r n)
    negJumpSize (cellProcess α (rowStart α x ξ ζ r n) (ξ d) (ζ d)) (r n).2

theorem measurable_rowStart (hξ : IsDriver c ξ ζ μ) (α x : ℝ) (n : ℕ) :
    Measurable (fun r : ℕ → (Ulam → Ω) × ℕ => rowStart α x ξ ζ r n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let d (r : ℕ → (Ulam → Ω) × ℕ) := (r n).1 (rowAddress r n)
    have hd : Measurable d := measurable_row_eval.comp
      ((measurable_rowAddress n).prodMk (measurable_pi_apply n).fst)
    have hsize (j : ℕ) : Measurable (fun p : ℝ × Ω => negJumpSize
        (cellProcess α p.1 (ξ p.2) (ζ p.2)) j) :=
      (N6.measurable_ranked_cellProcess measurable_fst
        ((N4.measurable_driverPath hξ).comp measurable_snd)
        (hξ.measurable_lifetime.comp measurable_snd) α j).2
    have h : Measurable (fun p : (ℝ × Ω) × ℕ => negJumpSize
        (cellProcess α p.1.1 (ξ p.1.2) (ζ p.1.2)) p.2) := measurable_from_prod_countable_left hsize
    exact h.comp ((ih.prodMk hd).prodMk (measurable_pi_apply n).snd)

omit [MeasurableSpace Ω] in
/-- The recursion on the transcript gives the birth size in the assembled cell system. -/
theorem rowStart_eq_initialSize (α x : ℝ) (ξ : Ω → Path) (ζ : Ω → ℝ≥0∞)
    (r : ℕ → (Ulam → Ω) × ℕ) (n : ℕ) :
    rowStart α x ξ ζ r n = N6.initialSize α x
      (fun u => ξ ((r u.length).1 u)) (fun u => ζ ((r u.length).1 u)) (rowAddress r n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : rowAddress r (n + 1) = (r n).2 :: rowAddress r n := leafAncestor_succ _ _
    have hl : (rowAddress r n).length = n := leafAncestor_length _ _
    have hc (α x : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) (u : Ulam) :
        cell α x y l u = cellProcess α (N6.initialSize α x y l u) (y u) (l u) := by
      cases u <;> rfl
    rw [rowStart, he, N6.initialSize, hc, ← ih, hl]

@[expose] def extendRowPrefix (n : ℕ) (r : Finset.Iic n → (Ulam → Ω) × ℕ) : ℕ → (Ulam → Ω) × ℕ :=
  fun i => if hi : i ≤ n then r ⟨i, Finset.mem_Iic.mpr hi⟩ else r ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩

theorem measurable_extendRowPrefix (n : ℕ) :
    Measurable (extendRowPrefix (Ω := Ω) n) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i ≤ n
  · let j : Finset.Iic n := ⟨i, Finset.mem_Iic.mpr hi⟩
    simpa only [extendRowPrefix, dite_eq_left hi] using (measurable_pi_apply j)
  · let j : Finset.Iic n := ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩
    simpa only [extendRowPrefix, dite_eq_right hi] using (measurable_pi_apply j)

/-- The transition after row `n` uses only the revealed prefix. -/
noncomputable def rowTransition (hξ : IsDriver c ξ ζ μ) (α x q : ℝ) (n : ℕ) :
    Kernel (Finset.Iic n → (Ulam → Ω) × ℕ) ((Ulam → Ω) × ℕ) :=
  (rowSelectionKernel hξ α q).comap
    (fun r => (rowAddress (extendRowPrefix n r) (n + 1),
      rowStart α x ξ ζ (extendRowPrefix n r) (n + 1)))
    (((measurable_rowAddress (n + 1)).prodMk (measurable_rowStart hξ α x (n + 1))).comp
      (measurable_extendRowPrefix n))

theorem isMarkovKernel_rowTransition (hξ : IsDriver c ξ ζ μ) (α x : ℝ)
    {q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) (n : ℕ) :
    IsMarkovKernel (rowTransition hξ α x q n) := by
  let := isMarkovKernel_rowSelectionKernel hξ α hq hneg
  unfold rowTransition
  infer_instance

/-- The law of the whole revealed sequence of driver rows and daughter indices. -/
noncomputable def taggedRowTrajectory (hξ : IsDriver c ξ ζ μ) (α x : ℝ)
    {q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) :
    Measure (ℕ → (Ulam → Ω) × ℕ) :=
  letI (n : ℕ) := isMarkovKernel_rowTransition hξ α x hq hneg n
  Kernel.trajMeasure (rowSelectionKernel hξ α q ([], x)) (rowTransition hξ α x q)

theorem isProbabilityMeasure_taggedRowTrajectory (hξ : IsDriver c ξ ζ μ) (α x : ℝ)
    {q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) :
    IsProbabilityMeasure (taggedRowTrajectory hξ α x hq hneg) := by
  let := isMarkovKernel_rowSelectionKernel hξ α hq hneg
  unfold taggedRowTrajectory
  infer_instance

omit [MeasurableSpace Ω] in
theorem rowAddress_congr {r s : ℕ → (Ulam → Ω) × ℕ} (n : ℕ) (h : ∀ i < n, r i = s i) :
    rowAddress r n = rowAddress s n := by
  unfold rowAddress leafAncestor
  exact congrArg (fun g : Fin n → ℕ => (List.ofFn g).reverse)
    (funext fun i => congrArg Prod.snd (h i i.isLt))

omit [MeasurableSpace Ω] in
theorem rowStart_congr (α x : ℝ) (ξ : Ω → Path) (ζ : Ω → ℝ≥0∞)
    {r s : ℕ → (Ulam → Ω) × ℕ} (n : ℕ) (h : ∀ i < n, r i = s i) :
    rowStart α x ξ ζ r n = rowStart α x ξ ζ s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp i (hi : i < n) := h i (Nat.lt_succ_of_lt hi)
    rw [rowStart, rowStart, ih hp, rowAddress_congr n hp, h n (Nat.lt_succ_self n)]

/-- The transition reads the actual address and mass of the selected parent from the prefix. -/
theorem rowTransition_apply_restrict (hξ : IsDriver c ξ ζ μ) (α x q : ℝ) (n : ℕ)
    (r : ℕ → (Ulam → Ω) × ℕ) :
    rowTransition hξ α x q n (fun i => r i) =
      rowSelectionKernel hξ α q (rowAddress r (n + 1), rowStart α x ξ ζ r (n + 1)) := by
  have hp (i : ℕ) (hi : i < n + 1) : extendRowPrefix n (fun i => r i) i = r i := by
    simp [extendRowPrefix, Nat.le_of_lt_succ hi]
  unfold rowTransition
  rw [Kernel.comap_apply, rowAddress_congr _ hp, rowStart_congr α x ξ ζ _ hp]

/-- The successive density factors telescope along the selected lineage. -/
theorem birthWeight_rowStart_mul_rowSelectionDensity (hξ : IsDriver c ξ ζ μ) (α x q : ℝ)
    (r : ℕ → (Ulam → Ω) × ℕ) (n : ℕ) :
    birthWeight q (rowStart α x ξ ζ r n) * rowSelectionDensity hξ α q
      (rowAddress r n, rowStart α x ξ ζ r n) (r n) =
        birthWeight q (rowStart α x ξ ζ r (n + 1)) := by
  unfold rowSelectionDensity
  rw [birthWeight_mul_daughterSelectionDensity]
  rfl

/-- Integration on the initial row of the transcript. -/
theorem lintegral_taggedRowTrajectory_zero (hξ : IsDriver c ξ ζ μ) (α x : ℝ)
    {q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0)
    {F : ((Ulam → Ω) × ℕ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ r, F (r 0) ∂taggedRowTrajectory hξ α x hq hneg) =
      ∫⁻ p, F p ∂rowSelectionKernel hξ α q ([], x) := by
  let (n : ℕ) := isMarkovKernel_rowTransition hξ α x hq hneg n
  let κ := rowTransition hξ α x q
  let μ₀ := rowSelectionKernel hξ α q ([], x)
  have he : (taggedRowTrajectory hξ α x hq hneg).map (fun r => r 0) = μ₀ := by
    rw [taggedRowTrajectory, Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop)]
    rw [show (fun r : ℕ → (Ulam → Ω) × ℕ => r 0) =
      (fun p : Finset.Iic 0 → (Ulam → Ω) × ℕ => p ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘
        frestrictLe 0 from rfl, Kernel.map_comp_right _ (measurable_frestrictLe 0) (measurable_pi_apply _),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Kernel.id_map]
    rw [Measure.deterministic_comp_eq_map, Measure.map_map (by fun_prop) (by fun_prop)]
    · exact Measure.map_id
    · exact measurable_pi_apply (⟨0, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic (0 : ℕ))
  rw [← lintegral_map hF (measurable_pi_apply 0), he]

/-- Integration after revealing the next row of the transcript. -/
theorem lintegral_taggedRowTrajectory_succ (hξ : IsDriver c ξ ζ μ) (α x : ℝ)
    {q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) (n : ℕ)
    {F : ((Finset.Iic n → (Ulam → Ω) × ℕ) × ((Ulam → Ω) × ℕ)) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ r, F (frestrictLe n r, r (n + 1)) ∂taggedRowTrajectory hξ α x hq hneg) =
      ∫⁻ r, ∫⁻ p, F (frestrictLe n r, p)
        ∂rowSelectionKernel hξ α q (rowAddress r (n + 1), rowStart α x ξ ζ r (n + 1))
        ∂taggedRowTrajectory hξ α x hq hneg := by
  let (n : ℕ) := isMarkovKernel_rowTransition hξ α x hq hneg n
  let := (isMarkovKernel_rowSelectionKernel hξ α hq hneg).isProbabilityMeasure ([], x)
  rw [← lintegral_map hF ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1)))]
  unfold taggedRowTrajectory
  rw [← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
    Measure.lintegral_compProd hF, lintegral_map hF.lintegral_kernel_prod_right' (measurable_frestrictLe n)]
  exact lintegral_congr fun r => by rw [show (rowTransition hξ α x q n) (frestrictLe n r) = _ from
    rowTransition_apply_restrict hξ α x q n r]

end GrowthFragmentationMartingales.N20
