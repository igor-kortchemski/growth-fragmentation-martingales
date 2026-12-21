/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.DriverLLN.IntegerLLN
public import Mathlib.Probability.IdentDistribIndep
public import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# Shifted path laws of a driver
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.DriverLLN

variable (c : Characteristics) {Ω : Type*} [MeasurableSpace Ω]
  (η : Ω → Path) (ζ : Ω → ℝ≥0∞) (μ : Measure Ω)

/-- The whole centered path after any fixed time has the law of the original path. -/
theorem identDistrib_shifted_path (h : IsDriver c η ζ μ) (hkill : c.killing = 0)
    {r : ℝ} (hr : 0 < r) (hfin : ∀ q ∈ Ioo (0 : ℝ) r, c.Psi q ≠ ⊤) (s : ℝ≥0) :
    IdentDistrib (fun ω => (fun t => η ω t)) (fun ω => (fun t => η ω (s + t) - η ω s)) μ μ := by
  let _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  let X : ℝ≥0 → Ω → ℝ := fun t ω => η ω t
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => η ω (s + t) - η ω s
  have hXm : AEMeasurable (fun ω => (X · ω)) μ := (Measurable.of_eval h.measurable).aemeasurable
  have hYm : AEMeasurable (fun ω => (Y · ω)) μ :=
    (Measurable.of_eval fun t => (h.measurable (s + t)).sub (h.measurable s)).aemeasurable
  apply (identDistrib_iff_forall_finset_identDistrib hXm hYm).mpr
  intro I
  let J : Finset ℝ≥0 := insert 0 I
  have hJ0 : 0 ∈ J := Finset.mem_insert_self _ _
  have hJcard : 0 < J.card := Finset.card_pos.mpr ⟨0, hJ0⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hJcard.ne'
  let e := J.orderIsoOfFin hk
  let v : Fin (k + 1) → ℝ≥0 := fun i => (e i : ℝ≥0)
  have hv : Monotone v := e.strictMono.monotone
  have hv0 : v 0 = 0 := by
    apply le_antisymm _ bot_le
    obtain ⟨i, hi⟩ := e.surjective (⟨0, hJ0⟩ : J)
    calc
      v 0 ≤ v i := hv (Fin.zero_le i)
      _ = 0 := congrArg Subtype.val hi
  let incX (i : Fin k) (ω : Ω) := η ω (v i.succ) - η ω (v i.castSucc)
  let incY (i : Fin k) (ω : Ω) :=
    (η ω (s + v i.succ) - η ω s) - (η ω (s + v i.castSucc) - η ω s)
  have hvi (i : Fin k) : v i.castSucc ≤ v i.succ := hv (Fin.castSucc_le_succ i)
  have hdi (i : Fin k) : IdentDistrib (incX i) (incY i) μ μ := by
    have hiX := identDistrib_increment c η ζ μ h hkill hr hfin (hvi i)
    have hiY := identDistrib_increment c η ζ μ h hkill hr hfin
      (s := s + v i.castSucc) (t := s + v i.succ) (add_le_add_right (hvi i) s)
    have hiY' : IdentDistrib (incY i) (fun ω => η ω (v i.succ - v i.castSucc)) μ μ := by
      convert hiY using 1
      · funext ω
        dsimp [incY]
        ring
      · funext ω
        congr 1
        rw [add_tsub_add_eq_tsub_left]
    exact hiX.trans hiY'.symm
  have hiX : iIndepFun (fun i ω => incX i ω) μ := h.indep k v hv
  have hiY : iIndepFun (fun i ω => incY i ω) μ := by
    have hv' : Monotone (fun i => s + v i) := fun _ _ hij => add_le_add_right (hv hij) s
    have hh := h.indep k (fun i => s + v i) hv'
    apply hh.congr
    intro i
    exact ae_of_all _ fun ω => by simp only [incY]; ring
  have hpi : IdentDistrib (fun ω => (incX · ω)) (fun ω => (incY · ω)) μ μ :=
    IdentDistrib.pi hdi hiX hiY
  let idx (q : I) : ℕ := (e.symm ⟨q.1, Finset.mem_insert_of_mem q.2⟩).val
  have hidxle (q : I) : idx q ≤ k := Nat.le_of_lt_succ (e.symm _).isLt
  let recon (x : Fin k → ℝ) (q : I) : ℝ :=
    ∑ j ∈ Finset.range (idx q), if hj : j < k then x ⟨j, hj⟩ else 0
  have hrec : Measurable recon := by
    apply Measurable.of_eval
    intro q
    apply Finset.measurable_fun_sum
    intro j hj
    split_ifs <;> first | exact measurable_pi_apply _ | exact measurable_const
  have hsorted (q : I) : v (e.symm ⟨q.1, Finset.mem_insert_of_mem q.2⟩) = q.1 := by
    exact congrArg Subtype.val (e.apply_symm_apply _)
  have hsumX (ω : Ω) : recon (fun i => incX i ω) = fun q => η ω q.1 := by
    funext q
    let g (j : ℕ) := η ω (v ⟨min j k, by omega⟩)
    let g0 : ℝ := 0
    have hg (j : ℕ) (hj : j ≤ k) : g j = η ω (v ⟨j, by omega⟩) := by
      simp only [g, min_eq_left hj]
    have heq : recon (fun i => incX i ω) q =
        ∑ j ∈ Finset.range (idx q), (g (j + 1) - g j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjlt : j < idx q := Finset.mem_range.mp hj
      have hjk : j < k := hjlt.trans_le (hidxle q)
      change (if h : j < k then incX ⟨j, h⟩ ω else 0) = g (j + 1) - g j
      rw [dite_eq_left hjk]
      simp only [incX, Fin.castSucc_mk, Fin.succ_mk]
      rw [hg (j + 1) hjk, hg j hjk.le]
    rw [heq, Finset.sum_range_sub]
    have hgidx : g (idx q) = η ω q.1 := by
      rw [hg (idx q) (hidxle q), hsorted q]
    have hgzero : g 0 = g0 := by simp [g, g0, hv0, h.zero]
    change g (idx q) - g 0 = η ω q.1
    rw [hgidx, hgzero]
    simp [g0]
  have hsumY (ω : Ω) : recon (fun i => incY i ω) = fun q => η ω (s + q.1) - η ω s := by
    funext q
    let g (j : ℕ) := η ω (s + v ⟨min j k, by omega⟩) - η ω s
    have hg (j : ℕ) (hj : j ≤ k) : g j = η ω (s + v ⟨j, by omega⟩) - η ω s := by
      simp only [g, min_eq_left hj]
    have heq : recon (fun i => incY i ω) q =
        ∑ j ∈ Finset.range (idx q), (g (j + 1) - g j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjlt : j < idx q := Finset.mem_range.mp hj
      have hjk : j < k := hjlt.trans_le (hidxle q)
      change (if h : j < k then incY ⟨j, h⟩ ω else 0) = g (j + 1) - g j
      rw [dite_eq_left hjk]
      simp only [incY, Fin.castSucc_mk, Fin.succ_mk]
      rw [hg (j + 1) hjk, hg j hjk.le]
    rw [heq, Finset.sum_range_sub]
    have hgidx : g (idx q) = η ω (s + q.1) - η ω s := by
      rw [hg (idx q) (hidxle q), hsorted q]
    have hgzero : g 0 = 0 := by simp [g, hv0]
    change g (idx q) - g 0 = η ω (s + q.1) - η ω s
    rw [hgidx, hgzero, sub_zero]
  convert hpi.comp hrec using 1
  · funext ω
    simpa only [X, Function.comp_def, Finset.restrict_def] using (hsumX ω).symm
  · funext ω
    simpa only [Y, Function.comp_def, Finset.restrict_def] using (hsumY ω).symm

end GrowthFragmentationMartingales.DriverLLN
