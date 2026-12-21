/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T33.EsscherIncrements
public import Mathlib.MeasureTheory.Constructions.Projective

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N13

open N2Shift

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} {c : Characteristics}
  {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} {η : Ω' → Path} {ζ' : Ω' → ℝ≥0∞}

private theorem sum_prefix_increments {k : ℕ} (a : Fin (k + 1) → ℝ≥0)
    (y : Path) (ha : y (a 0) = 0) (j : Fin (k + 1)) :
    (∑ i : Fin j.val,
      (y (a ⟨i.val + 1, by omega⟩) - y (a ⟨i.val, by omega⟩))) = y (a j) := by
  let g (i : ℕ) := y (a ⟨min i k, by omega⟩)
  have he : (∑ i : Fin j.val,
      (y (a ⟨i.val + 1, by omega⟩) - y (a ⟨i.val, by omega⟩))) =
      ∑ i : Fin j.val, (g (i.val + 1) - g i.val) := by
    apply Finset.sum_congr rfl
    intro i _
    have hi : i.val + 1 ≤ k := by omega
    simp only [g, min_eq_left hi, min_eq_left (show i.val ≤ k by omega)]
  rw [he, Fin.sum_univ_eq_sum_range (fun i => g (i + 1) - g i), Finset.sum_range_sub]
  have hj : j.val ≤ k := by omega
  simp [g, min_eq_left hj, ha]

/-- At a prescribed Lévy time, the exponential density of the mother endpoint transforms the
law of the entire history up to that time into the Esscher law. -/
theorem map_horizon_esscher {w r : ℝ} (hw : 0 < w) (hfin : c.kappa w ≠ ⊤)
    (hr : 0 < r) (hstrip : ∀ q ∈ Icc 0 r, c.Psi (q + w) ≠ ⊤)
    (hξ : IsDriver c ξ ζ μ) {hexp}
    (hη : IsDriver (esscherCharacteristics c w hw hfin hexp) η ζ' ν) (T : ℝ≥0) :
    (μ.withDensity (fun v =>
      esscherDensity w ((c.Psi w).toReal + c.killing) T (ξ v T))).map
      (fun v (s : Iic T) => ξ v s.1) =
    ν.map (fun v (s : Iic T) => η v s.1) := by
  classical
  let P := μ.withDensity fun v => esscherDensity w ((c.Psi w).toReal + c.killing) T (ξ v T)
  let X (v : Ω) (s : Iic T) := ξ v s.1
  let Y (v : Ω') (s : Iic T) := η v s.1
  have hX : Measurable X := Measurable.of_eval fun s => hξ.measurable s.1
  have hY : Measurable Y := Measurable.of_eval fun s => hη.measurable s.1
  let F (A : Finset (Iic T)) := ν.map (fun v (s : A) => Y v s.1)
  have hfinite (A : Finset (Iic T)) :
      P.map (fun v (s : A) => X v s.1) = F A := by
    let lo : Iic T := ⟨0, (zero_le : (0 : ℝ≥0) ≤ T)⟩
    let hi : Iic T := ⟨T, le_rfl⟩
    let B := insert lo (insert hi A)
    let k := B.card - 1
    have hpos : 0 < B.card := Finset.card_pos.mpr ⟨lo, Finset.mem_insert_self _ _⟩
    have hcard : B.card = k + 1 := by dsimp [k]; omega
    let e : Fin (k + 1) ≃o B := B.orderIsoOfFin hcard
    let a (i : Fin (k + 1)) := (e i).val.val
    have ha : Monotone a := fun _ _ h => e.monotone h
    let il := e.symm ⟨lo, Finset.mem_insert_self _ _⟩
    let iu := e.symm ⟨hi, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    have hal : a il = 0 := congrArg (fun z : B => z.val.val) (e.apply_symm_apply _)
    have hau : a iu = T := congrArg (fun z : B => z.val.val) (e.apply_symm_apply _)
    have ha0 : a 0 = 0 := le_antisymm ((ha (Fin.zero_le il)).trans_eq hal) zero_le
    have haT : a (Fin.last k) = T :=
      le_antisymm (e (Fin.last k)).val.2 (hau.symm.trans_le (ha (Fin.le_last iu)))
    let idx (s : A) : Fin (k + 1) :=
      e.symm ⟨s.val, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem s.2)⟩
    have hidx (s : A) : a (idx s) = s.val.val :=
      congrArg (fun z : B => z.val.val) (e.apply_symm_apply _)
    let R (b : Fin k → ℝ) (s : A) : ℝ :=
      ∑ j : Fin (idx s).val, b ⟨j.val, by have := (idx s).isLt; omega⟩
    have hR : Measurable R := Measurable.of_eval fun _ => by dsimp [R]; fun_prop
    let DX (v : Ω) (i : Fin k) := ξ v (a i.succ) - ξ v (a i.castSucc)
    let DY (v : Ω') (i : Fin k) := η v (a i.succ) - η v (a i.castSucc)
    have hDX : Measurable DX := Measurable.of_eval fun i => (hξ.measurable _).sub (hξ.measurable _)
    have hDY : Measurable DY := Measurable.of_eval fun i => (hη.measurable _).sub (hη.measurable _)
    have hReconstruct (y : Path) (hzero : y 0 = 0) (s : A) :
        R (fun i => y (a i.succ) - y (a i.castSucc)) s = y s.val.val := by
      rw [← hidx s]
      exact sum_prefix_increments a y (by rw [ha0, hzero]) (idx s)
    have hRX : R ∘ DX = (fun v (s : A) => X v s.1) :=
      funext fun v => funext (hReconstruct (ξ v) (hξ.zero v))
    have hRY : R ∘ DY = (fun v (s : A) => Y v s.1) :=
      funext fun v => funext (hReconstruct (η v) (hη.zero v))
    have hpart : P.map DX = ν.map DY := by
      simpa only [haT] using map_partition_esscher hw hfin hr hstrip hξ hη a ha ha0
    change P.map (fun v (s : A) => X v s.1) = ν.map (fun v (s : A) => Y v s.1)
    rw [← hRX, ← hRY, ← Measure.map_map hR hDX, ← Measure.map_map hR hDY, hpart]
  let := hη.isProbabilityMeasure
  have (A : Finset (Iic T)) : IsProbabilityMeasure (F A) := by
    have hm : Measurable (fun v (s : A) => Y v s.1) := Measurable.of_eval fun s => hη.measurable s.1.1
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hη.isProbabilityMeasure
  have hP : IsProjectiveLimit (P.map X) F := by
    intro A
    rw [Measure.map_map (Measurable.of_eval fun _ => by fun_prop) hX]
    exact hfinite A
  have hν : IsProjectiveLimit (ν.map Y) F := by
    intro A
    rw [Measure.map_map (Measurable.of_eval fun _ => by fun_prop) hY]
    rfl
  exact hP.unique hν

/-- Integration of a nonnegative test of the history through a deterministic horizon. -/
theorem lintegral_horizon_esscher {w r : ℝ} (hw : 0 < w) (hfin : c.kappa w ≠ ⊤)
    (hr : 0 < r) (hstrip : ∀ q ∈ Icc 0 r, c.Psi (q + w) ≠ ⊤)
    (hξ : IsDriver c ξ ζ μ) {hexp}
    (hη : IsDriver (esscherCharacteristics c w hw hfin hexp) η ζ' ν)
    (T : ℝ≥0) {G : (Iic T → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ v, ENNReal.ofReal (Real.exp (w * ξ v T)) * G (fun s => ξ v s.1) ∂μ) =
      ENNReal.ofReal (Real.exp (T * ((c.Psi w).toReal + c.killing))) *
        (∫⁻ v, G (fun s => η v s.1) ∂ν) := by
  let p := (c.Psi w).toReal + c.killing
  let W (v : Ω) := esscherDensity w p T (ξ v T)
  have hW : Measurable W := (measurable_esscherDensity _ _ _).comp (hξ.measurable T)
  have hX : Measurable (fun v (s : Iic T) => ξ v s.1) :=
    Measurable.of_eval fun s => hξ.measurable s.1
  have hY : Measurable (fun v (s : Iic T) => η v s.1) :=
    Measurable.of_eval fun s => hη.measurable s.1
  have he (v : Ω) :
      ENNReal.ofReal (Real.exp (w * ξ v T)) =
        ENNReal.ofReal (Real.exp (T * p)) * W v := by
    unfold W esscherDensity
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  simp_rw [he, mul_assoc]
  have hGX : Measurable (fun v => G (fun s : Iic T => ξ v s.1)) := hG.comp hX
  have hprod : Measurable (fun v => W v * G (fun s : Iic T => ξ v s.1)) := hW.mul hGX
  rw [lintegral_const_mul _ hprod]
  congr 1
  change (∫⁻ v, (W * (fun v => G (fun s : Iic T => ξ v s.1))) v ∂μ) = _
  rw [← lintegral_withDensity_eq_lintegral_mul _ hW hGX,
    ← lintegral_map hG hX, map_horizon_esscher hw hfin hr hstrip hξ hη T,
    lintegral_map hG hY]


end GrowthFragmentationMartingales.N13
