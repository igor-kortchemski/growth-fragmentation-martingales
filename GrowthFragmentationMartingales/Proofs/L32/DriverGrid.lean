/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.DriverSplit
public import Mathlib.MeasureTheory.Function.Floor

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open PlanarMapsGrowthFragmentations.TailAtomless (futurePath)

namespace GrowthFragmentationMartingales.N6

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Path} {ζ τ : Ω → ℝ≥0∞}

/-- Evaluation of the path through the indicated driver time. -/
@[expose] def driverPast (ξ : Ω → Path) (a : ℝ≥0) (w : Ω) (s : Iic a) : ℝ := ξ w s

/-- A stopped event, expressed by its slices strictly before deterministic times. -/
@[expose] def BeforeCut (ξ : Ω → Path) (τ : Ω → ℝ≥0∞) (A : Set Ω) : Prop :=
  ∀ a : ℝ≥0, ∃ B : Set (Iic a → ℝ), MeasurableSet B ∧
    A ∩ {w | τ w < (a : ℝ≥0∞)} = driverPast ξ a ⁻¹' B

private noncomputable def grid (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / ((n : ℝ≥0) + 1)

private noncomputable def gridIndex (n : ℕ) (r : ℝ≥0∞) : ℕ :=
  ⌊(r.toNNReal : ℝ) * ((n : ℝ) + 1)⌋₊

/-- The first grid point strictly after the finite cut. At infinity this is evaluated
using the totalized value of `toNNReal`. -/
noncomputable def roundCut (n : ℕ) (r : ℝ≥0∞) : ℝ≥0 :=
  grid n (gridIndex n r + 1)

theorem measurable_roundCut (n : ℕ) : Measurable (roundCut n) :=
  (measurable_of_countable (fun k : ℕ => grid n (k + 1))).comp
    (Nat.measurable_floor.comp
      ((measurable_coe_nnreal_real.comp ENNReal.measurable_toNNReal).mul_const _))

theorem toNNReal_le_roundCut (n : ℕ) (r : ℝ≥0∞) : r.toNNReal ≤ roundCut n r := by
  apply NNReal.coe_le_coe.mp
  change (r.toNNReal : ℝ) ≤ ((gridIndex n r + 1 : ℕ) : ℝ) / ((n : ℝ) + 1)
  exact (le_div_iff₀ (by positivity)).mpr (Nat.lt_succ_floor _).le

theorem tendsto_roundCut (r : ℝ≥0∞) : Tendsto (fun n => roundCut n r) atTop (𝓝 r.toNNReal) := by
  apply NNReal.tendsto_coe.mp
  have hh : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
      tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add hh) (fun n => NNReal.coe_le_coe.mpr (toNNReal_le_roundCut n r)) ?_
  intro n
  change ((gridIndex n r + 1 : ℕ) : ℝ) / ((n : ℝ) + 1) ≤ (r.toNNReal : ℝ) + ((n : ℝ) + 1)⁻¹
  rw [div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1), add_mul, inv_mul_cancel₀ (by positivity),
    Nat.cast_add, Nat.cast_one, add_le_add_iff_right]
  exact Nat.floor_le (by positivity)

private theorem before_grid {n k : ℕ} {r : ℝ≥0∞} :
    r < (grid n k : ℝ≥0∞) ↔ r ≠ ⊤ ∧ gridIndex n r < k := by
  by_cases hr : r = ⊤
  · simp [hr]
  rw [and_iff_right_of_imp (fun _ => hr), ← ENNReal.coe_toNNReal hr, ENNReal.coe_lt_coe]
  change ((r.toNNReal : ℝ) < (k : ℝ) / ((n : ℝ) + 1)) ↔
    ⌊(r.toNNReal : ℝ) * ((n : ℝ) + 1)⌋₊ < k
  rw [lt_div_iff₀ (by positivity), Nat.floor_lt (by positivity)]

private theorem measurable_driverPast (hξ : IsDriver c ξ ζ μ) (a : ℝ≥0) :
    Measurable (driverPast ξ a) := measurable_pi_iff.mpr fun s => hξ.measurable s

omit [MeasurableSpace Ω] in
private theorem gridSlice {A : Set Ω} (hA : BeforeCut ξ τ A) (n k : ℕ) :
    ∃ B : Set (Iic (grid n (k + 1)) → ℝ), MeasurableSet B ∧
      A ∩ {w | τ w ≠ ⊤ ∧ gridIndex n (τ w) = k} =
        driverPast ξ (grid n (k + 1)) ⁻¹' B := by
  obtain ⟨B, hB, hB_eq⟩ := hA (grid n (k + 1))
  obtain ⟨C, hC, hC_eq⟩ := hA (grid n k)
  have hle : grid n k ≤ grid n (k + 1) := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity)
  let p (f : Iic (grid n (k + 1)) → ℝ) (s : Iic (grid n k)) := f ⟨s, s.2.trans hle⟩
  have hp : Measurable p := measurable_pi_iff.mpr fun s => measurable_pi_apply (⟨s, s.2.trans hle⟩ : Iic (grid n (k + 1)))
  refine ⟨B \ p ⁻¹' C, hB.diff (hp hC), ?_⟩
  rw [preimage_sdiff, ← hB_eq]
  change _ = _ \ driverPast ξ (grid n k) ⁻¹' C
  rw [← hC_eq]
  ext w
  simp only [Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq, before_grid]
  constructor
  · rintro ⟨hw, ht, hk⟩
    exact ⟨⟨hw, ht, by omega⟩, fun h => by omega⟩
  · rintro ⟨⟨hw, ht, hlt⟩, hn⟩
    have hge := Nat.le_of_not_gt (fun hl => hn ⟨hw, ht, hl⟩)
    exact ⟨hw, ht, by omega⟩

/-- The restart law at a rounded cut on the part of the stopped event surviving
up to that grid point. -/
theorem map_driverRestart_roundCut (hξ : IsDriver c ξ ζ μ)
    {A : Set Ω} (hA : BeforeCut ξ τ A) (n : ℕ) :
    let E := A ∩ {w | τ w ≠ ⊤ ∧ (roundCut n (τ w) : ℝ≥0∞) < ζ w}
    (μ.restrict E).map
        (fun w => (futurePath (ξ w) (roundCut n (τ w)), ζ w - (roundCut n (τ w) : ℝ≥0∞))) =
      μ E • μ.map (fun w => (ξ w, ζ w)) := by
  let E := A ∩ {w | τ w ≠ ⊤ ∧ (roundCut n (τ w) : ℝ≥0∞) < ζ w}
  let H (w : Ω) := (futurePath (ξ w) (roundCut n (τ w)), ζ w - (roundCut n (τ w) : ℝ≥0∞))
  let J (k : ℕ) := (A ∩ {w | τ w ≠ ⊤ ∧ gridIndex n (τ w) = k}) ∩
    {w | (grid n (k + 1) : ℝ≥0∞) < ζ w}
  let Hk (k : ℕ) (w : Ω) :=
    (futurePath (ξ w) (grid n (k + 1)), ζ w - (grid n (k + 1) : ℝ≥0∞))
  let L := μ.map (fun w => (ξ w, ζ w))
  change (μ.restrict E).map H = μ E • L
  have hEq : E = ⋃ k, J k := by
    ext w
    simp only [E, J, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hw, hτ, hζ⟩
      exact ⟨gridIndex n (τ w), ⟨hw, hτ, rfl⟩, hζ⟩
    · rintro ⟨k, ⟨hw, hτ, hk⟩, hζ⟩
      exact ⟨hw, hτ, by simpa only [roundCut, hk] using hζ⟩
  have hJ (k : ℕ) : MeasurableSet (J k) := by
    obtain ⟨B, hB, he⟩ := gridSlice hA n k
    unfold J
    rw [he]
    exact ((measurable_driverPast hξ _) hB).inter
      (measurableSet_lt measurable_const hξ.measurable_lifetime)
  have hd : Pairwise (Function.onFun Disjoint J) := by
    intro k l hkl
    exact Set.disjoint_left.mpr fun _ hk hl => hkl (hk.1.2.2.symm.trans hl.1.2.2)
  have hpiece (k : ℕ) : (μ.restrict (J k)).map (Hk k) = μ (J k) • L := by
    obtain ⟨B, hB, he⟩ := gridSlice hA n k
    dsimp only [J]
    rw [he]
    exact map_driverRestart_restrict hξ _ hB
  have hhk (k : ℕ) : Measurable (Hk k) :=
    (measurable_pi_iff.mpr fun s => (hξ.measurable _).sub (hξ.measurable _)).prodMk
      (hξ.measurable_lifetime.sub measurable_const)
  have hAE (k : ℕ) : H =ᵐ[μ.restrict (J k)] Hk k := by
    filter_upwards [ae_restrict_mem (hJ k)] with w hw
    simp only [H, Hk, roundCut, hw.1.2.2]
  rw [hEq, Measure.restrict_iUnion hd hJ, Measure.map_sum]
  · simp_rw [fun k => Measure.map_congr (hAE k), hpiece]
    rw [measure_iUnion hd hJ]
    ext U hU
    simp only [Measure.sum_apply _ hU, Measure.smul_apply, smul_eq_mul, ENNReal.tsum_mul_right]
  · exact aemeasurable_sum_measure_iff.mpr fun k => (hhk k).aemeasurable.congr (hAE k).symm

end GrowthFragmentationMartingales.N6
