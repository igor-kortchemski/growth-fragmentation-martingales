/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.DriverStopping
public import GrowthFragmentationMartingales.Proofs.P52.ClockEsscherHorizon

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod

namespace GrowthFragmentationMartingales.P52

open N6 (BeforeCut driverPast)

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  {c : Characteristics} {ξ : Ω → Path} {ζ τ : Ω → ℝ≥0∞}

private noncomputable def grid (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / ((n : ℝ≥0) + 1)

private noncomputable def gridIndex (n : ℕ) (r : ℝ≥0∞) : ℕ :=
  ⌊(r.toNNReal : ℝ) * ((n : ℝ) + 1)⌋₊

/-- The first grid point strictly after the finite cut. At infinity this is evaluated
using the totalized value of `toNNReal`. -/
private noncomputable def roundCut (n : ℕ) (r : ℝ≥0∞) : ℝ≥0 :=
  grid n (gridIndex n r + 1)

private theorem measurable_roundCut (n : ℕ) : Measurable (roundCut n) :=
  (measurable_of_countable (fun k : ℕ => grid n (k + 1))).comp
    (Nat.measurable_floor.comp
      ((measurable_coe_nnreal_real.comp ENNReal.measurable_toNNReal).mul_const _))

private theorem toNNReal_le_roundCut (n : ℕ) (r : ℝ≥0∞) : r.toNNReal ≤ roundCut n r := by
  apply NNReal.coe_le_coe.mp
  change (r.toNNReal : ℝ) ≤ ((gridIndex n r + 1 : ℕ) : ℝ) / ((n : ℝ) + 1)
  exact (le_div_iff₀ (by positivity)).mpr (Nat.lt_succ_floor _).le

private theorem tendsto_roundCut (r : ℝ≥0∞) : Tendsto (fun n => roundCut n r) atTop (𝓝 r.toNNReal) := by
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

/-- A deterministic live-horizon change of measure gives domination at a
finite cut, by rounding from the right and applying Fatou's lemma. The domination
also applies with the inverse density when the horizon laws are reversed. -/
theorem lintegral_cut_density_le (hξ : IsDriver c ξ ζ μ)
    (hτ : Measurable τ) {A : Set Ω} (hAm : MeasurableSet A) (hA : BeforeCut ξ τ A)
    (w : ℝ)
    (hdet : ∀ a : ℝ≥0, ∀ B : Set (Iic a → ℝ), MeasurableSet B →
      (∫⁻ ω in driverPast ξ a ⁻¹' B ∩ {v | (a : ℝ≥0∞) < ζ v},
        ENNReal.ofReal (Real.exp (w * ξ ω a)) ∂μ) =
      ν (driverPast ξ a ⁻¹' B ∩ {v | (a : ℝ≥0∞) < ζ v})) :
    (∫⁻ ω in A ∩ {v | τ v < ζ v}, ENNReal.ofReal (Real.exp (w * ξ ω (τ ω).toNNReal)) ∂μ) ≤
      ν (A ∩ {v | τ v < ζ v}) := by
  let E := A ∩ {v | τ v < ζ v}
  let En (n : ℕ) := A ∩ {v | τ v ≠ ⊤ ∧ (roundCut n (τ v) : ℝ≥0∞) < ζ v}
  let F (n : ℕ) (ω : Ω) := ENNReal.ofReal (Real.exp (w * ξ ω (roundCut n (τ ω))))
  let f (ω : Ω) := ENNReal.ofReal (Real.exp (w * ξ ω (τ ω).toNNReal))
  have hEn (n : ℕ) : MeasurableSet (En n) :=
    hAm.inter (((measurableSet_singleton ⊤).preimage hτ).compl.inter
      (measurableSet_lt
        (measurable_coe_nnreal_ennreal.comp ((measurable_roundCut n).comp hτ))
        hξ.measurable_lifetime))
  have hE : MeasurableSet E := hAm.inter (measurableSet_lt hτ hξ.measurable_lifetime)
  have hsub (n : ℕ) : En n ⊆ E := by
    intro ω hw
    have hh := ENNReal.coe_le_coe.mpr (toNNReal_le_roundCut n (τ ω))
    rw [ENNReal.coe_toNNReal hw.2.1] at hh
    exact ⟨hw.1, hh.trans_lt hw.2.2⟩
  have hFn (n : ℕ) : Measurable (F n) :=
    ((DLoc.measurable_eval₂.comp ((N4.measurable_driverPath hξ).prodMk
      ((measurable_roundCut n).comp hτ))).const_mul w).exp.ennreal_ofReal
  have hgrid (n : ℕ) : (∫⁻ ω in En n, F n ω ∂μ) = ν (En n) := by
    let J (k : ℕ) := (A ∩ {v | τ v ≠ ⊤ ∧ gridIndex n (τ v) = k}) ∩
      {v | (grid n (k + 1) : ℝ≥0∞) < ζ v}
    have hJ (k : ℕ) : MeasurableSet (J k) := by
      obtain ⟨B, hB, he⟩ := gridSlice hA n k
      unfold J
      rw [he]
      exact ((measurable_driverPast hξ _) hB).inter
        (measurableSet_lt measurable_const hξ.measurable_lifetime)
    have hd : Pairwise (Function.onFun Disjoint J) := by
      intro k l hkl
      exact Set.disjoint_left.mpr fun _ hk hl => hkl (hk.1.2.2.symm.trans hl.1.2.2)
    have hEq : En n = ⋃ k, J k := by
      ext ω
      simp only [En, J, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨hw, hfin, hζ⟩
        exact ⟨gridIndex n (τ ω), ⟨hw, hfin, rfl⟩, hζ⟩
      · rintro ⟨k, ⟨hw, hfin, hk⟩, hζ⟩
        refine ⟨hw, hfin, ?_⟩
        change (grid n (gridIndex n (τ ω) + 1) : ℝ≥0∞) < ζ ω
        rwa [hk]
    rw [hEq, lintegral_iUnion hJ hd, measure_iUnion hd hJ]
    apply tsum_congr
    intro k
    obtain ⟨B, hB, he⟩ := gridSlice hA n k
    calc
      _ = ∫⁻ ω in J k, ENNReal.ofReal (Real.exp (w * ξ ω (grid n (k + 1)))) ∂μ := by
        apply setLIntegral_congr_fun (hJ k)
        intro ω hω
        have hidx : gridIndex n (τ ω) = k := hω.1.2.2
        change ENNReal.ofReal (Real.exp (w * ξ ω (grid n (gridIndex n (τ ω) + 1)))) = _
        rw [hidx]
      _ = _ := by
        dsimp only [J]
        rw [he]
        exact hdet _ _ hB
  have hlim (ω : Ω) : Tendsto (fun n => (En n).indicator (F n) ω) atTop (𝓝 (E.indicator f ω)) := by
    by_cases hw : ω ∈ E
    · have hfin : τ ω ≠ ⊤ := ne_top_of_lt hw.2
      have ht := ENNReal.continuous_coe.continuousAt.tendsto.comp (tendsto_roundCut (τ ω))
      rw [ENNReal.coe_toNNReal hfin] at ht
      have hright : Tendsto (fun n => ξ ω (roundCut n (τ ω))) atTop (𝓝 (ξ ω (τ ω).toNNReal)) := by
        apply (continuousWithinAt_Ioi_iff_Ici.mp ((hξ.cadlag ω).isRightContinuous _)).tendsto.comp
        exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_roundCut _,
          Eventually.of_forall fun n => toNNReal_le_roundCut n (τ ω)⟩
      rw [indicator_of_mem hw]
      have hF : Tendsto (fun n => F n ω) atTop (𝓝 (f ω)) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hright.const_mul w).rexp)
      apply hF.congr'
      filter_upwards [ht.eventually (gt_mem_nhds hw.2)] with n hn
      exact (indicator_of_mem (show ω ∈ En n from ⟨hw.1, hfin, hn⟩) _).symm
    · simp [indicator_of_notMem hw, fun n => indicator_of_notMem (fun hn => hw (hsub n hn)) (F n)]
  rw [← lintegral_indicator hE]
  calc
    _ = ∫⁻ ω, liminf (fun n => (En n).indicator (F n) ω) atTop ∂μ :=
      lintegral_congr fun ω => (hlim ω).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ ω, (En n).indicator (F n) ω ∂μ) atTop :=
      lintegral_liminf_le fun n => (hFn n).indicator (hEn n)
    _ ≤ _ := liminf_le_of_frequently_le' <| Eventually.frequently <| .of_forall fun n => by
      rw [lintegral_indicator (hEn n), hgrid n]
      exact measure_mono (hsub n)

end GrowthFragmentationMartingales.P52
