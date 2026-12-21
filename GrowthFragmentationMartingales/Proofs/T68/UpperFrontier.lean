/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.SmallPieces
public import GrowthFragmentationMartingales.Proofs.P64.Cycle

public section

open Function Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68

/-- Upper harmonic mass of the current exploration frontier. -/
@[expose] noncomputable def upperFrontierMass (q : ℕ → NNReal) (γ : ℝ)
    (A : EdgePeelingAlgorithm) (n : ℕ) (u : BMap) : ℝ :=
  ((A.explore u n).holes.map (fun d => fUp q γ (d.length / 2))).sum

theorem upperFrontierMass_eq_of_same {q : ℕ → NNReal} {γ : ℝ}
    {A : EdgePeelingAlgorithm} {n : ℕ} {u v : BMap}
    (h : (A.explore u n).Same (A.explore v n)) :
    upperFrontierMass q γ A n u = upperFrontierMass q γ A n v := by
  obtain ⟨f,hf⟩ := h
  simp [upperFrontierMass,hf.holes,List.map_map,Function.comp_def]

/-- Doob's inequality for the cycle martingale bounds the upper harmonic
mass of the entire frontier at every exploration time. -/
theorem measure_upperFrontier_sup_le {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (A : EdgePeelingAlgorithm) {ℓ : ℕ} (hℓ : 0 < ℓ)
    {b : ℝ} (hb : 0 < b) :
    boltzmannLaw q ℓ {u | ∃ n, b ≤ upperFrontierMass q γ A n u} ≤
      ENNReal.ofReal (fUp q γ ℓ / b) := by
  let μ := boltzmannLaw q ℓ
  let X := A.cycleMart q γ
  let : IsProbabilityMeasure μ := P64.isProbabilityMeasure_boltzmannLaw hq hℓ
  have hm := P64.martingale_cycleMart hq hℓ A
  have hn : 0 ≤ X := fun n u => P64.cycleMart_nonneg A hq n u
  have hI (n : ℕ) : ∫ u, X n u ∂μ = fUp q γ ℓ := calc
    _ = ∫ u, μ[X n | A.filtration 0] u ∂μ := (integral_condExp (A.filtration.le 0)).symm
    _ = ∫ u, X 0 u ∂μ := integral_congr_ae (hm.2 _ _ (Nat.zero_le n))
    _ = _ := by
      have H : X 0 =ᵐ[μ] fun _ => fUp q γ ℓ :=
        (P64.ae_finiteDart_perimeter_boltzmannLaw q ℓ).mono fun u hu =>
          P64.cycleMart_zero_of_perimeter A q γ hu.2
      rw [integral_congr_ae H]
      simp
  let B : ℝ≥0 := b.toNNReal
  have hB : (B : ℝ) = b := Real.coe_toNNReal _ hb.le
  let E (j : ℕ) := {u | ∃ n ≤ j, b ≤ X n u}
  have hE : Monotone E := fun _ _ h _ ⟨i,hi,hu⟩ => ⟨i,hi.trans h,hu⟩
  have he : {u | ∃ n, b ≤ X n u} = ⋃ j, E j := by
    ext u
    exact ⟨fun ⟨n,hn⟩ => mem_iUnion.mpr ⟨n,n,le_rfl,hn⟩,
      fun h => by obtain ⟨j,n,_,hn⟩ := mem_iUnion.mp h; exact ⟨n,hn⟩⟩
  have H : (B : ℝ≥0∞) * μ {u | ∃ n, b ≤ X n u} ≤ ENNReal.ofReal (fUp q γ ℓ) := by
    rw [he,hE.directed_le.measure_iUnion,ENNReal.mul_iSup]
    apply iSup_le
    intro j
    have hJ : E j = {u | (B : ℝ) ≤ (Finset.range (j+1)).sup'
        Finset.nonempty_range_add_one (fun i => X i u)} := by
      ext u
      simp [E,hB,Finset.le_sup'_iff]
    rw [hJ]
    refine (MeasureTheory.maximal_ineq hm.submartingale hn (ε := B) j).trans ?_
    apply ENNReal.ofReal_le_ofReal
    exact (setIntegral_le_integral (hm.integrable j) (ae_of_all _ (hn j))).trans_eq (hI j)
  have hc : (B : ℝ≥0∞) ≠ 0 := by
    rw [← ENNReal.ofReal_coe_nnreal,hB]
    exact (ENNReal.ofReal_pos.mpr hb).ne'
  have H' : μ {u | ∃ n, b ≤ X n u} ≤ ENNReal.ofReal (fUp q γ ℓ) / (B : ℝ≥0∞) :=
    (ENNReal.le_div_iff_mul_le (Or.inl hc) (Or.inl ENNReal.coe_ne_top)).mpr (by rwa [mul_comm])
  rw [← ENNReal.ofReal_coe_nnreal,hB,← ENNReal.ofReal_div_of_pos hb] at H'
  exact H'

end GrowthFragmentationMartingales.T68
