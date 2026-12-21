/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.ConvolutionEnvelope
public import GrowthFragmentationMartingales.Proofs.P63.PointedMass

public section

open Filter
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.InfBoltzmann

open P63

/-- Perimeter factor of the filling carrying the large size. -/
@[expose] noncomputable def perimeterFactor (γ : ℝ) (k : ℕ) : ℝ := hUp k * γ ^ (-(k : ℤ))

theorem perimeterFactor_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ) :
    0 ≤ perimeterFactor γ k := by
  have hh : 0 ≤ hUp k := by unfold hUp hDown; positivity
  exact mul_nonneg hh (zpow_nonneg hγ _)

theorem perimeterFactor_monotone {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1) :
    Monotone (perimeterFactor γ) := by
  have hh : Monotone hUp := by
    apply monotone_nat_of_le_succ
    intro n
    change hUp n ≤ ∑ j ∈ Finset.range (n + 1), hDown j
    rw [Finset.sum_range_succ, ← hUp]
    have hn : 0 ≤ hDown n := by unfold hDown; positivity
    linarith
  intro i j hij
  unfold perimeterFactor
  simp only [zpow_neg, zpow_natCast, ← inv_pow]
  exact mul_le_mul (hh hij) (pow_le_pow_right₀ ((one_le_inv₀ hγ).mpr hγ') hij)
    (by positivity) (by unfold hUp hDown; positivity)

private theorem full_le_perimeterFactor {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {k : ℕ} (hk : 0 < k) :
    (partWfull q k).toReal ≤ perimeterFactor γ k := by
  have h := ENNReal.toReal_mono (partWpt_ne_top hq hk) (partWfull_le_partWpt q hk)
  rw [P61.pointedTotal hq hk, ENNReal.toReal_ofReal (by
    have := hq.2.2.1
    unfold hDown
    positivity)] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (zpow_nonneg hq.2.2.1.le _))
  rw [P61.hUp_eq_two_mul_hDown]
  have hkn : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : 0 ≤ hDown k := by unfold hDown; positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr hkn) hd]

/-- For a fixed number of holes and bounded internal vertices, a single
varying perimeter contributes only one perimeter factor to the
convolution bound. -/
theorem convolution_le_one_perimeter_factor {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ K : ℕ} (hℓ : 0 < ℓ) (hK : 0 < K) (B M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ b ≤ B, ∀ (L : Fin K → ℕ) (i : Fin K),
      (∀ j, 0 < L j) → (∀ j ≠ i, L j ≤ M) →
      ((∑' x : {x : Fin K → ℕ // b + ∑ j, x j = N},
        ∏ j, partW q (L j) (x.val j)) / partW q ℓ N).toReal ≤ C * perimeterFactor γ (L i) := by
  classical
  have hγ := hq.2.2.1
  have hγ' : γ ≤ 1 := by have := P61.four_gamma_lt_one hq; linarith
  choose D hD he using (fun b : Fin (B + 1) => normalized_convolution_uniform_envelope hq hℓ hK b.val)
  let C₀ := ∑ b : Fin (B + 1), D b
  let W := perimeterFactor γ M
  refine ⟨C₀ * K * W ^ (K - 1), by
    dsimp [C₀, W]
    exact mul_nonneg (mul_nonneg (Finset.sum_nonneg fun b _ => hD b) (Nat.cast_nonneg _))
      (pow_nonneg (perimeterFactor_nonneg hγ.le _) _), ?_⟩
  filter_upwards [eventually_all.mpr he] with N hN b hb L i hL hrest
  let b₀ : Fin (B + 1) := ⟨b, by omega⟩
  have heach (j : Fin K) : (hUp (L j) * γ ^ (-(L j : ℤ))) *
        (∏ k, if k = j then 1 else partWfull q (L k)).toReal ≤
      ∏ k, perimeterFactor γ (L k) := by
    rw [ENNReal.toReal_prod]
    have hp : (∏ k, (if k = j then 1 else partWfull q (L k) : ℝ≥0∞).toReal) ≤
        ∏ k, if k = j then 1 else perimeterFactor γ (L k) := by
      apply Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg)
      intro k _
      split_ifs
      · simp
      · exact full_le_perimeterFactor hq (hL k)
    calc
      _ ≤ perimeterFactor γ (L j) * (∏ k, if k = j then 1 else perimeterFactor γ (L k)) :=
        mul_le_mul_of_nonneg_left hp (perimeterFactor_nonneg hγ.le _)
      _ = _ := by
        have hprod :
            (∏ k, if k = j then 1 else perimeterFactor γ (L k)) =
              ∏ k ∈ Finset.univ.erase j, perimeterFactor γ (L k) := by
          have he : Finset.univ.erase j = Finset.univ.filter (fun k : Fin K => k ≠ j) := by
            ext k
            simp
          rw [he, Finset.prod_filter]
          apply Finset.prod_congr rfl
          intro k _
          by_cases h : k = j <;> simp [h]
        rw [hprod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have hp : (∏ k, perimeterFactor γ (L k)) ≤ perimeterFactor γ (L i) * W ^ (K - 1) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    apply mul_le_mul_of_nonneg_left _ (perimeterFactor_nonneg hγ.le _)
    calc
      _ ≤ ∏ _k ∈ Finset.univ.erase i, W := by
        apply Finset.prod_le_prod₀ (fun _ _ => perimeterFactor_nonneg hγ.le _)
        intro k hk
        exact perimeterFactor_monotone hγ hγ' (hrest k (Finset.mem_erase.mp hk).1)
      _ = _ := by simp
  have ht := (hN b₀ L hL).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ => (heach j).trans hp) (hD b₀))
  have hs : D b₀ ≤ C₀ := Finset.single_le_sum (fun b _ => hD b) (Finset.mem_univ b₀)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    ht.trans ((mul_le_mul_of_nonneg_right hs (by
      have := perimeterFactor_nonneg hγ.le (L i)
      have := perimeterFactor_nonneg hγ.le M
      positivity : 0 ≤ (∑ _j : Fin K, perimeterFactor γ (L i) * W ^ (K - 1)))).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring))

end GrowthFragmentationMartingales.InfBoltzmann
