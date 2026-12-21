/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.PositiveTail
public import Mathlib.Analysis.Complex.ExponentialBounds

public section

open Filter MeasureTheory Set SelfSimilarMarkovChains
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P66

/-- A square-root upper bound on the positive-step weight ratio suffices for (A3). -/
theorem a3_of_upward_atom_bound {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ}
    (ha : ∀ n : ℕ+, a n ≤ (n : ℝ) ^ θ) {C : ℝ} (hC : 0 ≤ C)
    (hp : ∀ n k : ℕ+, 2 * (n : ℕ) < (k : ℕ) →
      p n k ≤ ENNReal.ofReal (C * ((k : ℝ) / n) ^ (1 / 2 : ℝ) *
        stepLaw q γ (((k : ℕ) - (n : ℕ) : ℕ) : ℤ))) :
    A3 p a := by
  let β := (θ - 1 / 2) / 2
  let d := β + 1 / 2
  have hβ : 0 < β := by have := hq.2.2.2.1; dsimp [β]; linarith
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hdθ : d < θ := by have := hq.2.2.2.1; dsimp [d, β]; linarith
  obtain ⟨B, _, htail⟩ := stepLaw_pos_weighted_tail (β := d) hq hdθ
  refine ⟨β, hβ, ?_⟩
  apply lt_of_le_of_lt (b := ENNReal.ofReal (C * 2 ^ d * B)) _ ENNReal.ofReal_lt_top
  refine limsup_le_of_le isCobounded_le_of_bot ?_
  apply Eventually.of_forall
  intro n
  let N := (n : ℕ)
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hnonneg (k : ℕ) := stepLaw_nat_nonneg q hq.2.2.1 k
  let f (k : ℕ+) := (Ici (1 : ℝ)).indicator (fun x => ENNReal.ofReal (Real.exp (β * x)))
    (Real.log k - Real.log n) * p n k
  have hbig {k : ℕ+} (hk : Real.log k - Real.log n ∈ Ici (1 : ℝ)) :
      2 * N < (k : ℕ) := by
    have hk' : 0 < (k : ℝ) := by exact_mod_cast k.pos
    have hlog : 1 ≤ Real.log ((k : ℝ) / n) := by
      rwa [Real.log_div hk'.ne' hn.ne']
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (div_pos hk' hn)] at hexp
    have h := (lt_of_lt_of_le Real.exp_one_gt_two hexp)
    exact_mod_cast (lt_div_iff₀ hn).mp h
  let embed (j : ℕ) : ℕ+ := ⟨j + (N + 1) + N, by omega⟩
  have hembed : Function.Injective embed := by
    intro i j hij
    have h := congrArg PNat.val hij
    dsimp [embed] at h
    omega
  let g (j : ℕ) := ((j + (N + 1) : ℕ) : ℝ) ^ d * stepLaw q γ (j + (N + 1) : ℕ)
  let D := C * 2 ^ d * (n : ℝ) ^ (-d)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hzero (k : ℕ+) (hk : k ∉ Set.range embed) : f k ≤ 0 := by
    have hk' : Real.log k - Real.log n ∉ Ici (1 : ℝ) := by
      intro hk'
      have h := hbig hk'
      apply hk
      refine ⟨(k : ℕ) - (N + 1) - N, PNat.eq ?_⟩
      change (k : ℕ) - (N + 1) - N + (N + 1) + N = (k : ℕ)
      omega
    simp [f, indicator_of_notMem hk']
  have hatom (j : ℕ) : f (embed j) ≤ ENNReal.ofReal (D * g j) := by
    let k := embed j
    let l := j + (N + 1)
    have hl : 0 < (l : ℝ) := by dsimp [l]; positivity
    have hk : 0 < (k : ℝ) := by exact_mod_cast k.pos
    have hk₂ : 2 * (n : ℕ) < (k : ℕ) := by dsimp [k, embed]; omega
    have hstep : (k : ℕ) - (n : ℕ) = l := by dsimp [k, embed, l, N]; omega
    have hsmall : (k : ℝ) ≤ 2 * (l : ℝ) := by
      exact_mod_cast (show (k : ℕ) ≤ 2 * l by dsimp [k, embed, l]; omega)
    have ht : 0 < (k : ℝ) / n := div_pos hk hn
    have hexp : Real.exp (β * (Real.log k - Real.log n)) = ((k : ℝ) / n) ^ β := by
      rw [← Real.log_div hk.ne' hn.ne', Real.rpow_def_of_pos ht, mul_comm]
    have hI : (Ici (1 : ℝ)).indicator (fun x => ENNReal.ofReal (Real.exp (β * x)))
        (Real.log k - Real.log n) ≤ ENNReal.ofReal (((k : ℝ) / n) ^ β) := by
      rw [← hexp]
      exact indicator_le_self' (fun _ _ => zero_le) _
    change f k ≤ _
    unfold f
    refine (mul_le_mul' hI (hp n k hk₂)).trans ?_
    rw [hstep, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = C * ((k : ℝ) / n) ^ d * stepLaw q γ (l : ℤ) := by
        dsimp only [d]
        rw [Real.rpow_add ht]
        ring
      _ ≤ C * ((2 * (l : ℝ)) / n) ^ d * stepLaw q γ (l : ℤ) := by
        gcongr
        exact hnonneg l
      _ = D * g j := by
        dsimp only [D, g, l]
        rw [Real.div_rpow (by positivity) hn.le, Real.mul_rpow (by norm_num) (by positivity),
          Real.rpow_neg hn.le]
        ring
  have hsum : (∑' k : ℕ+, f k) ≤ ∑' j : ℕ, ENNReal.ofReal (D * g j) := by
    calc
      _ = ∑' k : Set.range embed, f k := by
        rw [tsum_subtype]
        apply tsum_congr
        intro k
        by_cases hk : k ∈ Set.range embed
        · rw [indicator_of_mem hk]
        · rw [indicator_of_notMem hk]
          exact le_antisymm (hzero k hk) bot_le
      _ = ∑' j : ℕ, f (embed j) := ((Equiv.ofInjective embed hembed).tsum_eq _).symm
      _ ≤ _ := ENNReal.tsum_le_tsum hatom
  have ht := htail N n.pos
  have hscaled :
      ENNReal.ofReal ((n : ℝ) ^ θ) * (∑' j : ℕ, ENNReal.ofReal (D * g j)) ≤
        ENNReal.ofReal (C * 2 ^ d * B) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg hD
      (mul_nonneg (by positivity) (hnonneg (j + (N + 1))))) (ht.1.mul_left D),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hn.le _), tsum_mul_left]
    apply ENNReal.ofReal_le_ofReal
    calc
      (n : ℝ) ^ θ * (D * ∑' j : ℕ, g j) ≤ (n : ℝ) ^ θ * (D * (B * (n : ℝ) ^ (d - θ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht.2 hD) (by positivity)
      _ = C * 2 ^ d * B := by
        have hprod : (n : ℝ) ^ θ * (n : ℝ) ^ (-d) * (n : ℝ) ^ (d - θ) = 1 := by
          rw [← Real.rpow_add hn, ← Real.rpow_add hn, show θ + -d + (d - θ) = 0 by ring,
            Real.rpow_zero]
        dsimp only [D]
        calc
          _ = C * 2 ^ d * B * ((n : ℝ) ^ θ * (n : ℝ) ^ (-d) * (n : ℝ) ^ (d - θ)) := by ring
          _ = _ := by rw [hprod, mul_one]
  have hsum_eq :
      (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (β * x)) ∂jumpLaw p n) = ∑' k, f k := by
    have hf : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (β * x))) := by fun_prop
    rw [jumpLaw, ← lintegral_indicator measurableSet_Ici,
      lintegral_map' (hf.indicator measurableSet_Ici).aemeasurable (by fun_prop),
      lintegral_countable']
    apply tsum_congr
    intro k
    rw [(p n).toMeasure_apply_singleton k (measurableSet_singleton k)]
  rw [hsum_eq]
  exact (mul_le_mul' (ENNReal.ofReal_le_ofReal (ha n)) hsum).trans hscaled

end GrowthFragmentationMartingales.P66
