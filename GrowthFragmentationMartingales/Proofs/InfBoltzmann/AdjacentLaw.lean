/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.PartitionRatios
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.HistoryPath

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped ENNReal NNReal Topology Classical

namespace GrowthFragmentationMartingales.InfBoltzmann

open P63

private noncomputable def fillingFactor (q : ℕ → ℝ≥0) (γ : ℝ) (ℓ : ℕ)
    {K : ℕ} (L : Fin K → ℕ) (j : Fin K) : ℝ :=
  (perimeterFactor γ (L j) / perimeterFactor γ ℓ) *
    ∏ k, if k = j then 1 else (partWfull q (L k)).toReal

private theorem fillingFactor_sum_bound {q : ℕ → ℝ≥0} {γ : ℝ} (hγ : 0 ≤ γ)
    {ℓ K : ℕ} (L L' : Fin K → ℕ) {i : Fin K} {δ : ℝ}
    (hchange : ∀ k, k ≠ i → L' k = L k)
    (hpart : δ * (partWfull q (L i)).toReal ≤ (partWfull q (L' i)).toReal)
    (hper : δ * perimeterFactor γ (L i) ≤ perimeterFactor γ (L' i)) :
    δ * (∑ j, fillingFactor q γ ℓ L j) ≤ ∑ j, fillingFactor q γ ℓ L' j := by
  have hH (k : ℕ) : 0 ≤ perimeterFactor γ k := perimeterFactor_nonneg hγ _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j = i
  · subst j
    have hprod :
        (∏ k, if k = i then 1 else (partWfull q (L' k)).toReal) =
          ∏ k, if k = i then 1 else (partWfull q (L k)).toReal := by
      apply Finset.prod_congr rfl
      intro k _
      by_cases hk : k = i <;> simp [hk, hchange]
    unfold fillingFactor
    rw [hprod, ← mul_assoc, ← mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hper (hH ℓ))
      (Finset.prod_nonneg fun k _ => by split_ifs <;> positivity)
  · let W (K' : Fin K → ℕ) (k : Fin K) : ℝ :=
      if k = j then 1 else (partWfull q (K' k)).toReal
    have hw (K' : Fin K → ℕ) (k : Fin K) : 0 ≤ W K' k := by unfold W; split_ifs <;> positivity
    have heq : (∏ k ∈ Finset.univ.erase i, W L k) = ∏ k ∈ Finset.univ.erase i, W L' k := by
      apply Finset.prod_congr rfl
      intro k hk
      have hk' := (Finset.mem_erase.mp hk).1
      simp only [W, hchange k hk']
    change δ * (perimeterFactor γ (L j) / perimeterFactor γ ℓ * ∏ k, W L k) ≤
      perimeterFactor γ (L' j) / perimeterFactor γ ℓ * ∏ k, W L' k
    rw [hchange j hj, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), heq]
    have hh := mul_le_mul_of_nonneg_right hpart
      (Finset.prod_nonneg (s := Finset.univ.erase i) fun k _ => hw L' k)
    simpa only [W, ite_eq_right (Ne.symm hj), mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left hh (div_nonneg (hH _) (hH ℓ))

private theorem adjacent_factor_sum_bound {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ K : ℕ} (L L' : Fin K → ℕ)
    (hL : ∀ i, 0 < L i) (i : Fin K) (hi : 2 ≤ L i)
    (hchange : ∀ k, L' k = if k = i then L k - 1 else L k) :
    (γ / 2) * (∑ j, fillingFactor q γ ℓ L j) ≤ ∑ j, fillingFactor q γ ℓ L' j := by
  have hγ := hq.2.2.1
  have he (k : ℕ) (hk : 0 < k) :
      γ * (partWfull q (k + 1)).toReal ≤ (partWfull q k).toReal := by
    have hh := ENNReal.toReal_mono (partWfull_ne_top hq hk) (partWfull_adjacent_lower_bound hq hk)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hγ.le] using hh
  have hpart : (γ / 2) * (partWfull q (L i)).toReal ≤ (partWfull q (L' i)).toReal := by
    rw [hchange, ite_eq_left rfl]
    have hh := he (L i - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ L i)] at hh
    nlinarith [mul_nonneg hγ.le (ENNReal.toReal_nonneg (a := partWfull q (L i)))]
  have hper : (γ / 2) * perimeterFactor γ (L i) ≤ perimeterFactor γ (L' i) := by
    rw [hchange, ite_eq_left rfl]
    have hs : γ ^ (-((L i - 1 : ℕ) : ℤ)) = γ * γ ^ (-(L i : ℤ)) := by
      calc
        _ = γ ^ (1 + -(L i : ℤ)) := by congr 1; omega
        _ = _ := by rw [zpow_add₀ hγ.ne', zpow_one]
    rw [perimeterFactor, perimeterFactor, hs]
    have hh := adjacent_identification_factor_lower_bound hγ.le hi
    rw [← mul_div_assoc] at hh
    have hp' := (le_div_iff₀ (hUp_pos (hL i))).mp hh
    exact (show (γ / 2 * hUp (L i)) * γ ^ (-(L i : ℤ)) ≤
        (γ * hUp (L i - 1)) * γ ^ (-(L i : ℤ)) from
      mul_le_mul_of_nonneg_right hp' (zpow_nonneg hγ.le _)) |> fun h => by
        simpa only [mul_assoc, mul_left_comm, mul_comm] using h

  exact fillingFactor_sum_bound hγ.le L L' (fun k hk => by simp [hchange, hk]) hpart hper

private theorem history_path_filling_mass {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {A : EdgePeelingAlgorithm} {ℓ : ℕ}
    (ν : Measure (HistoryPath A ℓ))
    (hlim : ∀ n e, Tendsto (fun N => boltzmannSized q ℓ N e.val) atTop (𝓝 (ν {x | x.val n = e})))
    (n : ℕ) {m : BMap} [Finite m.Dart] (hp : m.perimeter = 2 * ℓ) :
    let e := A.explore m n
    let L (i : Fin e.holes.length) := e.holes[i].length / 2
    ν {z | z.val n = finiteHistory A n m hp} =
      ENNReal.ofReal ((tildeWeight q e).toReal * ∑ j, fillingFactor q γ ℓ L j) := by
  apply tendsto_nhds_unique (hlim n (finiteHistory A n m hp))
  simpa only [perimeterFactor, fillingFactor, ENNReal.toReal_prod, apply_ite, ENNReal.toReal_one,
    finiteHistory_val] using tendsto_sized_exploration hq A n ℓ hp

private theorem fillingFactor_sum_cast {q : ℕ → ℝ≥0} {γ : ℝ} {ℓ K J : ℕ}
    (hk : K = J) (Ls : Fin K → ℕ) :
    (∑ j, fillingFactor q γ ℓ Ls j) = ∑ j, fillingFactor q γ ℓ (Ls ∘ Fin.cast hk.symm) j := by
  apply Finset.sum_bij (fun j _ => Fin.cast hk j)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (congrArg (fun a : Fin J => a.val) h))
    (fun j _ => ⟨Fin.cast hk.symm j, Finset.mem_univ _, rfl⟩)
  intro j _
  unfold fillingFactor
  congr 1
  apply Finset.prod_bij (fun k _ => Fin.cast hk k)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (congrArg (fun a : Fin J => a.val) h))
    (fun k _ => ⟨Fin.cast hk.symm k, Finset.mem_univ _, rfl⟩)
  intro k _
  have hEq : (Fin.cast hk k) = (Fin.cast hk j) ↔ k = j := ⟨fun h => Fin.ext (congrArg (fun a : Fin J => a.val) h), congrArg _⟩
  simp only [hEq, Function.comp_apply]
  rfl

/-- A realized successor which shortens a single positive hole by one
and keeps the explored weight has at least `γ/2` times the parent mass.
This bound includes every location of the large filling. -/
theorem shorter_hole_path_mass_lower_bound {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {A : EdgePeelingAlgorithm} {ℓ : ℕ}
    (ν : Measure (HistoryPath A ℓ))
    (hlim : ∀ n e, Tendsto (fun N => boltzmannSized q ℓ N e.val) atTop (𝓝 (ν {x | x.val n = e})))
    (n : ℕ) {m : BMap} [Finite m.Dart] (hp : m.perimeter = 2 * ℓ)
    (hk : (A.explore m (n + 1)).holes.length =
      (A.explore m n).holes.length)
    (i : Fin (A.explore m n).holes.length)
    (hi : 2 ≤ (A.explore m n).holes[i].length / 2)
    (hper : ∀ j : Fin (A.explore m (n + 1)).holes.length,
      (A.explore m (n + 1)).holes[j].length / 2 =
        if Fin.cast hk j = i then (A.explore m n).holes[i].length / 2 - 1
        else (A.explore m n).holes[(Fin.cast hk j)].length / 2)
    (hw : tildeWeight q (A.explore m (n + 1)) =
      tildeWeight q (A.explore m n)) :
    ENNReal.ofReal (γ / 2) * ν {z | z.val n = finiteHistory A n m hp} ≤
      ν {z | z.val (n + 1) = finiteHistory A (n + 1) m hp} := by
  let e := A.explore m n
  let s := A.explore m (n + 1)
  let L (j : Fin e.holes.length) := e.holes[j].length / 2
  let Ls (j : Fin s.holes.length) := s.holes[j].length / 2
  let L' (j : Fin e.holes.length) := Ls (Fin.cast hk.symm j)
  have hfront := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
  have hL (j) : 0 < L j := hole_halfPerimeter_pos hfront (List.getElem_mem j.isLt)
  have hchange (j) : L' j = if j = i then L j - 1 else L j := by
    have hh := hper (Fin.cast hk.symm j)
    change L' j = _
    change L' j = (if j = i then L i - 1 else L j) at hh
    by_cases hj : j = i
    · simpa only [hj, ite_true] using hh
    · simpa only [hj, ite_false] using hh
  have hsum := fillingFactor_sum_cast (q := q) (γ := γ) (ℓ := ℓ) hk Ls
  have hnon : 0 ≤ (tildeWeight q e).toReal * ∑ j, fillingFactor q γ ℓ L j := by
    apply mul_nonneg ENNReal.toReal_nonneg
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (div_nonneg (perimeterFactor_nonneg hq.2.2.1.le _)
      (perimeterFactor_nonneg hq.2.2.1.le _))
      (Finset.prod_nonneg fun k _ => by split_ifs <;> positivity)
  rw [history_path_filling_mass hq ν hlim n hp, history_path_filling_mass hq ν hlim (n + 1) hp]
  change ENNReal.ofReal (γ / 2) * ENNReal.ofReal ((tildeWeight q e).toReal * ∑ j, fillingFactor q γ ℓ L j) ≤
    ENNReal.ofReal ((tildeWeight q s).toReal * ∑ j, fillingFactor q γ ℓ Ls j)
  rw [hw, hsum, ← ENNReal.ofReal_mul (div_nonneg hq.2.2.1.le (by norm_num))]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (adjacent_factor_sum_bound hq L L' hL i hi hchange)
    ENNReal.toReal_nonneg

/-- If a discovery grows a half-perimeter-one hole to a fixed size, the
mass of the realized successor is bounded below uniformly in the other holes. -/
theorem discovery_one_path_mass_lower_bound {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {k : ℕ} (hk : 0 < k) (hqk : q k ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {A : EdgePeelingAlgorithm} {ℓ : ℕ} (ν : Measure (HistoryPath A ℓ))
        (_ : ∀ n e, Tendsto (fun N => boltzmannSized q ℓ N e.val) atTop
          (𝓝 (ν {x | x.val n = e}))) (n : ℕ) {m : BMap} [Finite m.Dart] (hp : m.perimeter = 2 * ℓ),
        let e := A.explore m n
        let s := A.explore m (n + 1)
        ∀ (hn : s.holes.length = e.holes.length) (i : Fin e.holes.length),
          e.holes[i].length / 2 = 1 →
          (∀ j : Fin s.holes.length, s.holes[j].length / 2 =
            if Fin.cast hn j = i then k else e.holes[Fin.cast hn j].length / 2) →
          tildeWeight q s = (q k : ℝ≥0∞) * tildeWeight q e →
          ENNReal.ofReal δ * ν {z | z.val n = finiteHistory A n m hp} ≤
            ν {z | z.val (n + 1) = finiteHistory A (n + 1) m hp} := by
  let W (a : ℕ) := (partWfull q a).toReal
  let H := perimeterFactor γ
  have hH (a : ℕ) (ha : 0 < a) : 0 < H a := mul_pos (hUp_pos ha) (zpow_pos hq.2.2.1 _)
  have hW (a : ℕ) (ha : 0 < a) : 0 < W a :=
    ENNReal.toReal_pos (partWfull_pos hq ha).ne' (partWfull_ne_top hq ha)
  let ε := min (H k / H 1) (W k / W 1)
  have hε : 0 < ε := lt_min (div_pos (hH k hk) (hH 1 Nat.one_pos))
    (div_pos (hW k hk) (hW 1 Nat.one_pos))
  have hqpos : 0 < (q k : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hqk)
  refine ⟨(q k : ℝ) * ε, mul_pos hqpos hε, ?_⟩
  intro A ℓ ν hlim n m _ hp e s hn i hOne hChange hWeight
  let L (j : Fin e.holes.length) := e.holes[j].length / 2
  let Ls (j : Fin s.holes.length) := s.holes[j].length / 2
  let L' := Ls ∘ Fin.cast hn.symm
  have heq (j : Fin e.holes.length) : L' j = if j = i then k else L j := by
    simpa only [L', Ls, L, Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq] using
      hChange (Fin.cast hn.symm j)
  have hPi : ε * W (L i) ≤ W (L' i) := by
    rw [heq, ite_eq_left rfl, show L i = 1 from hOne]
    exact (le_div_iff₀ (hW 1 Nat.one_pos)).mp (min_le_right _ _)
  have hHi : ε * H (L i) ≤ H (L' i) := by
    rw [heq, ite_eq_left rfl, show L i = 1 from hOne]
    exact (le_div_iff₀ (hH 1 Nat.one_pos)).mp (min_le_left _ _)
  have hsum := fillingFactor_sum_cast (q := q) (γ := γ) (ℓ := ℓ) hn Ls
  have hBound := fillingFactor_sum_bound (ℓ := ℓ) hq.2.2.1.le L L'
    (fun j hj => by simp only [heq, ite_eq_right hj]) hPi hHi
  rw [history_path_filling_mass hq ν hlim n hp, history_path_filling_mass hq ν hlim (n + 1) hp]
  change ENNReal.ofReal ((q k : ℝ) * ε) *
      ENNReal.ofReal ((tildeWeight q e).toReal * ∑ j, fillingFactor q γ ℓ L j) ≤
    ENNReal.ofReal ((tildeWeight q s).toReal * ∑ j, fillingFactor q γ ℓ Ls j)
  rw [hWeight, hsum, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ← ENNReal.ofReal_mul (mul_nonneg hqpos.le hε.le)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = ((q k : ℝ) * (tildeWeight q e).toReal) *
        (ε * ∑ j, fillingFactor q γ ℓ L j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hBound (mul_nonneg hqpos.le ENNReal.toReal_nonneg)

end GrowthFragmentationMartingales.InfBoltzmann
