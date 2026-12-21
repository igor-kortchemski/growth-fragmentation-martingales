/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.DiscoveryGeometry
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.DiscoveryEnvelope
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.DiscoveryLimit
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.SuccessorCode

public section

open Set Filter MeasureTheory Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.InfBoltzmann

open P63

private theorem length_le_perimeter_sum {T : RootedMap} (e : WithHoles T) (i : Fin e.holes.length) :
    e.holes[i].length ≤ (e.holes.map List.length).sum := by
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) e.holes[i].length
    (List.mem_map.mpr ⟨_, List.getElem_mem i.isLt, rfl⟩)

set_option maxHeartbeats 1500000 in
/-- Discovery masses above a fixed history share one summable
majorant, including when a different hole carries the large filling. -/
theorem discovery_mass_bound {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (n : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) {m : BMap} [Finite m.Dart] :
    ∃ w : ℕ → ℝ, Summable w ∧ (∀ j, 0 ≤ w j) ∧ ∀ᶠ N in atTop,
      ∀ (u : BMap) [Finite u.Dart], u.perimeter = 2 * ℓ →
      (A.explore m n).Same (A.explore u n) →
      ∀ j, successorCode A n u = .discover j →
      (boltzmannSized q ℓ N {v | (A.explore u (n + 1)).Same (A.explore v (n + 1))}).toReal ≤ w j := by
  let e := A.explore m n
  let M := (e.holes.map List.length).sum + 1
  by_cases hK : 0 < e.holes.length
  · obtain ⟨C, hC, hconv⟩ := convolution_le_one_perimeter_factor hq hℓ hK e.sides.ncard M
    let W := (tildeWeight q e).toReal * C
    let w (j : ℕ) := W * ((q (j + 1) : ℝ) * perimeterFactor γ (M + j))
    have hW : 0 ≤ W := mul_nonneg ENNReal.toReal_nonneg hC
    have hsum : Summable w := (summable_discovery_weights hq (m := M) (by dsimp [M]; omega)).mul_left W
    refine ⟨w, hsum, fun j => mul_nonneg hW (mul_nonneg (NNReal.coe_nonneg _)
      (perimeterFactor_nonneg hq.2.2.1.le _)), ?_⟩
    filter_upwards [hconv] with N hN
    intro u hfin hu hs j hj
    let s := A.explore u n
    obtain ⟨f, hf⟩ := hs
    have hmh := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
    have huh := frontier_of_reachable (perimeter_pos u) (explore_reachable A u n)
    have hlen : s.holes.length = e.holes.length := (same_hole_count ⟨f, hf⟩).symm
    have hsum' : (s.holes.map List.length).sum + 1 = M := by rw [← same_perimeters ⟨f, hf⟩]
    have hw : tildeWeight q s = tildeWeight q e :=
      (tildeWeight_same q hmh.valid.external ⟨f, hf⟩).symm
    cases hd : A.next u s with
    | none => simp [successorCode, show A.next u (A.explore u n) = none from hd] at hj
    | some d =>
      have hd' : A.next u (A.explore u n) = some d := hd
      have hnew : d ∉ s.sides := by
        intro he
        simp [successorCode, hd', show d ∈ (A.explore u n).sides from he] at hj
      have hj' : minimalPeriod u.face d / 2 - 1 = j := by
        simpa [successorCode, hd', show d ∉ (A.explore u n).sides from hnew] using hj
      obtain ⟨k, hk, _⟩ := exists_face_pow (m := u) (d := d) rfl
      obtain ⟨p, hp⟩ := u.even_degree d
      have hp' : minimalPeriod u.face d = 2 * (j + 1) := by omega
      obtain ⟨c, hc, hdc⟩ := A.mem_hole u s d hd
      obtain ⟨i, hi⟩ := List.exists_mem_iff_get.mp ⟨c, hc, hdc⟩
      have hi' : d ∈ s.holes[i] := hi
      let t := edgePeel s d
      have hsuc : A.explore u (n + 1) = t := by rw [EdgePeelingAlgorithm.explore, hd']
      obtain ⟨htlen, hlength⟩ := discovery_hole_lengths huh hnew hi'
      have hlen' : t.holes.length = e.holes.length := htlen.trans hlen
      let i' := Fin.cast htlen.symm i
      let L (a : Fin t.holes.length) := t.holes[a.val].length / 2
      have hL (a : Fin t.holes.length) : 0 < L a :=
        hole_halfPerimeter_pos (huh.peel ⟨c, hc, hdc⟩) (List.getElem_mem a.isLt)
      have hLi : L i' ≤ M + j := by
        have h := hlength i'
        have hh : Fin.cast htlen i' = i := rfl
        simp only [hh, ite_true, hp'] at h
        have hc' := length_le_perimeter_sum s i
        change t.holes[i'].length / 2 ≤ M + j
        have hlength' : t.holes[i'].length = s.holes[i].length + 2 * (j + 1) - 2 := by
          change t.holes[i'].length = s.holes[i].length + (2 * (j + 1) - 2) at h
          omega
        have hM : s.holes[i].length ≤ M := hc'.trans (by rw [← hsum']; omega)
        omega
      have hrest (a : Fin t.holes.length) (ha : a ≠ i') : L a ≤ M := by
        have he : Fin.cast htlen a ≠ i := fun he => ha (Fin.ext (congrArg (fun k : Fin s.holes.length => k.val) he))
        have hh := hlength a
        rw [ite_eq_right he, add_zero] at hh
        have hc' := length_le_perimeter_sum s (Fin.cast htlen a)
        change t.holes[a].length / 2 ≤ M
        change t.holes[a].length = s.holes[Fin.cast htlen a].length at hh
        have hM : s.holes[(Fin.cast htlen a)].length ≤ M := hc'.trans (by rw [← hsum']; omega)
        omega
      have hb : internalVertices t ≤ e.sides.ncard := by
        rw [internalVertices_discovery huh hc hdc hnew, hf.bijOn.ncard_eq]
        exact internalVertices_le_sides
      let mass (z : WithHoles u.toRootedMap) : ℝ≥0∞ :=
        tildeWeight q z / partW q ℓ N *
          ∑' x : {x : Fin z.holes.length → ℕ // internalVertices z + ∑ a, x a = N},
            ∏ a, partW q (z.holes[a].length / 2) (x.val a)
      rw [boltzmannSized_explore_convolution A (n + 1) ℓ N q hu]
      change (mass (A.explore u (n + 1))).toReal ≤ w j
      rw [hsuc]
      simp only [mass, ENNReal.toReal_mul, ENNReal.toReal_div, div_mul_eq_mul_div]
      rw [tildeWeight_discovery q huh hnew, hw, hp', show 2 * (j + 1) / 2 = j + 1 by omega,
        ENNReal.toReal_mul, ENNReal.coe_toReal]
      have hN' := hN
      rw [← hlen'] at hN'
      have hbound := hN' (internalVertices t) hb L i' hL hrest
      rw [ENNReal.toReal_div] at hbound
      have hmono : perimeterFactor γ (L i') ≤ perimeterFactor γ (M + j) :=
        perimeterFactor_monotone hq.2.2.1 (by have := P61.four_gamma_lt_one hq; linarith) hLi
      have hb' := hbound.trans (mul_le_mul_of_nonneg_left hmono hC)
      dsimp [w, W]
      calc
        _ = ((q (j + 1) : ℝ) * (tildeWeight q e).toReal) *
            ((∑' x : {x : Fin t.holes.length → ℕ // internalVertices t + ∑ a, x a = N},
              ∏ a, partW q (L a) (x.val a)).toReal / (partW q ℓ N).toReal) := by
          dsimp only [L]
          ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hb' (mul_nonneg (NNReal.coe_nonneg _) ENNReal.toReal_nonneg))
          |>.trans_eq (by ring)
  · refine ⟨fun _ => 0, summable_zero, fun _ => le_rfl, Eventually.of_forall ?_⟩
    intro N u _ hu hs j hj
    cases hd : A.next u (A.explore u n) with
    | none => simp [successorCode, hd] at hj
    | some d =>
      obtain ⟨c, hc, _⟩ := A.mem_hole u _ d hd
      have hp : 0 < (A.explore u n).holes.length := List.length_pos_of_mem hc
      exact False.elim (hK ((same_hole_count hs).symm ▸ hp))

end GrowthFragmentationMartingales.InfBoltzmann
