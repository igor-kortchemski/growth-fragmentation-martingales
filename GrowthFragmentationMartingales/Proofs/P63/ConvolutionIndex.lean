/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.SizedLaw

@[expose] public section

open Set Function
open scoped Classical

namespace GrowthFragmentationMartingales.P63

/-- The first coordinate attaining the maximum of a vector of sizes. -/
def FirstLargest {K : ℕ} (s : Fin K → ℕ) (j : Fin K) : Prop :=
  ∀ i, s i ≤ s j ∧ (s i = s j → j ≤ i)

theorem FirstLargest.unique {K : ℕ} {s : Fin K → ℕ} {i j : Fin K}
    (hi : FirstLargest s i) (hj : FirstLargest s j) : i = j := by
  have he := le_antisymm (hi j).1 (hj i).1
  exact le_antisymm ((hi j).2 he) ((hj i).2 he.symm)

theorem exists_firstLargest {K : ℕ} (hK : 0 < K) (s : Fin K → ℕ) :
    ∃ j, FirstLargest s j := by
  have hu : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ s hu
  let I := Finset.univ.filter fun j => s j = s i
  have hn : I.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let j := I.min' hn
  have hj : s j = s i := (Finset.mem_filter.mp (I.min'_mem hn)).2
  refine ⟨j, fun k => ⟨?_, ?_⟩⟩
  · rw [hj]
    exact hi k (Finset.mem_univ k)
  · intro hk
    exact I.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.trans hj⟩)

/-- The remaining size vector, padded with zero at the distinguished index. -/
abbrev OtherSizes {K : ℕ} (j : Fin K) := {s : Fin K → ℕ // s j = 0}

def restoredSizes {K : ℕ} (b N : ℕ) (j : Fin K) (x : OtherSizes j) : Fin K → ℕ :=
  Function.update x.val j (N - (b + ∑ i, x.val i))

/-- The restored vector has the prescribed total, and the distinguished
coordinate is its first largest coordinate. -/
def FitsTotal {K : ℕ} (b N : ℕ) (j : Fin K) (x : OtherSizes j) : Prop :=
  b + ∑ i, x.val i ≤ N ∧ FirstLargest (restoredSizes b N j x) j

theorem sum_update_zero {K : ℕ} (j : Fin K) (x : OtherSizes j) (a : ℕ) :
    (∑ i, Function.update x.val j a i) = a + ∑ i, x.val i := by
  rw [← Finset.add_sum_erase Finset.univ (Function.update x.val j a) (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ x.val (Finset.mem_univ j),
    Function.update_self, x.property, zero_add]
  apply congrArg (a + ·)
  exact Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _

/-- Exactly one largest coordinate can be deleted from each vector of a
given total size, including vectors with a tie. -/
noncomputable def convolutionIndexEquiv {K : ℕ} (hK : 0 < K) (b N : ℕ) :
    (Σ j : Fin K, {x : OtherSizes j // FitsTotal b N j x}) ≃
      {s : Fin K → ℕ // b + ∑ i, s i = N} := by
  let F (a : Σ j : Fin K, {x : OtherSizes j // FitsTotal b N j x}) :
      {s : Fin K → ℕ // b + ∑ i, s i = N} :=
    ⟨restoredSizes b N a.1 a.2.val, by
      change b + ∑ i, Function.update a.2.val.val a.1
        (N - (b + ∑ i, a.2.val.val i)) i = N
      rw [sum_update_zero a.1 a.2.val]
      have h := a.2.property.1
      omega⟩
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · rintro ⟨j, x⟩ ⟨k, y⟩ he
    have H : restoredSizes b N j x.val = restoredSizes b N k y.val :=
      congrArg (fun s : {s : Fin K → ℕ // b + ∑ i, s i = N} => s.val) he
    have hk : j = k := x.property.2.unique (H.symm ▸ y.property.2)
    subst k
    apply congrArg (Sigma.mk j)
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases hi : i = j
    · subst i
      exact x.val.property.trans y.val.property.symm
    · have h := congrFun H i
      change Function.update x.val.val j _ i = Function.update y.val.val j _ i at h
      simpa only [Function.update_of_ne hi] using h
  · intro s
    obtain ⟨j, hj⟩ := exists_firstLargest hK s.val
    let x : OtherSizes j := ⟨Function.update s.val j 0, Function.update_self j 0 s.val⟩
    have hs : Function.update x.val j (s.val j) = s.val := by
      funext i
      by_cases hi : i = j
      · subst i
        rw [Function.update_self]
      · simp only [x, Function.update_of_ne hi]
    have he := sum_update_zero j x (s.val j)
    rw [hs] at he
    have hn : N = s.val j + (b + ∑ i, x.val i) := by
      have hh := s.property
      omega
    have hr : restoredSizes b N j x = s.val := by
      unfold restoredSizes
      rw [show N - (b + ∑ i, x.val i) = s.val j by omega]
      exact hs
    refine ⟨⟨j, x, ?_⟩, Subtype.ext hr⟩
    exact ⟨by omega, hr.symm ▸ hj⟩

theorem convolutionIndexEquiv_val {K : ℕ} (hK : 0 < K) (b N : ℕ)
    (a : Σ j : Fin K, {x : OtherSizes j // FitsTotal b N j x}) :
    (convolutionIndexEquiv hK b N a).val = restoredSizes b N a.1 a.2.val := rfl

/-- For fixed sizes of the other coordinates, the remaining coordinate
is eventually strictly larger than all of them. -/
theorem eventually_fitsTotal {K : ℕ} (b : ℕ) (j : Fin K) (x : OtherSizes j) :
    ∀ᶠ N in Filter.atTop, FitsTotal b N j x := by
  let t := ∑ i, x.val i
  filter_upwards [Filter.eventually_ge_atTop (b + t + t + 1)] with N hN
  have hN' : b + t ≤ N := by omega
  refine ⟨hN', fun i => ?_⟩
  by_cases hi : i = j
  · subst i
    exact ⟨le_rfl, fun _ => le_rfl⟩
  · have hs : x.val i ≤ t := Finset.single_le_sum (fun k _ => Nat.zero_le (x.val k))
      (Finset.mem_univ i)
    have hlt : x.val i < N - (b + t) := by omega
    simp only [restoredSizes, Function.update_of_ne hi, Function.update_self]
    exact ⟨hlt.le, fun h => (hlt.ne h).elim⟩

/-- On the stratum with distinguished largest coordinate, that coordinate
is at least the average of the sizes. -/
theorem total_le_mul_largest {K : ℕ} (b N : ℕ) (j : Fin K)
    (x : OtherSizes j) (h : FitsTotal b N j x) :
    N ≤ b + K * (N - (b + ∑ i, x.val i)) := by
  let t := N - (b + ∑ i, x.val i)
  have hs : ∑ i, restoredSizes b N j x i ≤ ∑ _ : Fin K, t :=
    Finset.sum_le_sum (g := fun _ : Fin K => t) fun i _ =>
      (h.2 i).1.trans_eq (Function.update_self j _ _)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  change (∑ i, Function.update x.val j t i) ≤ K * t at hs
  rw [sum_update_zero] at hs
  have ht := Nat.sub_add_cancel h.1
  change t + (b + ∑ i, x.val i) = N at ht
  change N ≤ b + K * t
  rw [← ht, add_left_comm]
  exact Nat.add_le_add_left hs b

end GrowthFragmentationMartingales.P63
