/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.DaughterTransition
public import GrowthFragmentationMartingales.Proofs.P66.LargestChain

public section

open MeasureTheory Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

open T68

@[expose] noncomputable def daughterHalfPerim (m : BMap) (birth slot n : ℕ) : ℕ :=
  ((daughterAt layerAlgorithm m birth slot n).map List.length).getD 0 / 2

/-- The branch perimeter at its own peel count, with absorbing state zero. -/
@[expose] noncomputable def daughterPerim (m : BMap) (birth slot i : ℕ) : ℕ :=
  if h : ∃ n, DaughterOwnHit m birth slot i (daughterHalfPerim m birth slot n) n
    then daughterHalfPerim m birth slot (Nat.find h) else 0

theorem DaughterOwnHit.perim_eq {m : BMap} {birth slot i p n : ℕ}
    (h : DaughterOwnHit m birth slot i p n) : daughterPerim m birth slot i = p := by
  have he : ∃ n, DaughterOwnHit m birth slot i (daughterHalfPerim m birth slot n) n :=
    ⟨n,h.1,h.2.1,rfl⟩
  have hf := Nat.find_spec he
  rw [daughterPerim, dite_eq_left he, daughterHit_time_unique hf.2.1 h.2.1 (hf.1.trans h.1.symm)]
  exact h.2.2

private theorem daughterPeels_succ (m : BMap) (birth slot n : ℕ) :
    daughterPeels m birth slot (n+1) =
      daughterPeels m birth slot n + if DaughterHit layerAlgorithm m birth slot n then 1 else 0 := rfl

private theorem daughterAt_succ_of_noHit {m : BMap} {birth slot n : ℕ}
    (h : ¬ DaughterHit layerAlgorithm m birth slot n) :
    daughterAt layerAlgorithm m birth slot (n+1) = daughterAt layerAlgorithm m birth slot n := by
  rw [daughterAt]
  cases hb : daughterAt layerAlgorithm m birth slot n with
  | none => rfl
  | some b =>
    cases hd : layerAlgorithm.next m (layerAlgorithm.explore m (birth+n)) with
    | none => simp only [Option.bind_some, hd]
    | some d =>
      have hn : d ∉ b := fun he => h ⟨b,d,hb,hd,he⟩
      simp only [Option.bind_some, hd, ite_eq_right hn]

theorem exists_daughterOwnHit_before {m : BMap} {birth slot i n : ℕ}
    (hi : i < daughterPeels m birth slot n) :
    ∃ j < n, DaughterOwnHit m birth slot i (daughterHalfPerim m birth slot j) j := by
  induction n with
  | zero => simp [daughterPeels] at hi
  | succ n ih =>
    by_cases h : DaughterHit layerAlgorithm m birth slot n
    · rw [daughterPeels_succ, ite_eq_left h] at hi
      by_cases hl : i < daughterPeels m birth slot n
      · obtain ⟨j,hj,hj'⟩ := ih hl
        exact ⟨j,hj.trans (Nat.lt_succ_self _),hj'⟩
      · exact ⟨n,Nat.lt_succ_self _,by omega,h,rfl⟩
    · rw [daughterPeels_succ, ite_eq_right h, Nat.add_zero] at hi
      obtain ⟨j,hj,hj'⟩ := ih hi
      exact ⟨j,hj.trans (Nat.lt_succ_self _),hj'⟩

private theorem daughterAt_eq_until_hit {m : BMap} {birth slot n j : ℕ} (hj : n ≤ j)
    (h : ∀ t, n ≤ t → t < j → ¬ DaughterHit layerAlgorithm m birth slot t) :
    daughterAt layerAlgorithm m birth slot j = daughterAt layerAlgorithm m birth slot n ∧
      daughterPeels m birth slot j = daughterPeels m birth slot n := by
  induction j, hj using Nat.le_induction with
  | base => exact ⟨rfl,rfl⟩
  | succ j hj ih =>
    have hn := h j hj (Nat.lt_succ_self _)
    obtain ⟨he,hp⟩ := ih (fun t ht htj => h t ht (htj.trans (Nat.lt_succ_self _)))
    rw [daughterAt_succ_of_noHit hn, daughterPeels_succ, ite_eq_right hn, Nat.add_zero]
    exact ⟨he,hp⟩

/-- Reading the branch at any global frontier gives its perimeter at the
corresponding own-peel count. Exhaustiveness supplies the next hit of
every live daughter, including its initial cycle. -/
theorem daughterPerim_eq_at_count {m : BMap} (hm : HasFiniteApproximants m)
    (birth slot n : ℕ) :
    daughterPerim m birth slot (daughterPeels m birth slot n) = daughterHalfPerim m birth slot n := by
  let A := layerAlgorithm
  let D := daughterAt A m birth slot
  let P := daughterPeels m birth slot
  cases hb : D n with
  | none =>
    have hnone (j : ℕ) (hj : n ≤ j) : D j = none := by
      induction j, hj using Nat.le_induction with
      | base => exact hb
      | succ j _ ih =>
        exact (daughterAt_succ_of_noHit (fun ⟨_,_,h,_,_⟩ => by change D j = some _ at h; rw [ih] at h; contradiction)).trans ih
    have hex : ¬ ∃ j, DaughterOwnHit m birth slot (P n) (daughterHalfPerim m birth slot j) j := by
      rintro ⟨j,hj,hh,_⟩
      by_cases hle : n ≤ j
      · obtain ⟨_,_,h,_,_⟩ := hh
        change D j = some _ at h
        rw [hnone j hle] at h
        contradiction
      · have hmP : Monotone P := monotone_nat_of_le_succ (fun i => by
          change daughterPeels m birth slot i ≤ daughterPeels m birth slot (i+1)
          rw [daughterPeels_succ]
          exact Nat.le_add_right _ _)
        have hle' := hmP (show j+1 ≤ n by omega)
        change daughterPeels m birth slot (j+1) ≤ P n at hle'
        rw [daughterPeels_succ,ite_eq_left hh] at hle'
        change P j + 1 ≤ P n at hle'
        change P j = P n at hj
        rw [hj] at hle'
        omega
    rw [daughterPerim,dite_eq_right hex]
    change 0 = ((D n).map List.length).getD 0 / 2
    simp [hb]
  | some b =>
    have hmem := daughterAt_mem A m birth slot n hb
    obtain ⟨t,ht,d,hdb,hd⟩ := exists_global_peel_on_hole hm hmem
    have hex : ∃ j, n ≤ j ∧ DaughterHit A m birth slot j := by
      by_contra hn
      let j := t - birth
      have hj : n ≤ j := by omega
      have he := (daughterAt_eq_until_hit hj (fun s hs _ hh => hn ⟨s,hs,hh⟩)).1
      have ht' : birth+j = t := by omega
      exact hn ⟨j,hj,b,d,he.trans hb,by rwa [ht'],hdb⟩
    let j := Nat.find hex
    have hj := Nat.find_spec hex
    obtain ⟨he,hp⟩ := daughterAt_eq_until_hit hj.1
      (fun s hs hsj hh => Nat.find_min hex hsj ⟨hs,hh⟩)
    exact (DaughterOwnHit.perim_eq ⟨hp,hj.2,rfl⟩).trans
      (by simp only [daughterHalfPerim,he])

theorem daughterPerim_succ_of_ownHit {m : BMap} (hm : HasFiniteApproximants m)
    {birth slot i p n : ℕ} (h : DaughterOwnHit m birth slot i p n) :
    daughterPerim m birth slot (i+1) = daughterHalfPerim m birth slot (n+1) := by
  have he : daughterPeels m birth slot (n+1) = i+1 := by
    rw [daughterPeels_succ,ite_eq_left h.2.1,h.1]
  rw [← he,daughterPerim_eq_at_count hm]

theorem daughterPerim_prefix_eq_of_ownHit {m u : BMap} [Finite m.Dart] {birth slot i p n : ℕ}
    (h : (layerAlgorithm.explore m (birth+n)).Same (layerAlgorithm.explore u (birth+n)))
    (hs : DaughterOwnHit m birth slot i p n) {j : ℕ} (hj : j ≤ i) :
    daughterPerim m birth slot j = daughterPerim u birth slot j := by
  rcases hj.eq_or_lt with rfl | hj'
  · exact hs.perim_eq.trans (hs.transfer h).perim_eq.symm
  · obtain ⟨k,hk,hk'⟩ := exists_daughterOwnHit_before (hs.1.symm ▸ hj')
    obtain ⟨f,hf⟩ := h
    exact hk'.perim_eq.trans
      (hk'.transfer ⟨f,finite_history_prefix_iso layerAlgorithm (by omega) hf⟩).perim_eq.symm

end GrowthFragmentationMartingales.T68W
