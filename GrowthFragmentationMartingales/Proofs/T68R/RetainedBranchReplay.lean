/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.RetainedSplitStop

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.T68R

open T68

@[expose] def belowAddress (a : List Bool) (u : Option (List Bool)) : Prop :=
  ∃ v, u = some v ∧ a <+: v

/-- Select the live descendants of an address on the ambient frontier. -/
@[expose] noncomputable def retainedBranchFrontier (A : EdgePeelingAlgorithm)
    (m : BMap) (cutoff : ℕ) (a : List Bool) (n : ℕ) :
    List (List m.Dart × Option (List Bool)) :=
  (retainedAddresses A m cutoff n).filter (fun u => decide (belowAddress a u.2))

@[expose] noncomputable def retainedPeelUpdate (A : EdgePeelingAlgorithm)
    (m : BMap) (cutoff n : ℕ) (d : m.Dart)
    (u : List m.Dart × Option (List Bool)) : List (List m.Dart × Option (List Bool)) :=
  if d ∈ u.1 then labelCutoffDaughters cutoff u.2 (peelHole (A.explore m n).faces d (after d u.1))
  else [u]

theorem prefix_of_retainedPeelUpdate {A : EdgePeelingAlgorithm}
    {m : BMap} {cutoff n : ℕ} {d : m.Dart} {u z : List m.Dart × Option (List Bool)}
    {s : List Bool}
    (hz : z ∈ retainedPeelUpdate A m cutoff n d u) (hs : z.2 = some s) :
    ∃ p, u.2 = some p ∧ p <+: s := by
  by_cases h : d ∈ u.1
  · rcases z with ⟨z, oz⟩
    change oz = some s at hs
    subst oz
    simp only [retainedPeelUpdate, ite_eq_left h] at hz
    exact prefix_of_mem_labelCutoffDaughters hz
  · rw [retainedPeelUpdate, ite_eq_right h, List.mem_singleton] at hz
    subst z
    exact ⟨s, hs, List.prefix_refl _⟩

private theorem filter_flatMap_prefix {D : Type*} (a : List Bool)
    (F : List (D × Option (List Bool)))
    (f : D × Option (List Bool) → List (D × Option (List Bool)))
    (hna : ∀ u ∈ F, ∀ v, u.2 = some v → v <+: a → v = a)
    (hp : ∀ u ∈ F, ∀ z ∈ f u, ∀ v, z.2 = some v → ∃ p, u.2 = some p ∧ p <+: v) :
    (F.flatMap f).filter (fun u => decide (belowAddress a u.2)) =
      (F.filter (fun u => decide (belowAddress a u.2))).flatMap
        (fun u => (f u).filter (fun v => decide (belowAddress a v.2))) := by
  induction F with
  | nil => rfl
  | cons u F ih =>
    have H := ih (fun z hz => hna z (List.mem_cons_of_mem _ hz))
      (fun z hz => hp z (List.mem_cons_of_mem _ hz))
    rw [List.flatMap_cons, List.filter_append, H, List.filter_cons]
    by_cases hu : belowAddress a u.2
    · simp [hu]
    · have hnil : (f u).filter (fun z => decide (belowAddress a z.2)) = [] := by
        by_contra hn
        obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hn
        obtain ⟨hzu, hza⟩ := List.mem_filter.mp hz
        obtain ⟨v, hv, hav⟩ := of_decide_eq_true hza
        obtain ⟨p, hpu, hpv⟩ := hp u (List.mem_cons_self ..) z hzu v hv
        have hpa : a <+: p := (List.prefix_or_prefix_of_prefix hpv hav).elim
          (fun h => (hna u (List.mem_cons_self ..) p hpu h).symm ▸ List.prefix_refl a) id
        exact hu ⟨p, hpu, hpa⟩
      simp [hu, hnil]

/-- Once an address has appeared, its ambient descendants evolve
by the same peels restricted to its own retained frontier. -/
theorem retainedBranchFrontier_succ {A : EdgePeelingAlgorithm} {m : BMap}
    {cutoff s n : ℕ} (hsn : s ≤ n) {a : List Bool} {c : List m.Dart}
    (hc : (c, some a) ∈ retainedAddresses A m cutoff s) :
    retainedBranchFrontier A m cutoff a (n + 1) =
      match A.next m (A.explore m n) with
      | none => retainedBranchFrontier A m cutoff a n
      | some d => (retainedBranchFrontier A m cutoff a n).flatMap fun u =>
          (retainedPeelUpdate A m cutoff n d u).filter (fun v => decide (belowAddress a v.2)) := by
  cases h : A.next m (A.explore m n) with
  | none => simp only [retainedBranchFrontier, retainedAddresses, h]
  | some d =>
    simp only [retainedBranchFrontier, retainedAddresses, h]
    change ((retainedAddresses A m cutoff n).flatMap (retainedPeelUpdate A m cutoff n d)).filter _ = _
    apply filter_flatMap_prefix
    · rintro ⟨b, o⟩ hb v hv hpre
      change o = some v at hv
      subst o
      by_contra hn
      exact not_mem_retainedAddress_after_extension A m cutoff hsn hpre hn hc b hb
    · exact fun _ _ _ hz _ hv => prefix_of_retainedPeelUpdate hz hv

/-- Initialize the branch-local peeling recursion at its actual
retained birth, following only its descendant holes. -/
@[expose] noncomputable def replayRetainedBranch {m : BMap} (A : EdgePeelingAlgorithm)
    (cutoff birth : ℕ) (a : List Bool) (c : List m.Dart) :
    ℕ → List (List m.Dart × Option (List Bool))
  | 0 => [(c, some a)]
  | k + 1 =>
    match A.next m (A.explore m (birth + k)) with
    | none => replayRetainedBranch A cutoff birth a c k
    | some d => (replayRetainedBranch A cutoff birth a c k).flatMap fun u =>
        (retainedPeelUpdate A m cutoff (birth + k) d u).filter fun v => decide (belowAddress a v.2)

private theorem retainedBranchFrontier_at_own_birth {m : BMap} {A : EdgePeelingAlgorithm}
    {cutoff n : ℕ} {a : List Bool} {c : List m.Dart}
    (hc : (c, some a) ∈ retainedAddresses A m cutoff n) :
    retainedBranchFrontier A m cutoff a n = [(c, some a)] := by
  let L := retainedAddresses A m cutoff n
  let z := (c, some a)
  change L.filter (fun u => decide (belowAddress a u.2)) = [z]
  have H := List.pairwise_iff_getElem.mp (retainedAddresses_incomparable A m cutoff n)
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hc
  have he (z' : List m.Dart × Option (List Bool)) (hz' : z' ∈ L) :
      belowAddress a z'.2 ↔ z' = z := by
    refine ⟨?_, fun he => ⟨a, congrArg Prod.snd he, List.prefix_refl _⟩⟩
    rintro ⟨v, hv, hav⟩
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hz'
    have h₀ : L[i.val] = z := hi
    have h₁ : L[j.val] = z' := hj
    rcases lt_trichotomy i.val j.val with h | h | h
    · have h' := H i j i.isLt j.isLt h
      rw [h₀, h₁] at h'
      exact ((h' a v rfl hv).1 hav).elim
    · have h' := congrArg L.get (Fin.ext h : i = j)
      exact hj.symm.trans (h'.symm.trans hi)
    · have h' := H j i j.isLt i.isLt h
      rw [h₀, h₁] at h'
      exact ((h' v a hv rfl).2 hav).elim
  have H' : (L.filter (fun u => decide (belowAddress a u.2))).Nodup := by
    apply List.pairwise_filter.mpr
    apply (retainedAddresses_incomparable A m cutoff n).imp
    intro x y hincomp hx hy hxy
    subst y
    obtain ⟨v, hv, _⟩ := of_decide_eq_true hx
    exact (hincomp v v hv hv).1 (List.prefix_refl _)
  have hz : z ∈ L.filter (fun u => decide (belowAddress a u.2)) :=
    List.mem_filter.mpr ⟨hc, decide_eq_true ⟨a, rfl, List.prefix_refl _⟩⟩
  have hall (z') (hm : z' ∈ L.filter (fun u => decide (belowAddress a u.2))) : z' = z := by
    obtain ⟨h₁, h₂⟩ := List.mem_filter.mp hm
    exact (he _ h₁).mp (of_decide_eq_true h₂)
  generalize L.filter (fun u => decide (belowAddress a u.2)) = M at H' hz hall ⊢
  cases M with
  | nil => simp at hz
  | cons x M =>
    have hx : x = z := hall x (List.mem_cons_self ..)
    subst x
    have Hn := (List.nodup_cons.mp H').1
    congr 1
    by_contra hn
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hn
    have he := hall u (List.mem_cons_of_mem _ hu)
    exact Hn (he ▸ hu)


/-- The branch-local recursion returns exactly the ambient labelled
descendants of the selected birth slot, including their frontier order. -/
theorem replayRetainedBranch_eq_ambient {m : BMap} {A : EdgePeelingAlgorithm}
    {cutoff birth : ℕ} {a : List Bool} {c : List m.Dart}
    (hc : (c, some a) ∈ retainedAddresses A m cutoff birth) (k : ℕ) :
    replayRetainedBranch A cutoff birth a c k =
      retainedBranchFrontier A m cutoff a (birth + k) := by
  induction k with
  | zero => simpa only [replayRetainedBranch, add_zero] using
      (retainedBranchFrontier_at_own_birth hc).symm
  | succ k ih =>
    rw [show birth + (k + 1) = (birth + k) + 1 from Nat.add_assoc .. |>.symm,
      retainedBranchFrontier_succ (Nat.le_add_right birth k) hc, replayRetainedBranch, ih]

end GrowthFragmentationMartingales.T68R
