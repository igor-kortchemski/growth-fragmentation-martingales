/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptrees.Proofs.Shared.SubmapPlanar

@[expose] public section

open Set Function Equiv.Perm BGW.RandomMaps PercolationLooptrees
open PercolationLooptrees.Proofs.SubmapPlanar
open scoped Classical

namespace GrowthFragmentationMartingales.P63

/-- The orbits of a permutation acting independently on a finite family
are the disjoint union of the orbits of the members of the family. -/
noncomputable def orbitSigmaEquiv {ι : Type*} [Fintype ι] {D : ι → Type*} [∀ i, Finite (D i)]
    (p : ∀ i, Equiv.Perm (D i)) :
    OrbitClass (Equiv.sigmaCongrRight p) ≃ (Σ i, OrbitClass (p i)) := by
  let P : Equiv.Perm (Σ i, D i) := Equiv.sigmaCongrRight p
  have hp (i : ι) (d : D i) (n : ℕ) : (P ^ n) ⟨i, d⟩ = ⟨i, (p i ^ n) d⟩ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ' (p i), mul_apply, mul_apply, ih]
      rfl
  let F : OrbitClass P → Σ i, OrbitClass (p i) :=
    Quotient.lift (fun x => ⟨x.1, orb (p x.1) x.2⟩) (by
      rintro ⟨i, a⟩ b hab
      change P.SameCycle ⟨i, a⟩ b at hab
      obtain ⟨n, rfl⟩ := hab.exists_nat_pow_eq
      rw [hp]
      exact congrArg (Sigma.mk i) (orb_eq ((SameCycle.refl (p i) a).pow_right : _)))
  have hb : Bijective F := by
    constructor
    · intro a b
      induction a using Quotient.inductionOn with
      | _ a =>
        induction b using Quotient.inductionOn with
        | _ b =>
          obtain ⟨i, a⟩ := a
          obtain ⟨j, b⟩ := b
          intro h
          have hij : i = j := congrArg Sigma.fst h
          subst j
          have hab : orb (p i) a = orb (p i) b :=
            eq_of_heq (Sigma.mk.inj_iff.mp h).2
          obtain ⟨n, hn⟩ := (sameCycle_of_orb_eq hab).exists_nat_pow_eq
          exact Quotient.sound (show P.SameCycle ⟨i, a⟩ ⟨i, b⟩ from
            ⟨n, by rw [zpow_natCast, hp, hn]⟩)
    · rintro ⟨i, a⟩
      obtain ⟨d, rfl⟩ := orb_surjective (p i) a
      exact ⟨orb P ⟨i, d⟩, rfl⟩
  exact Equiv.ofBijective F hb

theorem orbitSigmaEquiv_orb {ι : Type*} [Fintype ι] {D : ι → Type*} [∀ i, Finite (D i)] (p : ∀ i, Equiv.Perm (D i))
    (i : ι) (d : D i) :
    orbitSigmaEquiv p (orb (Equiv.sigmaCongrRight p) ⟨i, d⟩) = ⟨i, orb (p i) d⟩ := rfl

theorem card_orbit_sigma {ι : Type*} [Fintype ι] {D : ι → Type*} [∀ i, Finite (D i)]
    (p : ∀ i, Equiv.Perm (D i)) :
    Nat.card (OrbitClass (Equiv.sigmaCongrRight p)) = ∑ i, Nat.card (OrbitClass (p i)) := by
  rw [← Nat.card_sigma]
  exact Nat.card_congr (orbitSigmaEquiv p)

/-- The orbits of the induced permutation correspond to ambient orbits
meeting the first-return set. -/
noncomputable def orbitMeetEquiv {D : Type} [Finite D] (p : Equiv.Perm D) (S : Set D) :
    OrbitClass (frPerm p S) ≃ meetSet p S := by
  let F : OrbitClass (frPerm p S) → meetSet p S :=
    Quotient.lift (fun x : S => (⟨orb p x, mem_meetSet.mpr ⟨x, x.2, rfl⟩⟩ : meetSet p S)) (by
      intro x y hxy
      change (frPerm p S).SameCycle x y at hxy
      exact Subtype.ext (orb_eq ((sameCycle_frPerm_iff p S x y).mp hxy)))
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro o o'
    induction o using Quotient.inductionOn with
    | _ x =>
      induction o' using Quotient.inductionOn with
      | _ y =>
        intro h
        exact Quotient.sound ((sameCycle_frPerm_iff p S x y).mpr
          (sameCycle_of_orb_eq (congrArg Subtype.val h)))
  · rintro ⟨o, ho⟩
    obtain ⟨x, hx, rfl⟩ := mem_meetSet.mp ho
    exact ⟨orb (frPerm p S) ⟨x, hx⟩, rfl⟩

theorem orbitMeetEquiv_orb {D : Type} [Finite D] (p : Equiv.Perm D) (S : Set D) (d : S) :
    (orbitMeetEquiv p S (orb (frPerm p S) d)).val = orb p d.val := rfl

/-- If a permutation preserves a set, its first return there is its
subtype permutation. -/
theorem frPerm_eq_subtypePerm {D : Type} [Finite D] (p : Equiv.Perm D) (S : Set D)
    (h : ∀ x, p x ∈ S ↔ x ∈ S) : frPerm p S = p.subtypePerm h := by
  apply Equiv.ext
  intro x
  apply Subtype.ext
  rw [frPerm_apply, firstReturn_eq_iterate (k := 1) one_pos
    (by simpa only [iterate_one] using (h _).mpr x.property)
    (fun _ h₁ h₂ => by omega)]
  rfl

end GrowthFragmentationMartingales.P63
